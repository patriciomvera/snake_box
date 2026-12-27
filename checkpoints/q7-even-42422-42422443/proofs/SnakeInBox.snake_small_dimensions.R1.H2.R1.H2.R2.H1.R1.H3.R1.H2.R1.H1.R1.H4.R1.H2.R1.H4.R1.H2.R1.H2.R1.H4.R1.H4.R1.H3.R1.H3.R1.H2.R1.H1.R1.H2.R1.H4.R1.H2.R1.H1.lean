import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s37103 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 2056315) (lf 8560145018799807512602) (lf 90117)) (node (lf 53328528793625) (lf 1105996) (lf 53328528793625) (lf 53328528793625)) (node (lf 101717107974313) (lf 131955757547606) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510305357) (lf 6493974566855176880140) (lf 6510305357) (lf 6510305357))) (node (node (lf 7379454317793767374980) (lf 3211535) (lf 8560118003799113007142) (lf 7379454317793767374980)) (node (lf 8486285992611741450374) (lf 1144031962022789206) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 140200551768223) (lf 124805576613924) (lf 140200551768223) (lf 140200551768223)) (node (lf 843875) (lf 6493974567954688507918) (lf 843875) (lf 843875))) (node (node (lf 10403111059) (lf 3391803) (lf 10403111059) (lf 10403111059)) (node (lf 130304812884109) (lf 9298140884738121613342) (lf 130304812884109) (lf 130304812884109)) (node (lf 5167996939) (lf 140754333909014) (lf 5167996939) (lf 5167996939)) (node (lf 811051) (lf 738678302235164692) (lf 811051) (lf 811051))) (node (node (lf 120407194820755) (lf 3252619) (lf 120407194820755) (lf 120407194820755)) (node (lf 12550856883) (lf 8412670159695316156468) (lf 12550856883) (lf 12550856883)) (node (lf 52232775721031) (lf 1130531062167699512) (lf 52232775721031) (lf 52232775721031)) (node (lf 141303419347121) (lf 7010483406417541988374) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 1335431) (lf 2089087) (lf 7969786161343779700768) (lf 1335431)) (node (lf 87650737709102135901454371) (lf 15033491552) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 105016045559987) (lf 138553766936676) (lf 105016045559987) (lf 105016045559987)) (node (lf 53332690001951) (lf 7010591487311040937996) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 7453250302387237781643) (lf 3326231) (lf 7305793455477668479024) (lf 7453250302387237781643)) (node (lf 11879653543) (lf 1144037459580928096) (lf 11879653543) (lf 11879653543)) (node (lf 55530505150531) (lf 1022439170599796748) (lf 55530505150531) (lf 55530505150531)) (node (lf 130307497435301) (lf 6789194530728616263694) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 84023517546408279848181766) (lf 3342663) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 97318524510351) (lf 119858310889516) (lf 97318524510351) (lf 97318524510351)) (node (lf 1827015) (lf 1022421579755667488) (lf 1827015) (lf 1827015)) (node (lf 1663147) (lf 792724797103849492) (lf 1663147) (lf 1663147))) (node (node (lf 18144022454295) (lf 10604290078) (lf 18144022454295) (lf 18144022454295)) (node (lf 93091568025198314593222676) (lf 131953610063926) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 122609976631447) (lf 1022425980218163268) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023651) (lf 7010555464011580047382) (lf 2023651) (lf 2023651)))) (node (node (node (lf 122887) (lf 9445881521099734106302) (lf 8560145022098342395936) (lf 122887)) (node (lf 99517145063587) (lf 17046741118) (lf 99517145063587) (lf 99517145063587)) (node (lf 68723570860077) (lf 1135026961187029068) (lf 68723570860077) (lf 68723570860077)) (node (lf 17114603743) (lf 720654007852498958) (lf 17114603743) (lf 17114603743))) (node (node (lf 96216999387275) (lf 3227941) (lf 8560172056890246201400) (lf 96216999387275)) (node (lf 12550774955) (lf 819741998700740638) (lf 12550774955) (lf 12550774955)) (node (lf 56630687899719) (lf 1044959917650018318) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076843046387410583718) (lf 7305766415188206534670) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 3825410071) (lf 3162463) (lf 3825410071) (lf 3825410071)) (node (lf 8781505959783715618958) (lf 102266258800686) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131956429357200) (lf 1022435873675477028) (lf 131956429357200) (lf 131956429357200)) (node (lf 16980484325) (lf 1044936275599491092) (lf 16980484325) (lf 16980484325))) (node (node (lf 34636696838159) (lf 11543830572) (lf 34636696838159) (lf 34636696838159)) (node (lf 93696104730989123407855654) (lf 125356808634426) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691760790363645214744) (lf 140752723886174) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2023543) (lf 7231979443291280621590) (lf 2023543) (lf 2023543)))) (node (node (node (lf 79791760605869320014184452) (lf 3326211) (lf 6789194542823244169252) (lf 79791760605869320014184452)) (node (lf 56628540203047) (lf 981901275925528660) (lf 56628540203047) (lf 56628540203047)) (node (lf 34638576082975) (lf 9298167936022699835476) (lf 34638576082975) (lf 34638576082975)) (node (lf 6510338081) (lf 6789077437138304417806) (lf 6510338081) (lf 6510338081))) (node (node (lf 9731956877) (lf 3260721) (lf 8191246184813662093372) (lf 9731956877)) (node (lf 90673421238059478307602444) (lf 138549069316126) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5973286981) (lf 127558583386132) (lf 5973286981) (lf 5973286981)) (node (lf 15638257833) (lf 693636807732150292) (lf 15638257833) (lf 15638257833))) (node (node (lf 50031738740763) (lf 3359083) (lf 50031738740763) (lf 50031738740763)) (node (lf 132503030833321) (lf 8486322028001467220020) (lf 132503030833321) (lf 132503030833321)) (node (lf 1744981) (lf 140752723427366) (lf 1744981) (lf 1744981)) (node (lf 1958119) (lf 999917870841004052) (lf 1958119) (lf 1958119))) (node (node (lf 105014032031895) (lf 1144013270459334708) (lf 105014032031895) (lf 105014032031895)) (node (lf 135802505322663) (lf 15033172044) (lf 135802505322663) (lf 135802505322663)) (node (lf 1794139) (lf 792710503452540940) (lf 1794139) (lf 1794139)) (node (lf 16577650871) (lf 1153043560464629782) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 155659) (lf 1007675) (lf 7231862355198526914592) (lf 155659)) (node (lf 1297089471455674392) (lf 14228185172) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 12416639129) (lf 125358956118106) (lf 12416639129) (lf 12416639129)) (node (lf 8389353549) (lf 8560009903114404757516) (lf 8389353549) (lf 8389353549))) (node (node (lf 1812062219) (lf 3326223) (lf 7231979452087373643814) (lf 1812062219)) (node (lf 1384489) (lf 1026940570734198874) (lf 1384489) (lf 1384489)) (node (lf 1144019321196232862) (lf 124803965157388) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1859779) (lf 7231844330904412749838) (lf 1859779) (lf 1859779))) (node (node (lf 14161240211) (lf 3522875) (lf 14161240211) (lf 14161240211)) (node (lf 8707709976289488486540) (lf 8486529181489698734110) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1794251) (lf 1022413882771505178) (lf 1794251) (lf 1794251)) (node (lf 1941731) (lf 882793492458504212) (lf 1941731) (lf 1941731))) (node (node (lf 8043618172539877081226) (lf 3375485) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12550824083) (lf 8265123228703135580212) (lf 12550824083) (lf 12550824083)) (node (lf 52232641372183) (lf 1022425979681292348) (lf 52232641372183) (lf 52232641372183)) (node (lf 17248952497) (lf 8191075027137100775446) (lf 17248952497) (lf 17248952497)))) (node (node (node (lf 1597579) (lf 14093884496544902529118) (lf 7010591498306157215776) (lf 1597579)) (node (lf 11476983971) (lf 15435874309) (lf 11476983971) (lf 11476983971)) (node (lf 103916399583387) (lf 139653412798566) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825364451359) (lf 8560117989505461846028) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 9887797105876965343236) (lf 3277083) (lf 8191246178216592326704) (lf 9887797105876965343236)) (node (lf 12416524453) (lf 1144039658604183652) (lf 12416524453) (lf 12416524453)) (node (lf 97926681115941660810297348) (lf 124804099375118) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1062975421309026468) (lf 7969786151448175050766) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 100615985488019) (lf 3178841) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015240155279) (lf 131952938975276) (lf 105015240155279) (lf 105015240155279)) (node (lf 1826959) (lf 999887084851019808) (lf 1826959) (lf 1826959)) (node (lf 8389533805) (lf 828759092217905172) (lf 8389533805) (lf 8389533805))) (node (node (lf 18144022421519) (lf 981871586225405959) (lf 18144022421519) (lf 18144022421519)) (node (lf 103916265447589) (lf 1008906378532192310) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804116066455) (lf 140752723673156) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056403) (lf 8191147084731138834454) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1171591) (lf 17249067261) (lf 8560172043696106668064) (lf 1171591)) (node (lf 125906229436579) (lf 116557292929100) (lf 125906229436579) (lf 125906229436579)) (node (lf 12685107381) (lf 1135030259721961548) (lf 12685107381) (lf 12685107381)) (node (lf 140202699612375) (lf 828740400520003598) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 96217938911371) (lf 3211559) (lf 8560289150480558047288) (lf 96217938911371)) (node (lf 11745452171) (lf 837756397210255390) (lf 11745452171) (lf 11745452171)) (node (lf 12027736550504451858438) (lf 124805307432980) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 57731273498697) (lf 1153025967741452302) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5972893717) (lf 3391845) (lf 5972893717) (lf 5972893717)) (node (lf 62125695688721) (lf 117659421818926) (lf 62125695688721) (lf 62125695688721)) (node (lf 6107619411) (lf 140754334023716) (lf 6107619411) (lf 6107619411)) (node (lf 1957999) (lf 972880879511109652) (lf 1957999) (lf 1957999))) (node (node (lf 86441664369572614550798358) (lf 819750798753185838) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 101717107957927) (lf 139650460008506) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564384981) (lf 639588114242846732) (lf 14564384981) (lf 14564384981)) (node (lf 7986798679) (lf 1153025968278323222) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1384583) (lf 3178761) (lf 8560118002699601379364) (lf 1384583)) (node (lf 88859811120685952419553286) (lf 1026937269984591879) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 69823216672815) (lf 9371927891819419615318) (lf 69823216672815) (lf 69823216672815)) (node (lf 141302345490649) (lf 7305586271203111387150) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 10805715085) (lf 3424565) (lf 1153043563014766652) (lf 10805715085)) (node (lf 103915460059301) (lf 1008893184392658974) (lf 103915460059301) (lf 103915460059301)) (node (lf 1646791) (lf 1022401787874983958) (lf 1646791) (lf 1646791)) (node (lf 15638241481) (lf 828744798566531092) (lf 15638241481) (lf 15638241481))) (node (node (lf 10404369013426501148690) (lf 3285391) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 8855234388183685070992) (lf 117659824472116) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5973385285) (lf 882802292242808880) (lf 5973385285) (lf 5973385285)) (node (lf 1958063) (lf 140752387293204) (lf 1958063) (lf 1958063))) (node (node (lf 122608365592731) (lf 12214919222) (lf 122608365592731) (lf 122608365592731)) (node (lf 9076653869361651925158) (lf 16912449612) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909840411) (lf 891789696731086860) (lf 52232909840411) (lf 52232909840411)) (node (lf 16577798361) (lf 8191075029336124031002) (lf 16577798361) (lf 16577798361))))) (node (node (node (node (lf 548899) (lf 2056379) (lf 7231871362397781671968) (lf 548899)) (node (lf 10805829785) (lf 14362402902) (lf 10805829785) (lf 10805829785)) (node (lf 1531963) (lf 139652607492186) (lf 1531963) (lf 1531963)) (node (lf 8389304397) (lf 1153011673955860492) (lf 8389304397) (lf 8389304397))) (node (node (lf 10403029131) (lf 3277077) (lf 8560118009296671146032) (lf 10403029131)) (node (lf 7046766631) (lf 1135026961791287386) (lf 7046766631) (lf 7046766631)) (node (lf 5570650179) (lf 1022407284762116108) (lf 5570650179) (lf 5570650179)) (node (lf 64328208785445) (lf 1153009475066789902) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 83418980840614172431630340) (lf 3178821) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 26941189349415) (lf 810742496027377708) (lf 26941189349415) (lf 26941189349415)) (node (lf 5167996997) (lf 1022435873004388378) (lf 5167996997) (lf 5167996997)) (node (lf 1958115) (lf 1044923081459761172) (lf 1958115) (lf 1958115))) (node (node (lf 12684894349) (lf 3473789) (lf 12684894349) (lf 12684894349)) (node (lf 33538930286629) (lf 8264979114614571089974) (lf 33538930286629) (lf 33538930286629)) (node (lf 122610110882003) (lf 1130531062436134972) (lf 122610110882003) (lf 122610110882003)) (node (lf 958515) (lf 6936714444521079078934) (lf 958515) (lf 958515)))) (node (node (node (lf 7158066364012550996100) (lf 115457101795695841518534718) (lf 8560118000500578123808) (lf 7158066364012550996100)) (node (lf 1351717) (lf 16107217008) (lf 1351717) (lf 1351717)) (node (lf 9224227824150620029098) (lf 963886874261880908) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12913288357932668993566) (lf 7231979437793722482700) (lf 12913288357932668993566) (lf 12913288357932668993566))) (node (node (lf 11611021453) (lf 3178785) (lf 1153040263674527792) (lf 11611021453)) (node (lf 15637881001) (lf 1144040758250029158) (lf 15637881001) (lf 15637881001)) (node (lf 125908377182403) (lf 1022407284896333838) (lf 125908377182403) (lf 125908377182403)) (node (lf 108203214782563847118798886) (lf 7231952417295469838350) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 6715326495144419672198) (lf 3293529) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015105904783) (lf 1008900880974053420) (lf 105015105904783) (lf 105015105904783)) (node (lf 1071978770662473870) (lf 140754333990944) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7315693645) (lf 972874282441244692) (lf 7315693645) (lf 7315693645))) (node (node (lf 52229017165839) (lf 1134993976442454046) (lf 52229017165839) (lf 52229017165839)) (node (lf 103366241173668) (lf 8486466144289054965814) (lf 103366241173668) (lf 103366241173668)) (node (lf 9076770979996205891734) (lf 1044959921408114758) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1728691) (lf 8191183113528157863958) (lf 1728691) (lf 1728691)))) (node (node (node (lf 139271) (lf 17249067233) (lf 8191327234213792120864) (lf 139271)) (node (lf 125906229502117) (lf 123154228576332) (lf 125906229502117) (lf 125906229502117)) (node (lf 12685058221) (lf 8412679184486756958292) (lf 12685058221) (lf 12685058221)) (node (lf 140202699612319) (lf 999877188910219278) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 6420178585566483398790) (lf 3326247) (lf 7305766440476973973564) (lf 6420178585566483398790)) (node (lf 1417261) (lf 10603823134) (lf 1417261) (lf 1417261)) (node (lf 15503777987) (lf 124806381305876) (lf 15503777987) (lf 15503777987)) (node (lf 62129454227497) (lf 1153029266276384782) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10805780631) (lf 3359079) (lf 10805780631) (lf 10805780631)) (node (lf 91882494582086001678942224) (lf 126455514972206) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14295916739) (lf 1130506871703568422) (lf 14295916739) (lf 14295916739)) (node (lf 8523735143) (lf 972881979022753812) (lf 8523735143) (lf 8523735143))) (node (node (lf 122606352326811) (lf 11678048302) (lf 122606352326811) (lf 122606352326811)) (node (lf 135802505339063) (lf 9298113878533520130106) (lf 135802505339063) (lf 135802505339063)) (node (lf 14564384921) (lf 7010402336126691033100) (lf 14564384921) (lf 14564384921)) (node (lf 2023655) (lf 8560172038198548529174) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1384581) (lf 3293449) (lf 1153025969217847332) (lf 1384581)) (node (lf 100617059377319) (lf 1144030862645379156) (lf 100617059377319) (lf 100617059377319)) (node (lf 105015911309471) (lf 9371954913417183887446) (lf 105015911309471) (lf 105015911309471)) (node (lf 141302345490593) (lf 1153003977508569102) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 1319057) (lf 3473719) (lf 7969885257028256448574) (lf 1319057)) (node (lf 97318390243469) (lf 8265096195010743402526) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564270277) (lf 1022413882503069718) (lf 14564270277) (lf 14564270277)) (node (lf 8855486620552901755048) (lf 999881586956746772) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 12550660251) (lf 3457393) (lf 12550660251) (lf 12550660251)) (node (lf 1466419) (lf 131953475846196) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 1044959919931719728) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488510992432) (lf 7010456384819777716246) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 122608365592719) (lf 12483338298) (lf 122608365592719) (lf 122608365592719)) (node (lf 9076653868811560468630) (lf 123159530176596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245001371) (lf 5903633720499123699724) (lf 122610245001371) (lf 122610245001371)) (node (lf 17248886969) (lf 7010555466210603302938) (lf 17248886969) (lf 17248886969))))) (node (node (node (node (lf 1335429) (lf 140754468946156) (lf 6789194540624220913696) (lf 1335429)) (node (lf 15100813457) (lf 14630838362) (lf 15100813457) (lf 15100813457)) (node (lf 94905178124558541550665754) (lf 138553498501216) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690034775) (lf 7969786150348663422988) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 11476787339) (lf 3211543) (lf 7305766433879904206896) (lf 11476787339)) (node (lf 3825606697) (lf 1026943869269082208) (lf 3825606697) (lf 3825606697)) (node (lf 14161600707) (lf 1022421578413490188) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076771388835266596) (lf 8560027918612425900046) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 47832447049751) (lf 3162439) (lf 47832447049751) (lf 47832447049751)) (node (lf 34637904994319) (lf 102266124582956) (lf 34637904994319) (lf 34637904994319)) (node (lf 12249124496039062568972) (lf 1022408385615937568) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1859787) (lf 855774093314916372) (lf 1859787) (lf 1859787))) (node (node (lf 103364831690892) (lf 3441023) (lf 103364831690892) (lf 103364831690892)) (node (lf 64325255864357) (lf 119858981978166) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804653084887) (lf 1022435875420307518) (lf 135804653084887) (lf 135804653084887)) (node (lf 811059) (lf 7010510428015306260502) (lf 811059) (lf 811059)))) (node (node (node (lf 565253) (lf 141304358887615) (lf 1153024869437767712) (lf 565253)) (node (lf 88255274414891845003001860) (lf 16912523388) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 9224227823600260169882) (lf 1144030862041055308) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123710025195679) (lf 8560181039900245147660) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 9961376916589078724614) (lf 3359011) (lf 8560136028093227171896) (lf 9961376916589078724614)) (node (lf 3959791659) (lf 95668115193886) (lf 3959791659) (lf 3959791659)) (node (lf 8412670170696942895236) (lf 1022424877082640398) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108608413863) (lf 7010609502809062080526) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7896026205551422750854) (lf 3490139) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7010555477762724118670) (lf 100067235512366) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1843345) (lf 1022420480512458788) (lf 1843345) (lf 1843345)) (node (lf 7315497005) (lf 855785088431357972) (lf 7315497005) (lf 7315497005))) (node (node (lf 52228882915351) (lf 810742494416699399) (lf 52228882915351) (lf 52228882915351)) (node (lf 34638441930775) (lf 116560715481146) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332287348821) (lf 1044959922616074328) (lf 53332287348821) (lf 53332287348821)) (node (lf 8389566517) (lf 7305757412386998288406) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 598033) (lf 1157564759124345056) (lf 1153049058693939232) (lf 598033)) (node (lf 8412526040113556504708) (lf 138547525812300) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564735) (lf 8265123246295321624660) (lf 1564735) (lf 1564735)) (node (lf 17114587295) (lf 5903633721598635327502) (lf 17114587295) (lf 17114587295))) (node (node (lf 3288473615) (lf 3522861) (lf 1153025970828460092) (lf 3288473615)) (node (lf 33538124849165) (lf 123155906297886) (lf 33538124849165) (lf 33538124849165)) (node (lf 1646665) (lf 124807723646996) (lf 1646665) (lf 1646665)) (node (lf 15638257893) (lf 8560262105793049591822) (lf 15638257893) (lf 15638257893))) (node (node (lf 14563942553) (lf 3211625) (lf 14563942553) (lf 14563942553)) (node (lf 97318524526737) (lf 9371900848231422787630) (lf 97318524526737) (lf 97318524526737)) (node (lf 14430134419) (lf 1022425978204897318) (lf 14430134419) (lf 14430134419)) (node (lf 17114734831) (lf 972886377069330452) (lf 17114734831) (lf 17114734831))) (node (node (lf 105014166282383) (lf 12080701492) (lf 105014166282383) (lf 105014166282383)) (node (lf 105015642841255) (lf 9372080998813587701818) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564368537) (lf 1152999579327774732) (lf 14564368537) (lf 14564368537)) (node (lf 17114783959) (lf 8560181045397803286550) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1646737) (lf 3244301) (lf 6936768496512700645414) (lf 1646737)) (node (lf 127005338427555) (lf 1026938371710943318) (lf 127005338427555) (lf 127005338427555)) (node (lf 140200551866527) (lf 9371954915616207143002) (lf 140200551866527) (lf 140200551866527)) (node (lf 17248821409) (lf 8191048001141289992206) (lf 17248821409) (lf 17248821409))) (node (node (lf 1812111379) (lf 3227961) (lf 1153040265150922822) (lf 1812111379)) (node (lf 130304007577741) (lf 8412679154799943008286) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638143177) (lf 972859989528608790) (lf 15638143177) (lf 15638143177)) (node (lf 909411) (lf 855768595756695572) (lf 909411) (lf 909411))) (node (node (lf 12550627467) (lf 3424627) (lf 12550627467) (lf 12550627467)) (node (lf 12282405043) (lf 1008905279020564532) (lf 12282405043) (lf 12282405043)) (node (lf 118761551708356) (lf 1022421581366280248) (lf 118761551708356) (lf 118761551708356)) (node (lf 141303419363505) (lf 6051252714582900473878) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 8191210140627843104910) (lf 1135009369605242938) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 11511025036863824265240) (lf 138552693194836) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1126021967331803290) (lf 7231799293808627335180) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 140753999036600) (lf 1153022670011826202) (lf 140753999036600) (lf 140753999036600)))))) (node (node (node (node (node (lf 90119) (lf 1024123) (lf 1153025968546758682) (lf 90119)) (node (lf 53328528793617) (lf 14227767301) (lf 53328528793617) (lf 53328528793617)) (node (lf 101717107974297) (lf 138552827412566) (lf 101717107974297) (lf 101717107974297)) (node (lf 8389402715) (lf 6789122472035066576908) (lf 8389402715) (lf 8389402715))) (node (node (lf 1138699) (lf 3244303) (lf 1153022670817132582) (lf 1138699)) (node (lf 8486322021408760414342) (lf 1144031962157006934) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 860289795624386718) (lf 124805710831654) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 811043) (lf 6789122473134578204686) (lf 811043) (lf 811043))) (node (node (lf 12013723795) (lf 3440955) (lf 12013723795) (lf 12013723795)) (node (lf 6936768500368374268044) (lf 9371927861033094037534) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107521091) (lf 1022405086678351898) (lf 6107521091) (lf 6107521091)) (node (lf 614443) (lf 792721498568917012) (lf 614443) (lf 614443))) (node (node (lf 102815008776331) (lf 3449251) (lf 102815008776331) (lf 102815008776331)) (node (lf 12282388643) (lf 8043744285419708792884) (lf 12282388643) (lf 12282388643)) (node (lf 52232775720983) (lf 140752723574840) (lf 52232775720983) (lf 52232775720983)) (node (lf 17248952553) (lf 7231844335302459260950) (lf 17248952553) (lf 17248952553)))) (node (node (node (lf 1597575) (lf 69826975227967) (lf 8191147090228696973344) (lf 1597575)) (node (lf 11208532131) (lf 15301640197) (lf 11208532131) (lf 11208532131)) (node (lf 105016045559979) (lf 139653278580836) (lf 105016045559979) (lf 105016045559979)) (node (lf 69825498701855) (lf 7231952416195958210572) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 1155085) (lf 3162395) (lf 8191237171017337569328) (lf 1155085)) (node (lf 12416524455) (lf 1144037459715145824) (lf 12416524455) (lf 12416524455)) (node (lf 55530505183301) (lf 1044959917515800588) (lf 55530505183301) (lf 55530505183301)) (node (lf 1062977070778040516) (lf 6936768483318561112078) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 118207768879251) (lf 3457357) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015240155303) (lf 123156845821996) (lf 105015240155303) (lf 105015240155303)) (node (lf 1958087) (lf 1022424878290599968) (lf 1958087) (lf 1958087)) (node (lf 9224444023323630321834) (lf 855775192826560532) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 18144022454287) (lf 10604306462) (lf 18144022454287) (lf 18144022454287)) (node (lf 103916265447603) (lf 138550679928886) (lf 103916265447603) (lf 103916265447603)) (node (lf 118211661586583) (lf 1022435875822960708) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023635) (lf 7231916392896497319958) (lf 2023635) (lf 2023635)))) (node (node (node (lf 188423) (lf 9445881521099733975230) (lf 1153025968949411872) (lf 188423)) (node (lf 125905424130211) (lf 17046683655) (lf 125905424130211) (lf 125905424130211)) (node (lf 68723570810925) (lf 1144034160575987788) (lf 68723570810925) (lf 68723570810925)) (node (lf 15101321375) (lf 738668406630416398) (lf 15101321375) (lf 15101321375))) (node (node (lf 96217938927759) (lf 3260709) (lf 1153029269094957112) (lf 96217938927759)) (node (lf 11611234443) (lf 8264961087021922041886) (lf 11611234443) (lf 11611234443)) (node (lf 12027664485213765386246) (lf 140752723230734) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9076870067985174806694) (lf 7969849201842958352398) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5972893719) (lf 3318163) (lf 5972893719) (lf 5972893719)) (node (lf 8781505959233624260750) (lf 8264979110216524578862) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 1022439172210409508) (lf 1728595) (lf 1728595)) (node (lf 15906676909) (lf 140749836845076) (lf 15906676909) (lf 15906676909))) (node (node (lf 52228882882575) (lf 94566926090284) (lf 52228882882575) (lf 52228882882575)) (node (lf 93696104730989123407855638) (lf 126456320278586) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691792317210438467608) (lf 140754334498910) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8523800679) (lf 7969849206241004863510) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1106053) (lf 3416479) (lf 8560081973902582349860) (lf 1106053)) (node (lf 88858040197222780681601030) (lf 981901276059746388) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823216705583) (lf 9298185950421209350228) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332690018337) (lf 6936651389728249266190) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 10805715087) (lf 3309873) (lf 1153030368875036732) (lf 10805715087)) (node (lf 97318390292645) (lf 139648580960286) (lf 97318390292645) (lf 97318390292645)) (node (lf 7047028805) (lf 138004279394324) (lf 7047028805) (lf 7047028805)) (node (lf 16175145189) (lf 720658405899026452) (lf 16175145189) (lf 16175145189))) (node (node (lf 50031738707979) (lf 3391851) (lf 50031738707979) (lf 50031738707979)) (node (lf 132503030833297) (lf 102266661453876) (lf 132503030833297) (lf 132503030833297)) (node (lf 5973385299) (lf 140754334040102) (lf 5973385299) (lf 5973385299)) (node (lf 16040911023) (lf 1044953867785797652) (lf 16040911023) (lf 16040911023))) (node (node (lf 122606218076311) (lf 12214255621) (lf 122606218076311) (lf 122606218076311)) (node (lf 135802505322647) (lf 15301640268) (lf 135802505322647) (lf 135802505322647)) (node (lf 6376087579) (lf 828739301008375820) (lf 6376087579) (lf 6376087579)) (node (lf 17249001705) (lf 1153049058022850582) (lf 17249001705) (lf 17249001705))))) (node (node (node (node (lf 286731) (lf 2072827) (lf 7969732118148251156512) (lf 286731)) (node (lf 1297089471455674384) (lf 14362001413) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 12416622761) (lf 126458467762266) (lf 12416622761) (lf 12416622761)) (node (lf 6510256205) (lf 1153009474932572172) (lf 6510256205) (lf 6510256205))) (node (node (lf 2885902347) (lf 3178773) (lf 8560145025396877279270) (lf 2885902347)) (node (lf 2751782949) (lf 1026940570868416602) (lf 2751782949) (lf 2751782949)) (node (lf 1144019320927797406) (lf 1022399588180606988) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1859747) (lf 7969714093854136991758) (lf 1859747) (lf 1859747))) (node (node (lf 945853788618670227) (lf 3244349) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 8707709974640019669132) (lf 9372026940224896368670) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663115) (lf 1022421579353014298) (lf 1663115) (lf 1663115)) (node (lf 2056429) (lf 891800691847462932) (lf 2056429) (lf 2056429))) (node (node (lf 10805797005) (lf 3391869) (lf 10805797005) (lf 10805797005)) (node (lf 6863008549520194945170) (lf 9371927873127721943092) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 103367511432038939215151174) (lf 1130512370738184252) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445818464107210014896) (lf 8560009908611962896406) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 1335443) (lf 14093884496544902529086) (lf 7231952427191074488352) (lf 1335443)) (node (lf 12013854883) (lf 15436128358) (lf 12013854883) (lf 12013854883)) (node (lf 105015911276699) (lf 138554572243056) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825364418591) (lf 1153022669072302092) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 9887797121270329483268) (lf 3293467) (lf 8560181059691454447664) (lf 9887797121270329483268)) (node (lf 15637749925) (lf 1144039658738401380) (lf 15637749925) (lf 15637749925)) (node (lf 97926681115943860034904068) (lf 1022399588314824718) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1892455) (lf 8191147080333092323342) (lf 1892455) (lf 1892455))) (node (node (lf 118208171532435) (lf 3211609) (lf 118208171532435) (lf 118208171532435)) (node (lf 131404458762415) (lf 138550008840236) (lf 131404458762415) (lf 131404458762415)) (node (lf 1958031) (lf 1022439171941974048) (lf 1958031) (lf 1958031)) (node (lf 7584194637) (lf 855780690384781332) (lf 7584194637) (lf 7584194637))) (node (node (lf 34636831121431) (lf 981871589245796382) (lf 34636831121431) (lf 34636831121431)) (node (lf 846777897163571364) (lf 1035927976699068470) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 9076798002144061571270) (lf 140754334285892) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056371) (lf 8560081966206000955414) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1237127) (lf 141304359002353) (lf 7969885240535582031904) (lf 1237127)) (node (lf 99517413531813) (lf 117656670355532) (lf 99517413531813) (lf 99517413531813)) (node (lf 139100906021045) (lf 1144037459110920268) (lf 139100906021045) (lf 139100906021045)) (node (lf 122610245099679) (lf 855761998686879758) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 10671480971) (lf 3227943) (lf 1153043562746331192) (lf 10671480971)) (node (lf 12550758563) (lf 8264979101420431556638) (lf 12550758563) (lf 12550758563)) (node (lf 14430052551) (lf 137999446966292) (lf 14430052551) (lf 14430052551)) (node (lf 57731273498665) (lf 7305793436785970806798) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 3825475609) (lf 3424613) (lf 3825475609) (lf 3825475609)) (node (lf 62125695672361) (lf 119858445107246) (lf 62125695672361) (lf 62125695672361)) (node (lf 6107586579) (lf 1022413883576811558) (lf 6107586579) (lf 6107586579)) (node (lf 7584211047) (lf 1044938474622779412) (lf 7584211047) (lf 7584211047))) (node (node (lf 88521357615255) (lf 11677319173) (lf 88521357615255) (lf 88521357615255)) (node (lf 101717107957911) (lf 954865381221695546) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709622509769) (lf 5534662810227242549260) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986798647) (lf 7305793441184017317910) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1646727) (lf 3211529) (lf 1153022670682914852) (lf 1646727)) (node (lf 96218610196643) (lf 1026937272333533268) (lf 96218610196643) (lf 96218610196643)) (node (lf 69823216672799) (lf 8412724221582542372950) (lf 69823216672799) (lf 69823216672799)) (node (lf 123710025179297) (lf 7969669057857863204878) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 11879456909) (lf 3473717) (lf 1153049060572987452) (lf 11879456909)) (node (lf 95119232770189) (lf 1134993975838081054) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564270279) (lf 1022405086409916438) (lf 14564270279) (lf 14564270279)) (node (lf 15638241449) (lf 855766396733407252) (lf 15638241449) (lf 15638241449))) (node (node (lf 10404369013426501148682) (lf 3375473) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1080961229026328720) (lf 119858847760436) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 5973385237) (lf 1022425978875985968) (lf 5973385237) (lf 5973385237)) (node (lf 1974385) (lf 140753058463764) (lf 1974385) (lf 1974385))) (node (node (lf 105014031999119) (lf 1026920779524898870) (lf 105014031999119) (lf 105014031999119)) (node (lf 9076653869361651925142) (lf 17046683724) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825607806998102042) (lf 972854491231715340) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16577798329) (lf 8560009910810986151962) (lf 16577798329) (lf 16577798329))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8389566525) (lf 8191102054232423186464) (lf 77978150488493595035746308)) (node (lf 10805829777) (lf 14630469637) (lf 10805829777) (lf 10805829777)) (node (lf 34638710399003) (lf 125359358771296) (lf 34638710399003) (lf 34638710399003)) (node (lf 1567305452923551820) (lf 7231871351402665394188) (lf 1567305452923551820) (lf 1567305452923551820))) (node (node (lf 11476770955) (lf 3293461) (lf 1153022671488221232) (lf 11476770955)) (node (lf 3288670245) (lf 1135026961925505114) (lf 3288670245) (lf 3288670245)) (node (lf 13356277955) (lf 1022408384273760268) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280644) (lf 6493992582353198022670) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 10182981059645083369476) (lf 3195205) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 26941189349391) (lf 7822230229749414133804) (lf 26941189349391) (lf 26941189349391)) (node (lf 42336231399437) (lf 1022439171539320858) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056431) (lf 140748226035732) (lf 2056431) (lf 2056431))) (node (node (lf 103364831690892) (lf 3359103) (lf 103364831690892) (lf 103364831690892)) (node (lf 33538930286613) (lf 12214435894) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441748167) (lf 140752723607612) (lf 119311441748167) (lf 119311441748167)) (node (lf 974947) (lf 7305649325995941199894) (lf 974947) (lf 974947)))) (node (node (node (lf 106501) (lf 141304358953183) (lf 1153022670414479392) (lf 106501)) (node (lf 55528894341157) (lf 16107044871) (lf 55528894341157) (lf 55528894341157)) (node (lf 9224227824150620029082) (lf 981901273039798348) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123710025195735) (lf 7969849200743446724620) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 774698310208405636) (lf 3211553) (lf 8560289146082511536176) (lf 774698310208405636)) (node (lf 8560118009301034123428) (lf 1144046255673950320) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 125908377215173) (lf 1022408384407977998) (lf 125908377215173) (lf 125908377215173)) (node (lf 108203214782563297027211302) (lf 8191183109130111352846) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 7895918115861830975622) (lf 3342681) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015105872015) (lf 8855464070661142249516) (lf 105015105872015) (lf 105015105872015)) (node (lf 1843401) (lf 1022408385884373028) (lf 1843401) (lf 1843401)) (node (lf 7315693613) (lf 999895880608120852) (lf 7315693613) (lf 7315693613))) (node (node (lf 52231030448159) (lf 1144001175697211422) (lf 52231030448159) (lf 52231030448159)) (node (lf 103366442524836) (lf 9371954895824997842998) (lf 103366442524836) (lf 103366442524836)) (node (lf 9076798002144061472918) (lf 140752723689542) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1126035161941164210) (lf 8560117995003019984918) (lf 1126035161941164210) (lf 1126035161941164210)))) (node (node (node (lf 335879) (lf 17249050865) (lf 1153040262600785952) (lf 335879)) (node (lf 6641602578041397330052) (lf 123154362794060) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 16980091061) (lf 8486466160781729382484) (lf 16980091061) (lf 16980091061)) (node (lf 17114587351) (lf 1044913185855012878) (lf 17114587351) (lf 17114587351))) (node (node (lf 1187857) (lf 3375405) (lf 7969849227131725791292) (lf 1187857)) (node (lf 33538393350181) (lf 116558836432926) (lf 33538393350181) (lf 33538393350181)) (node (lf 127008023044291) (lf 124806918242324) (lf 127008023044291) (lf 127008023044291)) (node (lf 13282160193960348811304) (lf 8560181040999756775438) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 12416393367) (lf 3408231) (lf 12416393367) (lf 12416393367)) (node (lf 11216124826914795094032) (lf 131953073193006) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14295916691) (lf 1022421580158320678) (lf 14295916691) (lf 14295916691)) (node (lf 7449927727) (lf 999903577189629972) (lf 7449927727) (lf 7449927727))) (node (node (lf 88521357582479) (lf 963865986829303854) (lf 88521357582479) (lf 88521357582479)) (node (lf 101717107859607) (lf 9371954898024021098554) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272277) (lf 7231763265011608305676) (lf 15101272277) (lf 15101272277)) (node (lf 2023639) (lf 1153029266813255702) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1646725) (lf 3326217) (lf 1153029267752779812) (lf 1646725)) (node (lf 127005338443943) (lf 981902375437156438) (lf 127005338443943) (lf 127005338443943)) (node (lf 140200551866551) (lf 8486529212276024311894) (lf 140200551866551) (lf 140200551866551)) (node (lf 17248821465) (lf 5903651735997144842254) (lf 17248821465) (lf 17248821465))) (node (node (lf 1450129) (lf 3522871) (lf 8191327250706466537534) (lf 1450129)) (node (lf 130304007577765) (lf 9298113863140357341214) (lf 130304007577765) (lf 130304007577765)) (node (lf 15638012101) (lf 1022420479572934678) (lf 15638012101) (lf 15638012101)) (node (lf 909421) (lf 1044917583901540372) (lf 909421) (lf 909421))) (node (node (lf 14698143899) (lf 3482023) (lf 14698143899) (lf 14698143899)) (node (lf 3691421747) (lf 138550545711156) (lf 3691421747) (lf 3691421747)) (node (lf 119311307530437) (lf 140752723509296) (lf 119311307530437) (lf 119311307530437)) (node (lf 1657386792662171696) (lf 7231817313704694988822) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 7010483411371519295630) (lf 12483354682) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1515577) (lf 125358553464916) (lf 1515577) (lf 1515577)) (node (lf 120410684874907) (lf 6493929530858903093260) (lf 120410684874907) (lf 120410684874907)) (node (lf 17248755897) (lf 8191147086930162090010) (lf 17248755897) (lf 17248755897))))) (node (node (node (node (lf 1597573) (lf 1153060609606910140) (lf 7010555469509138186272) (lf 1597573)) (node (lf 1008894837821472912) (lf 15033171973) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 94905178124558541550600218) (lf 139653010145376) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 69825498701915) (lf 8191147079233580695564) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 13624270987) (lf 3227927) (lf 8191210149419573297200) (lf 13624270987)) (node (lf 7046832169) (lf 1026943869403299936) (lf 7046832169) (lf 7046832169)) (node (lf 14161633475) (lf 1022424876948422668) (lf 14161633475) (lf 14161633475)) (node (lf 130307766132933) (lf 6936723447322287325198) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 84022336846697872777953286) (lf 3211591) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34637770711055) (lf 11543347244) (lf 34637770711055) (lf 34637770711055)) (node (lf 1663175) (lf 1022413883174158368) (lf 1663175) (lf 1663175)) (node (lf 1859755) (lf 972867685371379732) (lf 1859755) (lf 1859755))) (node (node (lf 12617728140) (lf 3473791) (lf 12617728140) (lf 12617728140)) (node (lf 33538661720085) (lf 123157516910646) (lf 33538661720085) (lf 33538661720085)) (node (lf 122610110881943) (lf 1022439173955239998) (lf 122610110881943) (lf 122610110881943)) (node (lf 679987) (lf 7305658333195195957270) (lf 679987) (lf 679987)))) (node (node (node (lf 1155205) (lf 141304358756543) (lf 7231979448788838760480) (lf 1155205)) (node (lf 88255274414894044026257412) (lf 16912449543) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1548349) (lf 1035945568885194828) (lf 1548349) (lf 1548349)) (node (lf 15101321431) (lf 1153030365653811212) (lf 15101321431) (lf 15101321431))) (node (node (lf 9961448974183116652550) (lf 3522851) (lf 1153024871048380472) (lf 9961448974183116652550)) (node (lf 3959808043) (lf 783713201681711134) (lf 3959808043) (lf 3959808043)) (node (lf 1026937276495052932) (lf 1022425976594284558) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 135805189808295) (lf 8191201123528620867598) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1253401) (lf 3539291) (lf 1253401) (lf 1253401)) (node (lf 8781505959783715651750) (lf 819750794793762862) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1974417) (lf 1022421580024102948) (lf 1974417) (lf 1974417)) (node (lf 16175177957) (lf 882806686598234132) (lf 16175177957) (lf 16175177957))) (node (node (lf 34636696870927) (lf 810742499986800684) (lf 34636696870927) (lf 34636696870927)) (node (lf 31339772698647) (lf 117660227125306) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348809) (lf 140752723837016) (lf 53332287348809) (lf 53332287348809)) (node (lf 7852564565) (lf 7969840199041750106134) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 335897) (lf 3162371) (lf 6936723459416915230756) (lf 335897)) (node (lf 8412526040113757855876) (lf 139646903238732) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 34638576148527) (lf 8412697198885266473044) (lf 34638576148527) (lf 34638576148527)) (node (lf 9371954918371161194654) (lf 6051207674188580175886) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 2214731789) (lf 3457327) (lf 7969876248729490063420) (lf 2214731789)) (node (lf 90671650296583557193433100) (lf 125354929586206) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 4899528773) (lf 124807857881108) (lf 4899528773) (lf 4899528773)) (node (lf 16175145191) (lf 8560289127390813863950) (lf 16175145191) (lf 16175145191))) (node (node (lf 14564139161) (lf 3228009) (lf 14564139161) (lf 14564139161)) (node (lf 132503030849709) (lf 9371954891426951331886) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698569923) (lf 1022435873809694758) (lf 14698569923) (lf 14698569923)) (node (lf 1974511) (lf 999907975236206612) (lf 1974511) (lf 1974511))) (node (node (lf 122606352326799) (lf 98964972601396) (lf 122606352326799) (lf 122606352326799)) (node (lf 105015642841239) (lf 14227767372) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101272265) (lf 675616911396077580) (lf 15101272265) (lf 15101272265)) (node (lf 17114783927) (lf 8191327228716233981974) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1384601) (lf 3260685) (lf 8560081975002093977638) (lf 1384601)) (node (lf 127005875298467) (lf 1026938371845161046) (lf 127005875298467) (lf 127005875298467)) (node (lf 105015642808479) (lf 8486529214475047567450) (lf 105015642808479) (lf 105015642808479)) (node (lf 1153045214564909216) (lf 8559982882616152113166) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 3422724115) (lf 3277113) (lf 1153043563685855302) (lf 3422724115)) (node (lf 103915460010125) (lf 9371909846634584522782) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663051) (lf 1022435872735952918) (lf 1663051) (lf 1663051)) (node (lf 909387) (lf 999883785980035092) (lf 909387) (lf 909387))) (node (node (lf 14698111115) (lf 3473779) (lf 14698111115) (lf 14698111115)) (node (lf 12550840499) (lf 1026919677798481972) (lf 12550840499) (lf 12550840499)) (node (lf 14295908548) (lf 1022424879901212728) (lf 14295908548) (lf 14295908548)) (node (lf 16175177961) (lf 6493974572352735019030) (lf 16175177961) (lf 16175177961))) (node (node (lf 8191210140627843072142) (lf 622597) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 11511025036863824265240) (lf 139652204838996) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1126020317460381850) (lf 8191029985643268849676) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 140753998905528) (lf 7010609509406131847194) (lf 140753998905528) (lf 140753998905528)))))) (node (node (node (node (node (lf 155655) (lf 1040507) (lf 6493992592248802672672) (lf 155655)) (node (lf 1297054836638023696) (lf 14228168788) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 12416639157) (lf 139652339056726) (lf 12416639157) (lf 12416639157)) (node (lf 6107603021) (lf 7231844329804901122060) (lf 6107603021) (lf 6107603021))) (node (node (lf 1006739467) (lf 3260687) (lf 7010609516003201613862) (lf 1006739467)) (node (lf 8486322024707362447494) (lf 1008926172224684122) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1144019321196298414) (lf 127558583541864) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1876195) (lf 6936696425724523053070) (lf 1876195) (lf 1876195))) (node (node (lf 14161207443) (lf 3473723) (lf 14161207443) (lf 14161207443)) (node (lf 8707709976289488486564) (lf 9298167906335885885470) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107521035) (lf 1022407285701640218) (lf 6107521035) (lf 6107521035)) (node (lf 109412288176133264657432618) (lf 828750296124751892) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 120407194820747) (lf 3187075) (lf 120407194820747) (lf 120407194820747)) (node (lf 12282388627) (lf 8265105214304626065460) (lf 12282388627) (lf 12282388627)) (node (lf 48934106488855) (lf 140754334187576) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303419314353) (lf 7305631311597431685142) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 1204363) (lf 69826975096895) (lf 8560081971703559094304) (lf 1204363)) (node (lf 11476967587) (lf 15301910628) (lf 11476967587) (lf 11476967587)) (node (lf 105016045559963) (lf 131956831289446) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825364451415) (lf 7969822179145682452492) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 42334217707533) (lf 3195163) (lf 8560172052492199690288) (lf 42334217707533)) (node (lf 15637749927) (lf 1035953267547095140) (lf 15637749927) (lf 15637749927)) (node (lf 55531042086981) (lf 140752723214348) (lf 55531042086981) (lf 55531042086981)) (node (lf 1062977070778040484) (lf 7010555459613533536270) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 118208171548823) (lf 3424599) (lf 118208171548823) (lf 118208171548823)) (node (lf 97318524477583) (lf 125355869110316) (lf 97318524477583) (lf 97318524477583)) (node (lf 1630351) (lf 1022425977802244128) (lf 1630351) (lf 1630351)) (node (lf 1941613) (lf 972868784883023892) (lf 1941613) (lf 1941613))) (node (node (lf 34636831121435) (lf 963857190736281630) (lf 34636831121435) (lf 34636831121435)) (node (lf 101716973740197) (lf 139650191573046) (lf 101716973740197) (lf 101716973740197)) (node (lf 122609976533143) (lf 1022439174357893188) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023603) (lf 7305703369191469744150) (lf 2023603) (lf 2023603)))) (node (node (node (lf 319495) (lf 9445881521099197104318) (lf 7305793446681575456800) (lf 319495)) (node (lf 99517413499043) (lf 17046757502) (lf 99517413499043) (lf 99517413499043)) (node (lf 1423205656064065580) (lf 1026943867054456908) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 140202833862815) (lf 747675606019375118) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 10671497359) (lf 3309861) (lf 8560262128882793775160) (lf 10671497359)) (node (lf 11745452195) (lf 8412535039611866890270) (lf 11745452195) (lf 11745452195)) (node (lf 12027736542807803314182) (lf 140754333843470) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1908841) (lf 8191210130727875624974) (lf 1908841) (lf 1908841))) (node (node (lf 2214797333) (lf 3514795) (lf 2214797333) (lf 2214797333)) (node (lf 1450033) (lf 11677564974) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 1044959919126413348) (lf 5839167571) (lf 5839167571)) (node (lf 16980484269) (lf 855787287454646292) (lf 16980484269) (lf 16980484269))) (node (node (lf 52231030431767) (lf 963864887183458348) (lf 52231030431767) (lf 52231030431767)) (node (lf 93696104730988573316399126) (lf 131953878499386) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12691792317210304249880) (lf 140753059471464) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 8523800663) (lf 8191210135125922136086) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1187975) (lf 3514795) (lf 1153018272636338212) (lf 1187975)) (node (lf 88859811084653856798556166) (lf 1008922873689800788) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823216705567) (lf 9372026969911710318676) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510288929) (lf 7010438366023221690382) (lf 6510288929) (lf 6510288929))) (node (node (lf 11879456911) (lf 3326257) (lf 8191327249606954909756) (lf 11879456911)) (node (lf 103915728511147) (lf 954849988058906654) (lf 103915728511147) (lf 103915728511147)) (node (lf 7047159881) (lf 17181728788) (lf 7047159881) (lf 7047159881)) (node (lf 132506789388489) (lf 738672804676943892) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10404224882845061103626) (lf 3457387) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 797232803100295312) (lf 12080218164) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 5704933397) (lf 1022418282294476848) (lf 5704933397) (lf 5704933397)) (node (lf 2089199) (lf 140751984590868) (lf 2089199) (lf 2089199))) (node (node (lf 105014032031887) (lf 12214902838) (lf 105014032031887) (lf 105014032031887)) (node (lf 135801968320663) (lf 15435874380) (lf 135801968320663) (lf 135801968320663)) (node (lf 6107521051) (lf 855760899175251980) (lf 6107521051) (lf 6107521051)) (node (lf 17249001689) (lf 6493974574551758274586) (lf 17249001689) (lf 17249001689))))) (node (node (node (node (lf 548875) (lf 2089211) (lf 8560027928508030550048) (lf 548875)) (node (lf 10625756950164884619280) (lf 14362386518) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12416622745) (lf 131956025983066) (lf 12416622745) (lf 12416622745)) (node (lf 8389402709) (lf 7231862344203410636812) (lf 8389402709) (lf 8389402709))) (node (node (lf 5033385995) (lf 3195157) (lf 7231952435987167510576) (lf 5033385995)) (node (lf 3288670247) (lf 1035947769988956250) (lf 3288670247) (lf 3288670247)) (node (lf 1597507) (lf 1022401787203895308) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 8191075022739054264334) (lf 1876069) (lf 1876069))) (node (node (lf 10182836929063844724740) (lf 3350935) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8707709976289488437388) (lf 95669054717996) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698504387) (lf 1022424877887946778) (lf 14698504387) (lf 14698504387)) (node (lf 1941707) (lf 972865486348091412) (lf 1941707) (lf 1941707))) (node (node (lf 12684894363) (lf 3416479) (lf 12684894363) (lf 12684894363)) (node (lf 1482805) (lf 9371954894725486215220) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 1022435875286089788) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974965) (lf 1153009475603660822) (lf 974965) (lf 974965)))) (node (node (node (lf 1597587) (lf 14093884496544902398014) (lf 7969822190140798730272) (lf 1597587)) (node (lf 12013887651) (lf 15436144742) (lf 12013887651) (lf 12013887651)) (node (lf 105015911211163) (lf 139654083887216) (lf 105015911211163) (lf 105015911211163)) (node (lf 12913153249393756520478) (lf 7010609501709550452748) (lf 12913153249393756520478) (lf 12913153249393756520478))) (node (node (lf 9731940491) (lf 3408159) (lf 1153030368069730352) (lf 9731940491)) (node (lf 12416589993) (lf 1080990363332509798) (lf 12416589993) (lf 12416589993)) (node (lf 117111478853827) (lf 1022401787338113038) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731273252903) (lf 8560081961807954444302) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 118209782145171) (lf 3227993) (lf 118209782145171) (lf 118209782145171)) (node (lf 131403519221903) (lf 139649520484396) (lf 131403519221903) (lf 131403519221903)) (node (lf 14966939791) (lf 1044959918857977888) (lf 14966939791) (lf 14966939791)) (node (lf 7584194605) (lf 882802288551657492) (lf 7584194605) (lf 7584194605))) (node (node (lf 52229017165847) (lf 1008893186875850782) (lf 52229017165847) (lf 52229017165847)) (node (lf 103366442524850) (lf 7896161326730020814902) (lf 103366442524850) (lf 103366442524850)) (node (lf 8191327264458147414166) (lf 1022435875957178438) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1859795) (lf 1153018271696814102) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1368199) (lf 141304359002337) (lf 8560181050895361425440) (lf 1368199)) (node (lf 125905692598437) (lf 117656804573260) (lf 125905692598437) (lf 125905692598437)) (node (lf 12685107373) (lf 8043744303011894837332) (lf 12685107373) (lf 12685107373)) (node (lf 17114587355) (lf 882783596853755918) (lf 17114587355) (lf 17114587355))) (node (node (lf 11745222795) (lf 3260711) (lf 1153049060304551992) (lf 11745222795)) (node (lf 12550758539) (lf 8855274911780210950174) (lf 12550758539) (lf 12550758539)) (node (lf 127008023060679) (lf 124805575901204) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454243881) (lf 8191237152325639897102) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 5972959257) (lf 3457381) (lf 5972959257) (lf 5972959257)) (node (lf 62125695672337) (lf 123156980039726) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430150867) (lf 1022418281623388198) (lf 14430150867) (lf 14430150867)) (node (lf 8523751535) (lf 140750105313300) (lf 8523751535) (lf 8523751535))) (node (node (lf 88521357615247) (lf 11678031918) (lf 88521357615247) (lf 88521357615247)) (node (lf 105015777091751) (lf 7896161328929044070458) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272279) (lf 5903597691702104670220) (lf 15101272279) (lf 15101272279)) (node (lf 7986667575) (lf 7969876227838769135638) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1187973) (lf 3227913) (lf 7010609514903689986084) (lf 1187973)) (node (lf 100616656707747) (lf 1135023663390621780) (lf 100616656707747) (lf 100616656707747)) (node (lf 69823216607263) (lf 8855446079352376918102) (lf 69823216607263) (lf 69823216607263)) (node (lf 17248821471) (lf 8191029986742780477454) (lf 17248821471) (lf 17248821471))) (node (node (lf 1187981) (lf 3408183) (lf 7969876249829001691198) (lf 1187981)) (node (lf 103915460059277) (lf 7896161313535881281566) (lf 103915460059277) (lf 103915460059277)) (node (lf 15638012103) (lf 1022407285433204758) (lf 15638012103) (lf 15638012103)) (node (lf 16175145161) (lf 891795194289242132) (lf 16175145161) (lf 16175145161))) (node (node (lf 10671579283) (lf 3408241) (lf 10671579283) (lf 10671579283)) (node (lf 1080961229026295952) (lf 123157382692916) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 48933972254741) (lf 1022435874480783408) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856913457) (lf 5903651740395191353366) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 122606218043535) (lf 1135007170581987382) (lf 122606218043535) (lf 122606218043535)) (node (lf 9076626847213796245654) (lf 117661971955796) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066955) (lf 1044912086343385100) (lf 122610245066955) (lf 122610245066955)) (node (lf 16577667257) (lf 1153009475872096282) (lf 16577667257) (lf 16577667257))))) (node (node (node (node (lf 1138821) (lf 14020088513050675347516) (lf 8560036935707285307424) (lf 1138821)) (node (lf 15100813471) (lf 14630821978) (lf 15100813471) (lf 15100813471)) (node (lf 34638576115739) (lf 126458870415456) (lf 34638576115739) (lf 34638576115739)) (node (lf 1567320846489043028) (lf 7231916387398939181068) (lf 1567320846489043028) (lf 1567320846489043028))) (node (node (lf 13624254603) (lf 3326229) (lf 7010609521500759752752) (lf 13624254603)) (node (lf 3825541157) (lf 1144034161046044762) (lf 3825541157) (lf 3825541157)) (node (lf 13624713411) (lf 1022413881831981068) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304280612) (lf 6936714440123032567822) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 10182981059645284720644) (lf 3260741) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 34637904994343) (lf 8043591158634331406380) (lf 34637904994343) (lf 34637904994343)) (node (lf 5167996941) (lf 1044959918455324698) (lf 5167996941) (lf 5167996941)) (node (lf 1958091) (lf 792723697592205332) (lf 1958091) (lf 1958091))) (node (node (lf 10738679948) (lf 3383707) (lf 10738679948) (lf 10738679948)) (node (lf 64325524332597) (lf 116560447045686) (lf 64325524332597) (lf 64325524332597)) (node (lf 119311441748119) (lf 140754334220348) (lf 119311441748119) (lf 119311441748119)) (node (lf 974931) (lf 8191093041535610290198) (lf 974931) (lf 974931)))) (node (node (node (lf 172037) (lf 141304358953151) (lf 7969840204539308245024) (lf 172037)) (node (lf 88253503491431971867082756) (lf 16107233392) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9224227824150619963546) (lf 1026937269984591948) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101321435) (lf 8560172032700990390284) (lf 15101321435) (lf 15101321435))) (node (node (lf 1171471) (lf 3244321) (lf 1153043562209460272) (lf 1171471)) (node (lf 1400875) (lf 1144052852743716988) (lf 1400875) (lf 1400875)) (node (lf 954873085387358340) (lf 1022413881966198798) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 131407277777063) (lf 8560117990604973473806) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7896026202252887867526) (lf 3391835) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 131403384938639) (lf 98967723868206) (lf 131403384938639) (lf 131403384938639)) (node (lf 1974473) (lf 1022413883442593828) (lf 1974473) (lf 1974473)) (node (lf 8389501005) (lf 1044931877552914452) (lf 8389501005) (lf 8389501005))) (node (node (lf 17044242358287) (lf 1144001175831429150) (lf 17044242358287) (lf 17044242358287)) (node (lf 1499191) (lf 8486529194683838267446) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 140754334302278) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566565) (lf 1153022669743390742) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 204817) (lf 17249050849) (lf 8560289137286418513952) (lf 204817)) (node (lf 8412490009117514285188) (lf 125353251864652) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 16980091053) (lf 8855401042256591503444) (lf 16980091053) (lf 16980091053)) (node (lf 14967038111) (lf 140747017977870) (lf 14967038111) (lf 14967038111))) (node (node (lf 1140973581) (lf 3440941) (lf 8191210156016643063868) (lf 1140973581)) (node (lf 26941055082509) (lf 117658348077086) (lf 26941055082509) (lf 26941055082509)) (node (lf 15503909063) (lf 124807186710548) (lf 15503909063) (lf 15503909063)) (node (lf 13282160193960214593576) (lf 1153030365788028942) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 14563877015) (lf 3424615) (lf 14563877015) (lf 14563877015)) (node (lf 11216124826914660876304) (lf 138550143057966) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14698602707) (lf 1130507971215212582) (lf 14698602707) (lf 14698602707)) (node (lf 8523735087) (lf 1044939574134423572) (lf 8523735087) (lf 8523735087))) (node (node (lf 105014166282391) (lf 1144009971790233646) (lf 105014166282391) (lf 105014166282391)) (node (lf 135802102669479) (lf 8486529196882861523002) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622493337) (lf 7305550241306580729868) (lf 123709622493337) (lf 123709622493337)) (node (lf 2023607) (lf 7969885235038023893014) (lf 2023607) (lf 2023607)))) (node (node (node (lf 1253521) (lf 3178765) (lf 1153030367264423972) (lf 1253521)) (node (lf 127005875314855) (lf 981902375571374166) (lf 127005875314855) (lf 127005875314855)) (node (lf 105015911243935) (lf 8412724223781565628506) (lf 105015911243935) (lf 105015911243935)) (node (lf 15101272225) (lf 6493947546356924235790) (lf 15101272225) (lf 15101272225))) (node (node (lf 1204243) (lf 3178809) (lf 1153043563148984382) (lf 1204243)) (node (lf 103915728511117) (lf 8043744273325080887326) (lf 103915728511117) (lf 103915728511117)) (node (lf 1777865) (lf 1022424877619511318) (lf 1777865) (lf 1777865)) (node (lf 893027) (lf 140747554865172) (lf 893027) (lf 893027))) (node (node (lf 12550627475) (lf 3359091) (lf 12550627475) (lf 12550627475)) (node (lf 3959857203) (lf 139650057355316) (lf 3959857203) (lf 3959857203)) (node (lf 118761551708356) (lf 140754334122032) (lf 118761551708356) (lf 118761551708356)) (node (lf 16175194345) (lf 8191048005539336503318) (lf 16175194345) (lf 16175194345))) (node (node (lf 8191075032088930599054) (lf 102263507484730) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 31339772813353) (lf 126458065109076) (lf 31339772813353) (lf 31339772813353)) (node (lf 1126021967331868874) (lf 6789077436038792790028) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 15638143161) (lf 1153018271965249562) (lf 15638143161) (lf 15638143161))))) (node (node (node (node (lf 1138823) (lf 140754468946108) (lf 7231916398394055458848) (lf 1138823)) (node (lf 1335331) (lf 15033475168) (lf 1335331) (lf 1335331)) (node (lf 94905178115550791936065562) (lf 126459138850916) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332690034719) (lf 8560081960708442816524) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 11476885643) (lf 3277079) (lf 8560145030894435418160) (lf 11476885643)) (node (lf 7046897705) (lf 1135030260326170720) (lf 7046897705) (lf 7046897705)) (node (lf 8338874188302428700867) (lf 1022425976460066828) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307766132901) (lf 7305658328797149446158) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 84023517438318590189256710) (lf 3260743) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 91277957943850287122169894) (lf 116559775957036) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1827019) (lf 1022418281220735008) (lf 1827019) (lf 1827019)) (node (lf 2056395) (lf 1044925280483049492) (lf 2056395) (lf 2056395))) (node (node (lf 12617777292) (lf 3506559) (lf 12617777292) (lf 12617777292)) (node (lf 93091568025198314593337380) (lf 125356540198966) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441649815) (lf 1044959920871243838) (lf 119311441649815) (lf 119311441649815)) (node (lf 111830139851395718072385586) (lf 6789194535126662774806) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1351813) (lf 140203773386943) (lf 7969849211738563002400) (lf 1351813)) (node (lf 88255274414894044227608580) (lf 16912539772) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 33539064504365) (lf 1008926169741606988) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202833862871) (lf 675618010907705358) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 9961448981879765196806) (lf 3178789) (lf 8560145035292481929272) (lf 9961448981879765196806)) (node (lf 11745468587) (lf 98966650126366) (lf 11745468587) (lf 11745468587)) (node (lf 1026937276696404100) (lf 1022435872199081998) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 9076870068535266394310) (lf 1153024868229808142) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1677910037) (lf 3195229) (lf 1677910037) (lf 1677910037)) (node (lf 8781442908838841073806) (lf 8264961095818015064110) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16175079625) (lf 1022424878559035428) (lf 16175079625) (lf 16175079625)) (node (lf 16980517101) (lf 972878680487821332) (lf 16980517101) (lf 16980517101))) (node (node (lf 52228882915343) (lf 11543085061) (lf 52228882915343) (lf 52228882915343)) (node (lf 30239992635415) (lf 119859250413626) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287332425) (lf 140754334449752) (lf 53332287332425) (lf 53332287332425)) (node (lf 7852564533) (lf 8191201127926667378710) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 598041) (lf 3195139) (lf 7010510435711887654948) (lf 598041)) (node (lf 1368103) (lf 963886877416013908) (lf 1368103) (lf 1368103)) (node (lf 34638576148511) (lf 9298140914424935563348) (lf 34638576148511) (lf 34638576148511)) (node (lf 1843297) (lf 6124994650483552600078) (lf 1843297) (lf 1843297))) (node (node (lf 3288473613) (lf 3211569) (lf 1153029269363392572) (lf 3288473613)) (node (lf 90673421238059478307651620) (lf 126454441230366) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5973286983) (lf 124809065988116) (lf 5973286983) (lf 5973286983)) (node (lf 132506789404841) (lf 1153043559927758862) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 972878685320454294) (lf 3309929) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 132503030849705) (lf 100067638165556) (lf 132503030849705) (lf 132503030849705)) (node (lf 14698569875) (lf 1022439172344627238) (lf 14698569875) (lf 14698569875)) (node (lf 16175194287) (lf 1044943972181000212) (lf 16175194287) (lf 16175194287))) (node (node (lf 122608365609119) (lf 963869285229969460) (lf 122608365609119) (lf 122608365609119)) (node (lf 100617327796375) (lf 14362001484) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272217) (lf 720652908340871180) (lf 15101272217) (lf 15101272217)) (node (lf 16577781975) (lf 1153040261929697302) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1646745) (lf 3293453) (lf 1153018272770555942) (lf 1646745)) (node (lf 127005875364007) (lf 1035945570965700694) (lf 127005875364007) (lf 127005875364007)) (node (lf 140200551833775) (lf 8486529217773582450784) (lf 140200551833775) (lf 140200551833775)) (node (lf 1859683) (lf 1153006176531857422) (lf 1859683) (lf 1859683))) (node (node (lf 5570207763) (lf 3309881) (lf 1153043564893814872) (lf 5570207763)) (node (lf 130304812884133) (lf 8265123216608507674654) (lf 130304812884133) (lf 130304812884133)) (node (lf 5167996995) (lf 1022439171270885398) (lf 5167996995) (lf 5167996995)) (node (lf 909355) (lf 1044919782924828692) (lf 909355) (lf 909355))) (node (node (lf 14698373275) (lf 3506547) (lf 14698373275) (lf 14698373275)) (node (lf 12148170915) (lf 1135006070465986612) (lf 12148170915) (lf 12148170915)) (node (lf 14497259716) (lf 1022425979412856888) (lf 14497259716) (lf 14497259716)) (node (lf 132507057856689) (lf 6789122477532624715798) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 8191210140077751713934) (lf 1089612) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1405154423445192728) (lf 119861129461846) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 9224371956382669815962) (lf 8559964867118130970636) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 135255501242552) (lf 1153024869035114522) (lf 135255501242552) (lf 135255501242552)))))) (node (node (node (node (node (lf 548871) (lf 1007707) (lf 6789140497428692369440) (lf 548871)) (node (lf 10625756950164884619280) (lf 14227767303) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12416639145) (lf 123159932829786) (lf 12416639145) (lf 12416639145)) (node (lf 8389353557) (lf 7969714092754625363980) (lf 8389353557) (lf 8389353557))) (node (node (lf 1812045835) (lf 3293455) (lf 1153024869840420902) (lf 1812045835)) (node (lf 8486322024707295297670) (lf 1008926172358901850) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1144019321196298398) (lf 1022395190134030348) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1892579) (lf 7010483402019495477262) (lf 1892579) (lf 1892579))) (node (node (lf 12013756563) (lf 3506491) (lf 12013756563) (lf 12013756563)) (node (lf 8707655931444491223180) (lf 9371954882630858309662) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1663171) (lf 1022408385213284378) (lf 1663171) (lf 1663171)) (node (lf 1958125) (lf 855771894291628052) (lf 1958125) (lf 1958125))) (node (node (lf 120409073901723) (lf 3219847) (lf 120409073901723) (lf 120409073901723)) (node (lf 12550824099) (lf 9371909858729212428340) (lf 12550824099) (lf 12550824099)) (node (lf 52232641470535) (lf 1022424880169648188) (lf 52232641470535) (lf 52232641470535)) (node (lf 16175145137) (lf 7969714098252183502870) (lf 16175145137) (lf 16175145137)))) (node (node (node (lf 1335435) (lf 69826438225983) (lf 1153018272367902752) (lf 1335435)) (node (lf 12013838499) (lf 15301927012) (lf 12013838499) (lf 12013838499)) (node (lf 103916399648923) (lf 138553901154406) (lf 103916399648923) (lf 103916399648923)) (node (lf 52232909938719) (lf 8191183108030599725068) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 9887652990688889487364) (lf 3244315) (lf 1153029268558086192) (lf 9887652990688889487364)) (node (lf 11879653541) (lf 1035953267681312868) (lf 11879653541) (lf 11879653541)) (node (lf 97926090784102505085681668) (lf 140754333827084) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1044961022799544484) (lf 7305703364793423233038) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 118209782161559) (lf 3490135) (lf 118209782161559) (lf 118209782161559)) (node (lf 131403519221927) (lf 126455380754476) (lf 131403519221927) (lf 131403519221927)) (node (lf 1958111) (lf 1022435873407041568) (lf 1958111) (lf 1958111)) (node (lf 7584194661) (lf 1044926379994693652) (lf 7584194661) (lf 7584194661))) (node (node (lf 52229017165851) (lf 981871586225405957) (lf 52229017165851) (lf 52229017165851)) (node (lf 103915996995749) (lf 981884780365316150) (lf 103915996995749) (lf 103915996995749)) (node (lf 135804653068439) (lf 1044959921273897028) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056419) (lf 7969786155846221561878) (lf 2056419) (lf 2056419)))) (node (node (node (lf 581639) (lf 9408965512754617893054) (lf 8191237162221244547104) (lf 581639)) (node (lf 125905692565667) (lf 116557158711372) (lf 125905692565667) (lf 125905692565667)) (node (lf 103916399665325) (lf 1080987063388209228) (lf 103916399665325) (lf 103916399665325)) (node (lf 14967070935) (lf 792711602964168718) (lf 14967070935) (lf 14967070935))) (node (node (lf 11745239183) (lf 3162407) (lf 1153040264211398712) (lf 11745239183)) (node (lf 12550791339) (lf 102265185058846) (lf 12550791339) (lf 12550791339)) (node (lf 98531217821732469624815622) (lf 124804636262420) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454243941) (lf 8560145012202737745934) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 3825410069) (lf 3375461) (lf 3825410069) (lf 3825410069)) (node (lf 62125695688749) (lf 116559910174766) (lf 62125695688749) (lf 62125695688749)) (node (lf 6107603027) (lf 140752723410980) (lf 6107603027) (lf 6107603027)) (node (lf 1135039063399366828) (lf 882808885621522452) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 52231030431759) (lf 1144008872278605868) (lf 52231030431759) (lf 52231030431759)) (node (lf 105015777091763) (lf 138550948364346) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709622509781) (lf 140754334580840) (lf 123709622509781) (lf 123709622509781)) (node (lf 8523800631) (lf 8560145016600784257046) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1253511) (lf 3383707) (lf 6936804524210208047140) (lf 1253511)) (node (lf 88859811120682653817520134) (lf 1008922873824018516) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 34638307647519) (lf 8265123247394833252438) (lf 34638307647519) (lf 34638307647519)) (node (lf 15101321433) (lf 7231799294908138962958) (lf 15101321433) (lf 15101321433))) (node (node (lf 1187983) (lf 3375413) (lf 1153040264479834172) (lf 1187983)) (node (lf 97318390292621) (lf 981871586225782814) (lf 97318390292621) (lf 97318390292621)) (node (lf 13490512069) (lf 17181925396) (lf 13490512069) (lf 13490512069)) (node (lf 132506789388457) (lf 792716001010696212) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10404368998033136959498) (lf 3539307) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1080961229026328744) (lf 116560312827956) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 46734814781461) (lf 1022424879364341808) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114718383) (lf 1044957166320730132) (lf 17114718383) (lf 17114718383))) (node (node (lf 122606218076303) (lf 12214255623) (lf 122606218076303) (lf 122606218076303)) (node (lf 7010591510958326464662) (lf 16107044940) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909905995) (lf 882782497342128140) (lf 52232909905995) (lf 52232909905995)) (node (lf 17249001657) (lf 7010483408616565243930) (lf 17249001657) (lf 17249001657))))) (node (node (node (node (lf 286739) (lf 2056411) (lf 1153011675298037792) (lf 286739)) (node (lf 1297089471455625232) (lf 14362001415) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 833265998702641304) (lf 138553095848026) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 8389402701) (lf 8560027917512914272268) (lf 8389402701) (lf 8389402701))) (node (node (lf 9597722763) (lf 3227925) (lf 8191183127821809025072) (lf 9597722763)) (node (lf 3825541159) (lf 1080983766262743130) (lf 3825541159) (lf 3825541159)) (node (lf 4765294659) (lf 1022405085738827788) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 8560009904213916385294) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10182981044251920580612) (lf 3547567) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1433647) (lf 98967589650476) (lf 1433647) (lf 1433647)) (node (lf 14698504331) (lf 1022425977399590938) (lf 14698504331) (lf 14698504331)) (node (lf 1941675) (lf 999887084514967572) (lf 1941675) (lf 1941675))) (node (node (lf 12684845197) (lf 3441021) (lf 12684845197) (lf 12684845197)) (node (lf 33538661834789) (lf 102266795671606) (lf 33538661834789) (lf 33538661834789)) (node (lf 103367511432038389123694614) (lf 1044959920737026108) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 958547) (lf 6125057705276382412822) (lf 958547) (lf 958547)))) (node (node (node (lf 1597603) (lf 14093884496544365527102) (lf 8191183119025716002848) (lf 1597603)) (node (lf 8338730055520019054755) (lf 16107044869) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 102816351084699) (lf 139654889193596) (lf 102816351084699) (lf 102816351084699)) (node (lf 12913288357932669026334) (lf 1153024868095590412) (lf 12913288357932669026334) (lf 12913288357932669026334))) (node (node (lf 11610988683) (lf 3522847) (lf 8191327243009885143088) (lf 11610988683)) (node (lf 15637815465) (lf 1135033558995271782) (lf 15637815465) (lf 15637815465)) (node (lf 125907571876035) (lf 1022405085873045518) (lf 125907571876035) (lf 125907571876035)) (node (lf 108203214782563847118798918) (lf 1153018271159943182) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 118209782210711) (lf 3277145) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015105904807) (lf 981879282807177260) (lf 105015105904807) (lf 105015105904807)) (node (lf 14966907023) (lf 140752723378208) (lf 14966907023) (lf 14966907023)) (node (lf 8389501029) (lf 891809487940616212) (lf 8389501029) (lf 8389501029))) (node (node (lf 34636831121423) (lf 1008893187010068510) (lf 34636831121423) (lf 34636831121423)) (node (lf 101167217918116) (lf 9371900852629469298742) (lf 101167217918116) (lf 101167217918116)) (node (lf 9076798002144061571222) (lf 1022439174492110918) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1859763) (lf 7231952421693516349462) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1630343) (lf 17249067249) (lf 1153030366995988512) (lf 1630343)) (node (lf 125906229469349) (lf 119855693643852) (lf 125906229469349) (lf 125906229469349)) (node (lf 16980091067) (lf 8265105231896812109908) (lf 16980091067) (lf 16980091067)) (node (lf 14967070879) (lf 972855590743343118) (lf 14967070879) (lf 14967070879))) (node (node (lf 11745353871) (lf 3309863) (lf 7231979464182001549372) (lf 11745353871)) (node (lf 6862972516324592599178) (lf 9297996769550045495326) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14430036163) (lf 124805710135316) (lf 14430036163) (lf 14430036163)) (node (lf 62129454227529) (lf 8560172033800502018062) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5973155865) (lf 3539301) (lf 5973155865) (lf 5973155865)) (node (lf 11215841098488869093392) (lf 125356003328046) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698586323) (lf 1022420480646676518) (lf 14698586323) (lf 14698586323)) (node (lf 7584210991) (lf 882809985133166612) (lf 7584210991) (lf 7584210991))) (node (node (lf 105014166282395) (lf 11677319175) (lf 105014166282395) (lf 105014166282395)) (node (lf 105015777091735) (lf 8265096210403906191418) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564384969) (lf 6493893502061884063756) (lf 14564384969) (lf 14564384969)) (node (lf 2089207) (lf 8191237156723686408214) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1253509) (lf 3260681) (lf 1153024869706203172) (lf 1253509)) (node (lf 127004935774371) (lf 1144030862511161428) (lf 127004935774371) (lf 127004935774371)) (node (lf 105015911309487) (lf 9298167937122211463254) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101321377) (lf 8559964868217642598414) (lf 15101321377) (lf 15101321377))) (node (node (lf 11879587985) (lf 3424567) (lf 8191237178713918963774) (lf 11879587985)) (node (lf 103915728511141) (lf 8043735266125826129950) (lf 103915728511141) (lf 103915728511141)) (node (lf 1646789) (lf 1022408384944848918) (lf 1646789) (lf 1646789)) (node (lf 16175145129) (lf 972859988789870612) (lf 16175145129) (lf 16175145129))) (node (node (lf 10671579275) (lf 3441009) (lf 10671579275) (lf 10671579275)) (node (lf 1080961228892078224) (lf 125356405981236) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 5704818709) (lf 1022439173015715888) (lf 5704818709) (lf 5704818709)) (node (lf 1657386792662171752) (lf 6493947550754970746902) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 122608365592727) (lf 12482723845) (lf 122608365592727) (lf 122608365592727)) (node (lf 9076653869361651826838) (lf 119860995244116) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245066907) (lf 140746883760140) (lf 122610245066907) (lf 122610245066907)) (node (lf 17248887001) (lf 8560036932408750424090) (lf 17248887001) (lf 17248887001))))) (node (node (node (node (lf 1204357) (lf 141304224653501) (lf 1153012774809681952) (lf 1204357)) (node (lf 15100813465) (lf 14630469639) (lf 15100813465) (lf 15100813465)) (node (lf 94905178124558541550665770) (lf 131956428636256) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1826911) (lf 7305703363693911605260) (lf 1826911) (lf 1826911))) (node (node (lf 10403045515) (lf 3162391) (lf 1153024870511509552) (lf 10403045515)) (node (lf 7046766629) (lf 1144034161180262490) (lf 7046766629) (lf 7046766629)) (node (lf 14161584323) (lf 1022418279878557708) (lf 14161584323) (lf 14161584323)) (node (lf 107598382910851810972958756) (lf 7305649321597894688782) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 1237015) (lf 3342661) (lf 1237015) (lf 1237015)) (node (lf 26941189316623) (lf 100067101294636) (lf 26941189316623) (lf 26941189316623)) (node (lf 5167947789) (lf 1022407286104293408) (lf 5167947789) (lf 5167947789)) (node (lf 1958059) (lf 828752495148040212) (lf 1958059) (lf 1958059))) (node (node (lf 12617777306) (lf 3408255) (lf 12617777306) (lf 12617777306)) (node (lf 31339638464533) (lf 117659958689846) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881991) (lf 1022424880303865918) (lf 122610110881991) (lf 122610110881991)) (node (lf 974899) (lf 8560027923010472411158) (lf 974899) (lf 974899)))) (node (node (node (lf 303109) (lf 141304358887647) (lf 8191201133424225517600) (lf 303109)) (node (lf 88255274378863047984037892) (lf 16912449541) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9224218816401005428890) (lf 1135023662652096588) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 140202833862875) (lf 1153029266142167052) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 81604190059559036492267526) (lf 3277089) (lf 1153049059767681072) (lf 81604190059559036492267526)) (node (lf 3154485291) (lf 94568603549726) (lf 3154485291) (lf 3154485291)) (node (lf 1026930679425286276) (lf 1022418280012775438) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 135805324288167) (lf 1153022669206519822) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 7896026205551489900678) (lf 3440987) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 131404458745999) (lf 810743595539005486) (lf 131404458745999) (lf 131404458745999)) (node (lf 1974497) (lf 1022418281489170468) (lf 1974497) (lf 1974497)) (node (lf 8389500973) (lf 140749299908628) (lf 8389500973) (lf 8389500973))) (node (node (lf 34636696870935) (lf 810742499852582956) (lf 34636696870935) (lf 34636696870935)) (node (lf 34638441930791) (lf 12482871354) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777753) (lf 1022439175700070488) (lf 1777753) (lf 1777753)) (node (lf 8389566549) (lf 7010609507207108591638) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 335889) (lf 17248952545) (lf 1153043561135718432) (lf 335889)) (node (lf 8412526037914533249156) (lf 138547391594572) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1135011022429913260) (lf 9298122900026426048596) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 140202699579551) (lf 5682272792713718054926) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 2214731791) (lf 3457325) (lf 8560145037491505184828) (lf 2214731791)) (node (lf 33538393350157) (lf 119857371365406) (lf 33538393350157) (lf 33538393350157)) (node (lf 8486466154191170060422) (lf 124807320944660) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404901) (lf 8191327224318187470862) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 12416458905) (lf 3457383) (lf 12416458905) (lf 12416458905)) (node (lf 97318524526761) (lf 139649654702126) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430134467) (lf 1022424878693253158) (lf 14430134467) (lf 14430134467)) (node (lf 16175194343) (lf 140750239547412) (lf 16175194343) (lf 16175194343))) (node (node (lf 122606352326807) (lf 12080685108) (lf 122606352326807) (lf 122606352326807)) (node (lf 135802102669463) (lf 9372026955618059157562) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564368585) (lf 8190993956846249820172) (lf 14564368585) (lf 14564368585)) (node (lf 17114783975) (lf 8191246163922941165590) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1384593) (lf 3195149) (lf 6789194543922755797030) (lf 1384593)) (node (lf 100617059360931) (lf 1008923973201428566) (lf 100617059360931) (lf 100617059360931)) (node (lf 140200551866543) (lf 9298167939321234718810) (lf 140200551866543) (lf 140200551866543)) (node (lf 141302345441441) (lf 7010456380421731205134) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 1543675923) (lf 3211577) (lf 1153043563551637572) (lf 1543675923)) (node (lf 130304812916909) (lf 8265105202209998159902) (lf 130304812916909) (lf 130304812916909)) (node (lf 1908937) (lf 1022425977131155478) (lf 1908937) (lf 1908937)) (node (lf 892971) (lf 720660604922314772) (lf 892971) (lf 892971))) (node (node (lf 14698111123) (lf 3391859) (lf 14698111123) (lf 14698111123)) (node (lf 3959873587) (lf 981883680853688372) (lf 3959873587) (lf 3959873587)) (node (lf 14497259730) (lf 1022420481854636088) (lf 14497259730) (lf 14497259730)) (node (lf 17248952559) (lf 1153006177068728342) (lf 17248952559) (lf 17248952559))) (node (node (lf 8191210140627843104918) (lf 963872583764852794) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 31339772813337) (lf 131955623329876) (lf 31339772813337) (lf 31339772813337)) (node (lf 1126021967331868826) (lf 7010438364923710062604) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 140753999036632) (lf 8560117997202043240474) (lf 140753999036632) (lf 140753999036632))))) (node (node (node (node (lf 1204359) (lf 139105000063164) (lf 7305703374689027883040) (lf 1204359)) (node (lf 2617548835) (lf 15033171975) (lf 2617548835) (lf 2617548835)) (node (lf 94905178124557991190806554) (lf 131956697071716) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825498701911) (lf 1153018271025725452) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 13624369291) (lf 3293463) (lf 1153025970023153712) (lf 13624369291)) (node (lf 11342766245) (lf 1135030260460388448) (lf 11342766245) (lf 11342766245)) (node (lf 1613893) (lf 1022435872064864268) (lf 1613893) (lf 1613893)) (node (lf 128108474179749) (lf 1153012773601722382) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 84023517546404981246148614) (lf 3293511) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 97318524510375) (lf 117659287601196) (lf 97318524510375) (lf 97318524510375)) (node (lf 1663119) (lf 1022420480244023328) (lf 1663119) (lf 1663119)) (node (lf 2056363) (lf 140748494503956) (lf 2056363) (lf 2056363))) (node (node (lf 1302559) (lf 3539327) (lf 1302559) (lf 1302559)) (node (lf 93091568025196665124454420) (lf 126456051843126) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804250415255) (lf 140754334236734) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056439) (lf 6936768487716607623190) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1613957) (lf 9445881521099734106334) (lf 8191210140623480274976) (lf 1613957)) (node (lf 95119098552483) (lf 17046683653) (lf 95119098552483) (lf 95119098552483)) (node (lf 68723570860085) (lf 1026940568519524428) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025162911) (lf 693632409685622798) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 9961448981879698046982) (lf 3195173) (lf 1153025970560024632) (lf 9961448981879698046982)) (node (lf 11611234467) (lf 100066161770526) (lf 11611234467) (lf 11611234467)) (node (lf 1630279) (lf 1022439170734014478) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394278) (lf 7231979438893234110478) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 2214797335) (lf 3342685) (lf 2214797335) (lf 2214797335)) (node (lf 8781505959783715651726) (lf 8486322024702932336686) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16175079569) (lf 1022425978070679588) (lf 16175079569) (lf 16175079569)) (node (lf 16175177901) (lf 999900278654697492) (lf 16175177901) (lf 16175177901))) (node (node (lf 52231030431771) (lf 11543814188) (lf 52231030431771) (lf 52231030431771)) (node (lf 34638307581975) (lf 123157785346106) (lf 34638307581975) (lf 34638307581975)) (node (lf 103971162662587912732344344) (lf 1044959923018727518) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7852433461) (lf 1153024868766679062) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 598057) (lf 3260675) (lf 1153012775078117412) (lf 598057)) (node (lf 30239724199971) (lf 963886877550231636) (lf 30239724199971) (lf 30239724199971)) (node (lf 69823216705591) (lf 8486511196778003169364) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510338137) (lf 6493929531958414721038) (lf 6510338137) (lf 6510338137))) (node (node (lf 3288604689) (lf 3244337) (lf 7969885255928744820796) (lf 3288604689)) (node (lf 90673421238057828838834188) (lf 131951999451166) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047028807) (lf 124809468690452) (lf 7047028807) (lf 7047028807)) (node (lf 15638257865) (lf 1153049057485979662) (lf 15638257865) (lf 15638257865))) (node (node (lf 1269787) (lf 3342697) (lf 1269787) (lf 1269787)) (node (lf 132503030849681) (lf 819754093328646196) (lf 132503030849681) (lf 132503030849681)) (node (lf 8043744303020015894674) (lf 1044959919260631078) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17114718439) (lf 140750776483860) (lf 17114718439) (lf 17114718439))) (node (node (lf 87421577519247) (lf 1144013270325116980) (lf 87421577519247) (lf 87421577519247)) (node (lf 105015642742935) (lf 14630469708) (lf 105015642742935) (lf 105015642742935)) (node (lf 8265118743802991411352) (lf 738667307118788620) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 16577781943) (lf 8560289131788860375062) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1646761) (lf 3162383) (lf 7010591501604692099110) (lf 1646761)) (node (lf 6715398561535624495238) (lf 1135024762768031830) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 140200551833759) (lf 8855464099248444571744) (lf 140200551833759) (lf 140200551833759)) (node (lf 827491) (lf 6051252710184853962766) (lf 827491) (lf 827491))) (node (node (lf 1812127763) (lf 3359035) (lf 1812127763) (lf 1812127763)) (node (lf 130303739076749) (lf 8412697169198452523038) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107537483) (lf 1044959918186889238) (lf 6107537483) (lf 6107537483)) (node (lf 811083) (lf 140747823333396) (lf 811083) (lf 811083))) (node (node (lf 102815008776339) (lf 3539315) (lf 102815008776339) (lf 102815008776339)) (node (lf 12148170899) (lf 7896161325630509187124) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 1044959920468590648) (lf 1761367) (lf 1761367)) (node (lf 17248952557) (lf 6936696430122569564182) (lf 17248952557) (lf 17248952557))) (node (node (lf 1318945) (lf 622599) (lf 1318945) (lf 1318945)) (node (lf 1405154423310975000) (lf 123159664394326) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 6510305365) (lf 6493947545257412608012) (lf 6510305365) (lf 6510305365)) (node (lf 140753059381432) (lf 8191210137324945391642) (lf 140753059381432) (lf 140753059381432)))))))
set_option maxRecDepth 524288 in
private def p37103 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12f46d5856f12b12a2e5458a8901012a6654c8a9b0101462e8ad886a994f446447648bf917e1fd46de92371842329c40787a90aee2562653c56b19cd21be437810f12d2224261ac5c5155701848c5892e92b3316c3048c34917f48dc610879f0e261dac3c587f7055a03cc27a815b1b8e2aac16882f505de329c6a48033052e490436a8959130e22fc11b821f1ac628948b6524189be138c6da8dab009e00fc0404aab855a204422b8365071a10141d48ce71a920a5c5558a25247f1c7c389916d010201241a14aab806a0c3c407880d1022121c1948323033e33146b1821f155608e465388bf007606444c380811a6222cc545860301ae05141034aab808200cc04280d5016e08e444188c193022302554caa91556020291bc7a70e26204437192370f161a941778456a47b039c040523b82b6020291ccc210e6e2c9291bc7a70f3e1b8c3fc83a90d4948d60a0814f0b19207e405881ea457106c91585eaa4670fc41f4810102a604ca918d20f0bf61c8c2ae855b05860afc018522f8932124c2ba522d82e2443e226910ea39720343b391caa4572424487893aa45320343eb875f1081489e404845f23d148363e6920c9033202c40c522581de086a492c9831249488e2a785f492c71d3431287c512c548864878908a43f23c490ec97312ad465e404845f232d486e26a86bc9057264c47f880510561e5c20b5219a282262290bc771068a0cea90ac0f30a8201fc1b752138f861d44414521184fa0cf2907c7190f5a17ea906c1190789482e2798080a37f20448828437220e0e1c1c491be914726144515209916e481e8c58060a20b204439082cb059a4412902c8b511f3260447c5203926223f64a188fca40315242c651ff8e9a20a28fec9650e0947ee3ac883ea3f31cfc28491d6a3ef1f6441f51bd90221ec41c38389237a17f28fac56b21e5262e408898b0bed47ce408817d0bf217dc390898b8f6210e2431c863131547c61c091a090cf219c4c48814a3df204416384770ece211c3d28438a3c305c48f051d5a3aa24928f6c7b10aed20be402882ea3d71354880512f902244ba8f4c7c710594636030918d07fd479e0808138a3cb1d343e38828a3c716e42c651e190220e042388432a3bf15442a98030a3bb204423c884686d720440c3910286cf0dac03b83669f33046423382611f31476e4088187236d16ce3f0812f07e116b62d987a30b5947663aa88050f8e11a441551d78eb61c8a8eac9831331474e2858507006147468cf91cf900a1f0c3a8882a8d671a0435951cd8d0e1d8426a87dd0d85472e23b8840a39311f442051c7854a0a7c35251c58d0e1a2c140496392c620a24b0c86712c21c1249cc705131226544b0486590ca24e28e1c5d5010146c640891b0a383263449a51bf8a1e46f62868030a27b44f449a51bb8d8e1ac24aac955133146e6344868b006146de2aa864b0bf9248e4b98922a36b262c4c6896ca36744244b551b1889e207a8d7c74d235b201441551ab8d0a1d0435251a9902246528d3c22b07020a1a8d2c0cf058e11d419f51a38d0a1d0c8b851a18fc204bc1f5519fa326264a8cec7b10b6925564c18954a33711342185199861603ac1b6519786ee105a414c805105146560b88438a32726544c448db92e6236a8c8c04d04fe1d8c8a9518f87fa01848c6c8fb231725a443746b5870a1ecc08283ea864f013435a83270501462601e829f0446095a8c3c3cf081d461602682a1064609fa8c1c88d02d7261c459416982d600240b4518181b608128bfc37b086145f609887e1026545ee1bc83eaa2031f7c88051798b2216643d95177a2ee406414e9024a2ef0a6414d9030a2d31ae42769168a2eb088c12a5111888244428b9c6850d1212da826c2a1053e0c12822d045209a136c824504589be138c82242cf865e10b411482cea2e320441608722a2df00ec17f80b2a2d301348b4500585360a5c802516d809a0a8c040516b85320fe28b4c283005e135a8b3c04f09da02028b2c2f506dd458e343880d0fae1eca8b0c3b1081d457e0c683b0a2bb06441d8515b930e22fa8a7c04d229d454e14f9152a2b3002c00082350e6608e28abc40d0dc62dba8aac1570435454e02682230505454614f82a520d1453e1418019010124664c289188c8b0854322867aa29b202c3a0881aa29720143e3846b1061452627b8080a28f25e44c18902a28b153c890c80f0c6a44828a1c0750bbd162e2a285b90b1506163b48530830306040c28030a283265447f513f900a0ddc3e3841f223620aa89ec863132d44ee09781fca207440c2fe5139899e00c289bc80508c61d5415d882f2236106a889c67f0f7a1ccc8895135825e16ba899c37b076144c634286a2a25f10d4387881ea25b226c4c08882a2571f843d95129901e442a893c4f10fed44960b0841e839304640e45123901e155432391218a1217d288fc80f0aaa191c28485fca23b1ee439b84431029445e402911ca223201488b8867131244444808863132e4476416882f0f1a1bcc40a511188321e44888511b932e44664c68900a22f201447f899308321e5c416511586ea105a889c2330d31444620d86f71029443e1608434a21b0e04245510b8a1215542fe49638e0a265c4c68962a21326544c951078bf61ec421b51058bf6440e2ad855d00614406343876304fa1b0a87fc7db108d) (ReplayFast.packedGroup 6 0x12144e689f113ca28ac23182611e45291e5238a249e4741fc791839720b9291e4f289cd145609840318071003209fc01e8a47137e08cc82f527d80de01b42f3927d14821f3c8fd925d03ba190410d527d92a2179c93e928594821f3c8fd925d0cb2120a88ac2bb222949f62f38a410f9e497401d927f084a065274ac6db0fa22a72172c2e50e45254601f86a312a228924b2d19b04ba0d1418e49518faa28e41c6806d00e2179c4b283652336254422b803d137e110c119906e92a301b403883650e5e19fc3dc8381221629044df8443046627345158755056e1f0c74a845908da26848ca87170f161b1434a8947129626544c1895111aa1ac418a82dc9d2b1cbc401803d20e228ac3e189cd056e1d54031867f00da005401e847101a2268493e86c50d2a251c4a58995130625444c988d50d6220c416e8e31062e109474a527d8eb61e2a8cdc6db23271d5c3c5510b88e64972718c6170c5218ac50a910b1419259651c872f0cfe1f54401803b007e179c93e925d148227343aa919b13e210fc15d837508c6105c482897312ca1c144fe85150a2238c2415c815232620aa941d0d70d1e433a8cdc3810582466a940c625105149fe01d819ca4fb28e422c872f0f72200c4e68a4713e210fc15d837524f7105c47fc86711fd474640191d1102949662b69258a4f30e2c3d9527790120aec22d8416a4eb267c8e74a47807600f4523527386f611241d85271873a25364a6897311d549be22b906ea4db00ec01e835b057a0c1a935c2dd24d3252c4c188d4a4cf236c48249799306150c4bc5147a28e1e72932c03d24c70de420283aea4c30a2c6af525180c249440554a478582291a92fc06d00e20d9292ec75910812a763ab86be94af153c2bd46a38d0a1b8c3514a47889a0c2a2f3c5e7101e295c5238a910a6e180454e525b8b9216aa523c03f101e1ea4308857b148d491e4b9894c94af295c52786030a6e2942523ca470c1229828c5c5d30af121fe020898510fe02e26e1cac71b7b11ac5c7486d930221b40304db59572118c5634dab80c2462c11a4d9f8f6a1cbc33f83af075a08c421d8695102a358e4a58983131d352643f898511624602698c1530101340619182809393165c2ce81fa92ef24a444bc985112d22fe2ee80809003055c400471f931a25dc3ce45e7917e179c92389c90a761c7c3d485768f3f1e7c58c843f161d1e7e220844316c51c7e3cf89c90ff61e1c36d86ef0d1a35d46de8db5010204ec206815702a610246738d311a0200d407b80df0086358c38f8283231200bc6a484b9052636ac270856d10df21bc030471f808635d406f880d0e3e1c4c408833d0676121c0cf81f11b86160c3318c49040e35466a8889a9ac720344088285090a358c6cf83bf062a2ce26dacdbd1aea1ea43cf871f0e26012c024804d009e34046628d63067a36d42d883170b0a274a92cd255021e495e495888d930e2232625c6091895495627085c4a4a701840539251944e21aa496c92d130231de45a820e939314ec4e44c418c063102443c8e31286221a4e4c7f50f0e1bbc63b85d91392020263bc68d097a36146ba8dab13920a6401c8081027605546808ce701ee15bc087888d130e23dc1fe83ff07760e341cb8d6323123522630cc590c2230f24e4c71300921c7c026833d00961e7c3d583ed1b0a35d46808cc51ac60eec18b89c8989303dc08e4c418c0e2fc261bcc41186e31243028c60986f17fc3008c36988331dc620860b18b9493e0aa813090ef0d4c1fe88f911bd05ae0b58876a49b135c298524b8a7e0202924cc2f08c62d52920c955185d23be4c188eea47f1ef48abc98312f325e43ce4dc7930224b26c8c8b11b17261443f4d55925a35464c088b4955f0cf419d80cf090d25565e3845f17451abe3e187510b6216bc30b84bf106225543574a27930e21da4acc159100303bc04045e7917e491c3d3879f0e261e2c3fc9157055a03cc2f38959010245b402786bf10022aba2f3c5e712b300f401f8dc71a921a3c6d545e78f6a1cbc079879f0ff2455c33f85e69003371c6b186ad1b69179e38987a70f3e45b435f82ad0102013c407880d1002204452289f3143228b43a887c312b20d6c91f89c108b20ae42208d5108ae10144f483770bce465a4acc80d148a1f0c3a8880f143220444f9880113a2118c15d8959080a276421f8375082e179e4828903121225cc4c1890f12ca25e44cf87050f3a179c4184959901a291440889f313a2118c24289e904c2355245fd2470f4e1e7c3898811117e256451386e30f161a8c3fc86a5055a03cc01f808122da013c35f8a3d13e628b46a88441087e270412889d89aa336446a886ad1b15289e92387132482289c15686ef0f15491e3cf86ed248b13d43fb4a2792b222fc9238c211022365451383632489491e4ac88bf0e3e20446108d95144e03b41849245978211045924a27944a289c040524381e20202920c8bf1b2a490c920843f1841490e4088bc0a4831eac1d68b6ea46f02c41844959917e1eac40891570dc636544ac8d85075a339c1c98b6e92b31b8c61086e312b1455e3cf87f702b61fe24acd157087e2f0245fc79f117e1fe43fd92371842490437686ef101e490c4ac85d3248a180c29d8a98a48b31d43078c3ea487203c303853b151549063cf88bf0ff21bb43fd92371842203c03785d919ce)) (q (ReplayFast.packedGroup 6 0x2fa05ec04101790996022826484cf01141334263808a098a08ac035022912ae01c84aa847b00dc11e4269808a09a2089c0350225043e01a810e898b011c26244c7808e131a261c0470985132602384c8905b201441646b18d021ac24a2c98d129121ce4ca887290e32654438485f92d2217a48ac969122923364b488cc918725a4461487b92d221ea470c96911c122164b48884923b25a448e490f9302256a465c9811195226e4c0889a911f26044474221921e0882479c90f11e5236648788d8915f243c4574927928a249a4afc97323f9252e4b9897091d3260c474493f9306252a486c90d127d245e486891692bb24344af4933921a24ca490c90d1241250e4a1895c91c7250c47148cf9286233a462c943118921764c3885c927b261c49e4913930e244a452c9871149216e4c2885a928326144a048c7930a231a3cec97f0f3922ee4be879c917325ec3ce487392ea1e72382c9670e09088645d822090e322e4110406190e60182435c87100c121a6435806090c321a4030401390c2004a42fc85f0025217642e801292132424487899f106124d63a586812375106e314846502c210643cd880508361c0c3cb86fd1062265c4c689350bd5105e4048416883f202420f44199012106220ec809083920c640288308bd7201c2f546958cfe1a5234bc67f0d2d1a6633f8698a49f012c9274a47901a291a92ec80d24b92a763438a9ca21f2044887522d902248b28fdc80d23f547de40691f6a2fb012c8be51a7809a469a193c2a1064d464614f9190a38f1a148e351a58ed246928f3c04b23cd46de40791b6a2ff20448bf5175853e45d2167c09d059d45a61529168a2df03b48b751518546454213fc04d04fd0a060268280850701341414287809a0a1a26bc04f09ad210e4068842908320344204845901a211241fc80d107d211e4068846a1ff203487f4285809a0a1212ac03d04a917e640785f88bef203c2fb4439902210e22fec80f0bf917d640785f48bf7203c2fd5223901e488a94ec80b103908be345822e893b1a2424e46c38d0e1b0a099c04b026504d602581348273012c09c4137809604da068c04901a102ce01d80b28263012c09846a58d0a1a92353c6850d4d1b0634386c08d7f1a1c35f46bd8d0e1af2129c03d04a5096e01e825a84af00f412b4259807a096225bc03f096d12d601f84b4897700fc25d44b9807e12e225ec03f097910c64088430886720442194435902210d221bc811086d4476401911c8d531a14354481b9016206a82dc03d20b51a8e39d86a2a41f203c90751c5809a47128b9c03f22e5384616b82d31c21216e42d8012a537034404c809b81361c8a94ccc2b16aa0d1c595529789ae1a2424c87b2a5231ecc0859290a52b1c6c16682cb0f664a4e2ab855900614a4638d9290a4b3052401c9258a5231c6405091b883df0fa40f783eca51f06740cb809101654a3615e80e701da0cf48a98306a5171e843fb52898092013419e4e958d0e09f474a52878e6608cc16e5285870211c42d9521b8fa61d6c34386db243549f602785aca4f71a2c38d8257060d44d631f9134a0bf102482f5275824e41aa939c7d30b921fea926c0290a164932937c50b24db032c05048bf8bb622fa8e5c15502a61fea8cac7a521131fdc3fc907182b6103a835c5d10b59419e2a787b2a0bf101c040505d8faa1bbc20387f8a0b701a401082569f27012c02683f09f23242448792749f1f44244a34e318d021d4c3e582610d6120ae401882a9327051c8c74951807e254247fc67f128e239c34a839d0d8a0fcc3fc48f18f6a1cbc40ac8031029179e3438e9480c728e4401803f0d46179c478926d00c628944eb89bf0e5e1ed493289e5226627c415c84411326291c52088ff232d291e3e7925c93270ddc93689bf08820ae401f86a3144a1ed4397880308b249ea031c8f124da28e401f86a3007a0e3451289bf088608cc93788f100c62904433c7cf2395018e47882c7007e1a8c512926d137e08cc51c872f0f72179c82e806310ce1e948ca899290cf018c037838d00e2179c51c88f1007e1a8c512926d137e08cc82e840f13ca01b401e807320e241ac1db905f229e1b6c3fc406380de0e3403885e7147223c401f86a3144a49b44df823320ba103c4f2872f0f7201b400b8063007a01cc23a81311326219c3438d3719da453c1dd8d329327268400b806f00c604c44f2867f00da006c01e807100e61f443e98a2b229e135c5068751023218ac7c78f9322961ab44cd92470d29219e47884751342179c51c838d007e1a8c512926d137e08cc82e801700de018c0988071081e2794221872f0f72200c036803d00e6291c515914f0ea23e442128e312296219c4c94f91a0ce3e441dd905aa0bb0b1c1c0846f087205f450a860913f93c8e47588d792e6235a523c75d0db61afc191919a92af41bc7a68397217525462e9857c91e323c451c87ad007e15ec480c9fd0c222812478c03f0d46018c00c803d00e2179c4a88a4710423c8c51289cd13e2275c33f87550576118c932827f13ca121474a87c706ee28ac130908920ba1a3c358895312ae26344b9890111e2465c1e0843b07e60eca899c44920ff00f48994a47948e4a14791c03d24e6275a523d26513ad254601f86a300c60064038895104fe3a5493e8a47104201bc1c68071081e018c00c827f007a) (q (ReplayFast.packedGroup 6 0x3dc437477b82ae038c905477589ee15043bd87750e45016e02f805b00ae24b42df540592422282a01c3970ada15e41d78b809faf011c0218fd6a7bf1d7c42348bda7be22f2922c4f7248950060798540a6d301ec9b453ff8236003c13153fda7ee043a9fdc54f02e617da9fcc7a30aed21163b38481108921d62f18874a7ef245c44a53f5811221fa9f9c4df10d94fc61bc939ea33b1f84097919d0b654fbe3ef876304fa1afa9f6c70d0e420c121f7c745103d0f9e1f787a507cd4fae0a480f70b0a047a9f4c8fd07f54f9e3e887b2a7cb15cc3d953e3827a03dc0e1810f27ba02e29f0d21d11714f7e4638264a73303849cc53dd911e220a9edc69f09714f6608387b2a7af03dc08753d5912623f41ff53d3844e095a9e8c51701554f3e02e805900be08d4462889310fa4f360868009014d4f1e02e80590016003c9e353cb8afe177a9e4c3d707961eca9e3c0a726d6043a9e2c22504a94f0e07c810ea78322649dfc88d021d4ef62f193aea7770eec10f8266a75b02149d653b9944e22029dbcc1b17d6183c61753b5821a4dd408e53b386fe00c29d8c08501754eb605c93ad11014ebe07f8167023a226c45353ad944e02a243ac087014e059c45188748f331ebc3d083ec8f271e4c3cc93aba35a4ea688d8416a74f142432785fca2734a4c9c485ab025644e29d2c2a704ad4e8e1d683b127430aa412a539f8faa0fa29cec0ef22a94e6e0d4813f272a03fc441889b0239482e01f920a8f3f1e7c5b98b2b087a2f1a9ccc08f01654e5e2aa85ae98eb187c3128c749ac7358c34947978f2e105a9cac08901714e4e1468268a72336b46ad86ad1b714e3e2b5810e90d72314435538d879e04da4a1c86b12861b529c5c7370f6e20529c4d2930b5d4e1e0858030a24b139c8925385843e08d29c1c2f104a94e0619480e506c94dfe1e6832326094df6408838122554dee1608434a6cf0e049b3537982a204da9bbc10d26eb223444c53738eaa20c2743c1b51d0d4dc61b9931ca2ff0b1c8bf536f852e481a9b6c1190b194cd63989334a6d721ec448536980ea0db29b3c46f058e10e29b2c9770b814a5694a8430a6831f549a0536384fa0fc29b0c10102654d7e2029342a6bb0b042268430a6b704641e153598fb611cc420535788ca2f129aac3810f654d4e3b087dd09aa1af29a8c2330f7a1a529a7c46b12b54d36381841ea69711b4416534988da4d129a3c43f12e54d163aa882ea6870de41d649758fb61d9c4ba5341880a1fea99fc379080a0eaa99ec0db01554cee0b0841ca67308cc1ce4b338e5e1cdc59953378ece11dc4235335894a1a62999c25107614bae224837b25d64c6a8bfc44922fd4c6e224931aa663109c3d9532f84c24832996d1d30e4523ce479879ca657237c994c8f907fd4c9e3ee87b2a64b1f3c4215323811e00c2990c7d10d854c7e12883b2a43f094435243c1a43e0f0298ec6810f96455a98dc37b08652f5e22e8bd6a6331b1435f53178272479c0818432a62b21cc4c45313a4120812988c37724194c3e45d858ca61b04643e691e38a8a478a985c72106114c2608c87cd24014c1e0aa8136a60b0a8c14253038d8a1a92980c54d0aed4bfe03a8540a5fb0dec1d652b9889a4ae297dcfdb03523b5a97cc2fd0e454bde0a88130a5eb09443a186a8a5e705f48df52f1857210f420e52ef8e8a115440f52ed858210c2975c437058e122a897c44f225d4ba6160917ea5cf0b2c972c2cd23bd4b8e0ab8080a5a31f4496852e181ce150296fc49709694b763eb875f107d4b6e3df9156a3ab47542c6529f89fe058494f52d18db2471e35e86c10e0e1d8c8e392d104fd4b668cf8814a5af1d8c35e52d5844e094a969c0e7067d4b4611186a4a59f0dd421f88152432106245dc92711754b3625b8574a5970a9413f517d820245f2964c4a7122e0182963c71f132d4b161638342a5871d0489852c1812e034295fc101257b054c09852bb85621bc295cc2c1086d4ade2248436a56b0ab420750f190d6233c1314fd59faa070487852b3867e0d041628282a5630a4443652af858e10c2956c4651212106a955c37508314aa637887f6a54f08cc47f52a590d6238c1a951878e62461a951c5f525431c3440c529f8572440a94dc767251b1f3c41f527b8ece47da928c375083d49363a08818a46714242fa52318eca47da915c7650c8220fa8fece91035639c28c7c299231d47a615786f0a3930404098435590d6238c1aa45598b5a16ac2ac81308c6718cc8ddc5550be9461e2528692a2cb0aec20f513f8f9e44d63b2883ea24b124c26b51158296463a47fc7bd11fd1abe40286aea21700cc9284d9f9006367a883c80f2461440e404922a92c720144b1506780924a6a680c35925193126342927a932b0074926498d9f2648ca4c3c80f22052076407881c930b20448834983901244924c0c45f227d25fe3f0913492fb203c833497b901a442a4bac80d239125ce404911492e3010c6244969809a3402400c2ad1001259e0a9918692b720148f4494981d64592349c67f0d25043601a810c847700dc11d4237806e08da11cc037047108d601b8234894f00e425344a9807212a2053c033014d02a601980a8815700cc055411f8086047a08ec0430239048602181208237010c08d4111806a044205bc041016d02ee02080ba8173010405c40bf8082) (ReplayFast.packedGroup 6 0x24c04a8722aacf166caa8556589ea05542cd85deaac700d410788b3116a22344368005021d480e2e2920307fd558634f84b6a7b713cc9ed555f863602daa51c29f2945557645a8204aab706d418b80b6aab301dc03f80b3005212d2aabc1b5272921be01a886eaaab123c35684c4aaa70794960555182aa4d82aa7c03b01d20202aa6c51f0a561c8aaa5c4f50ce61502aa4c4db091e130c2538913123554163b28846a4631da4a824c6188fe120413f4c418ca648c261bc497097530ce6208c3718c218343078c329883310461b432d8c9e17d2190c321065a1c8aa0ac0f90ade5052aa3c1e326c155162c2811caa8703b404a80b2aa1f03e41cb810c85c30a3ca8742db85b61bdc1704d558cca15ac1038d550b7d55060aa859b0265099e4678266aa7f00bc12b553d806e050c02184e526dd54ee07c81490ad6495e08792570b7d54e62d08105026554de080924eaa6b0ee41fc514380f2450aa99c28b043e08e2a98c54d0b9215e2a97c2072306043a8a4c0f3229154b601c84e1240d54ae04480b6aa531a544a28952aa4f304c3638c14aa4b025c8dc539b8b0a035c9cd551b8e36546aa91c40529715486025804d0f31370e6e18bc9174a11745714dc39b86117c2328abeaa3f012c08091b902de04c2a8ec4651579334ea7c8d371aee0e6c669551b86164e94184551999920524693504da09a0a0aa8bc393028e0432a8ac13d2a2703dc08d55118f421ebc0ec81d307e1543e1db83f8a9ef042c8dc5261a9ee49846a2550d801e08d2a85c39b270954260a6814519b9541e0709505811e0342a81c03d00760c2aa80c0db29ff021c05353a58d0a1a2c9d254fd83b60d0aa7dc39b170153e6a7c8cd507223332a7cc393072e34e2a7bc297052234caa7ac86b047953ce01c80371a7936ae10f8daaa9e353c443453cd911a4f32a78c88d022953be01a803919b153b60228041196535c6a768d71051a357aa76c29b0522352aa66c4eb299953ae44e811ca9d31e1c95d54e799b6161466354e581f24962a71ccd70ada365a4bbc11d12ee16fa5b7cb6716de12945b254e182d6081aa6fc8b1112e046aa5cc6850d1652e2a6ec68f1a45536e09f811ca9b3011c0218cf6a9af1e843d685b10a4216baa6ac56f1701534e342868b0556095aa68cda90ada36eaa67cd230ada349a624c06d00ee03b40798c48a99b1a1c344859709ad532e51380a6a99313bc25b54c786c20ac43c554c5877633aaa61cd4519c20e5c6bf54c189de52fe07685409f23118c7c88972a97b34dc3478d7aa95321b4a5454bb8f424912a5cc2a904ad52de3de868f073952d66d78db70b0a33f2a59c6850d0e52c603e807b0de152be0bd8177006152b63b2865921fd52ae04f810703114d9620783b526ca047a1eec04307ba39c2555caab0b7d45a6383870f067d3a7e115838a998b4624a5186bb8e8644c22d1c1550b3a04d21eec0451d3e011c76a8cc51986168c0aa859d09d60f7409a802d284a1aec26b43dd80960f941ee83d30ff21ae494b45a3808a3a7c0238ed5198a330c8b485a30b521ecc1ee822b29560a0c15287f6a957011c26a8ed4a94b0834459888d021945a60228e9f008e3b54a529168a95322d41065169808a3a7c0238ed5295645a4a5481530ffd52ae1f283d30ff552a609a916900561ffca53c2a30505529635c86bb0fed528e1118252a0f30c6c83c46c185420abc36054a1870e0b2c21852cb8d864b2c35e549f8d520aac898549d8fce1ecaa4dc0e3258107f6025804903f952660c391bd2931525ea4b8436a933061ca4b8438a37b1ec48de54978e420b2c1668986a92b15242f554938f8e46b2a48c2a904b5523e34387dd2915523644288a8a91715343d95489a5b220a2a43c151026552163d885ef220a10e2a41c649108d52064c8894b0edd46f62fe850f237951fe2aa85aaa8fb13543ee85aaa5031f149404c7790da31daa3dc7d526a951e63a18308a8ef1b143b7535590224d52a3ad10924254ece15f82c3276551ce910899f235951c632a812f0b5951be06e834f014e289c46e546da35a1bf420b546b8fba1af2a34c3810861519e49f8694a8cb257c45c5463a5be12d424985aaa24f12f42799126a8c318dc41f545f8556096aa2ec4f30979516e3d185510fee516627984b6a8af1b643fe458d8f221e343c788ef124a0f0c2c683f30b6e1feaa2ac80d0fb6514e1bc87b2a8a31d34395876ea89f0ae420b544d8d8a0d143b8496389fe258aa25c22304fd4b963d8941d25ca10daa24c50d096d072623581c8a88f09443a18304a88b25144b6544382b25106078821aa87f0dfc1d6543d861a0c2412282c3006150ee2a78576a2f71f54202917aa8731ee421f8814a86f46cc414521f8e86487aa1ad42f02aa04cc927859507b60feaa19c13308fe04d2a18c54101ce14c2a17c103020a0fee3f487b28223017402f83fb282e0442a16c31b04c550ae1cb8234a853054c3fa87ed0d7e0f4ca13c135284b041408187b29113130c4908888a84705542ce8132a84303dc0885321a6421bc2a0fc37d0706103aa0ec387059610daa0dc10d28330fe4a0bc8fd1125505626d848f021e4fdc25354138d5a0992a08c027005e12dc059940f848e50363a186a491a31ab413284c912422342a05c897118e046c131819f061e0342a04c69b096d501e06d80330086)))) (q (q (ReplayFast.packedGroup 6 0x4d8ab44c04b009207eab43c0f306dd262e4c587210bf15a16a4f807f09e6094c352568382e210d2b40c0e506dd59fe32180cf03f1527e354949f04a559f60b89366acf70e042388438acf30b1c23a8438acef25844b5567582a604caa26c7630676513435f5497830e525a31ec63d24f559ce39787b50d2959c6b3794af0bee17e42ae850f006159be2ad850d0be959b6122822eacd70dec95c5669acd21ec42fa56698bf217d42ad83ab048a52bab33d119083d599639f966385820c12b28d3590e2e594290bc76327de09f43629216ac97262437e964aa8d30b04a34496592ca179ab30c2bd0e7e1c8a881c62902c220bc41686fd0df61e54881534f902a467c9a7565fa23a467c9a45529870210da96cc7270d8e54a4b27524ba5b246b229ec53d24950f063e582610782593ab2ed43924324d1ab27c6c71c61513e1ba843d289d55d63409574aac70514ab15203829e480a9f3c68727cd44e632a9138a52b204494a46af8d021abab18c7292c9d57560a296309aab05346aa558d827e56322e0c1490b8154be0a2952ea8b715cca2d541b828e506a468c4df11a150a63439428a52f013c94b54738f8e51caae3c1b52b8d561606d9584ab6f1984adb555b8112556a457c62b115d501e09f95d4839318ac0e44793827e501a37cc6f90f254ab631492acacab0ddcb2a56538ebe594aa49c74d292558e62729638ac67051cb19562b89de58aa921c04b2485543e0a3950eaaab138caaa565b8d0a514aaa2c1432a89542e145950aa98f1cfca63477b85621deaa09c291282550ae14a942a90e3188c9a746838d0621c2110c683044159160759644ac4b13dcb12540989ee5022b2cc453103d0e9615483a4aacb199cab2556189e65582ae1c2a52b850cb6284832ca70b0a2c9c24c498e123122a8dc7092a354fc620293f0a76303549d85383854e4e0a9c6c15327192cce3948b3292e304f44b84969854225a24a4c2ad129125ee3ed897aa4630384918544b853e512a1eec04107b952b623f94aca7bf1f5c9ef5191844646428bac03d22e9595e3b480cf068551ce22f9473232d595615c845f082d594e3eb92ca9d6706a40d68eb2aca311cca34561b86fe586ab27d2d92925495e0a49256ac9b115440d51fb8f9e47ea108c21304220202b25d141082d1bce37986f7275559263ef86c2a4770ab491d5647896e00a40595645854e0bc41b75643854e094a8c2c3cd23095906148868f2c7f087c11b563d8caa16b219ac2c9066a026ab1dc5cd0b594e3e07c8149271d58e60a785c4800f001c253563781ca4b02b1ac7170e4214c29e3d3c7279d58ce1cb811482d705ac10756318ade54bab17c3172a5558b60d1952aa7b70aac34f805d111a58b4168945f04aa0e3401793db022958b6155869f00ba016426c93cd071a095c0179560aadf017402c956eac5700fc07680812c53008c25b562791c222dab12c69b0979588e3e985b4ac4303b40595149855e452204fc09f013a1c8ab0fc51b0e4558760788540ac370df4018561981e20672b0bc0ed033958560178254ac2721fc103524382a2490a653c377078a329c20b51fb909e47eab08c76709022102b07d2b922e258360bc81752371582e3d187faac131cf440c55c7aaae03fcae343419b16225c05c800902350ce61a087170671581e238931aac0b1b649f756038e82207ab00c70f103d57fe4cf882e915f0724457899f229557f691486f0abf7091c11752af87024abaafcc6890d0a12e2afbc5550c9217d2afac729287147d68fa8f52abe717ec0e885f4abe3192c8dd55ef82ce228c445551381ee544a9ebc13d27ad57b60a983cf026157ae903892f0b8557a644a89330b89579e39d86a4abcb1a3c62855e38cea086a9ecd56909ad042608493d8a77b021c9de55e18a4a16d2aefc5e302cd0bae1758722abbb087c13153f5a7ea22c2a70d4e10151576e2758080abb30cbc39155d789c64c4aaeac1a1040d4f2e2b093caaba70e5c1ff53e3810a4f8aae8d3d502190c3627c954e86070c0c387830cab9f246426155cd823e572ea0284c6ab93227448e84c2ab8f44b408d554f82b2553aae2c69f0af517062e093bf1255570e35c8282ab83123c26155bf89e612e29edc56127b513b627684d6ab7b094c35d8256a9bf537c10255bbab260432adcc49309ce12d2adbc145035a5632adac7d90ca65412ad9c5e315f956c61588080ab5f153c2fd55ad87fa227e47e889ea75b035428b93acaa2704f49e09512ab5703549d655a98546103aad3c70d0a6156960e59360ab47074410d55a1810a035405c559f8dc6567639d878aab375094099559981ee5652acbc205240a0ff2acac10f2b2722344598204ab230a3c1fe43db87b60f8c3d94a47909e291aac7c8b3041d563607b952eab17077caa85589891e162426143d187a20f1c3d9487f90fe22c2ac2ca2712265612ac3c7db108526d62a785f6936726d44d98080ab0b145c253800d01514fce02393f2ab07005c00f8080ab03089c1c5557f802a0074040556783c6559a9e6ca27279955f628b80a8aaf701d403b83c70746103aabcd4252a8155de24a84b6aaeb1c7c4a986b2aae71f4c3e884d6aae3123c964556f80be0b549e382371182230c43c8891014e002408743a5874a095aab6c1ad29b522fe29c88beaad74494ab4c7610d7d4f0e0a293c2812b) (q (ReplayFast.packedGroup 6 0x1c34a3087a30be95cae22d8ab8a5471e8c951463982e618e4950564d8e8a59323ebc7d72e551bd637a9438afaf1cf4b2c57d58c9a48cabe9c45325395f463068be8af9f1d04b9257cd819e0612be5c74b0edd5f26481841c9d8740f40d48ec2af730224bdc57c7968a0d1c58d527786ee49da9dac0f727695f1615d8416af431f74bd057c397e2186c5f757c1a4465efe386881eaf7b14242fd57bb892612da9a6d11923824d32a7ec1dd29f95ee60da93aeaf6f1cac3b957b58e9a1dbabd9c2d728dd2cbe301860f165d589eb138204a65b1d6c9964977828625dabd8c04500860f12b7cc76f2df214628e1c57b0aee12cc8e1534da69a17aabd7c4b70af55eb640487550576257abd5c80905721cb44af57a989e215eabd3c49f0af55e8e3b497a2af4b5e945b9510389ca21b220dc41b2236440a3aec2bd0eba0d6c19d48658a9a171c2bb46fba442267c48388650a92189441886fb0bd55e962288b2a917b087c45e8238a8fb1534a3e57a3819e0cf2a3ec5c728f95e8626a85b485e70ae417952a1a54217e2bcbc37708be1bcc40a97972f3151ce15e833c85e71d34a3942e385c60bcc39153e18d024f84718579f82de03240fc579d82da04ac0fb5479858251e2bcdc371083d5b4e40796d2af331bcc925579793121bf48a09196af2b06a475b53278d0e4c9aa35c76328d55e4e4588208ad4b193428496a52e815e4639f878aaeef1d5cbbb49838c4e260ab18c74d2c615a3eb4786c2af1f133c24e53278aaa4c9abc6c2b928e5082e4cc88308413082402a820aaf17509409c544d858a5132bc4c339054a4acabbbc73b2eed5e1e0b99786adcb1924b7240ab944e02aa9c5c2b908824e2c90c8416ad070b1c2279682af0f1f7426a947d2a6e16d24c1c45d06ee20242a38161127617ac37fc7030dfe451c4c1493b88ba0ddc0b0893aaf0b44f494057838e9a4a02bc0d17507d95dfe9349286ae0b1f7cb82577d88ca513a9d5c4630eaa0aec9d55465900a1a043a89464aef745044a3577988a6206abbbc6d70f155dd638b8308aee71cfc183577182e65d92bb7c17b0a1e17f2bb6c73f06111ace3a886b295ef189457b424f849e0eba9c5c44127154c561ba931528715dae3b28840aed31184b2e576782fa4ae2b6ac3832da95d8e0b99762aebb57dc38a973e9087210cb9f84250e2a5d72bb2c5092ec9212e39e884b10315d9632785f8aec7192c8945761874e1ecabafc21b2df55d762aa86490bf95d6e01e83b0aeb31934a8254838fb2520ababc4d50fba1d849655755a0363e840d48ea4aea710e4ba8c7a5108d093e1278249050144ee23d913aae9f033c19c574d8c56319a37cc8050df1478622791e0ae971d548d656a1a41e5a842fd479d82fa4d9a380c74d0e52492a37cc6f90f3a455c910899928d91be638086f8ae933af40d89038ae8f439c86e856d1e99581e0b89606acc31d74b30436585420d92ba2c17d26355d0e32696be90871f643248842ae83193489a573f8c9247dab9ec7db08fe4972b9dd0e91d7a070c7df56a18ab61574b508722ae7313bc25e573788fe195c87f537781ee04f49bb573589025cce32c9504ae635a3c965572f889e4abab96c15904355cae3af86bcae5313c425e57278e821aa2b92c03f007a1aa2b91c1ff03255c8623c922cae3f1b149a9571d8ece1204423571b81620672b8cc06500615c5e1118306ae2b05f416392b6ae271a3c11b57118f420e04238967b03063e4c0bf91b8ae1f05c4245570d82e24c6ab85c7190f655c2623d9216ae0f05ccb6e57058ec21af2b81d61b0f655c062a296ccadff14242fc544d84f25132b7ec7d5080a1ff2b7dc03b03294ade1bd92b6a6b71f349ad56f98d8a127c89854e3a9c63662b7bc2c72deb11d421a56f38fa21af2b78c4752cfd5bbe3d287fcaddb013402786c2add71c8418348cd919a2272b74c44d25e55b9e22492f2adcb1f64a3f56e382fa5aa26c8cd91040d538604380db29c14dde9bb811aadc303e408654a581f20514a5256dfa306081ab66c6812d995b7628486350bf15b6e016802f24f15a8616482c50061461e3dd872b2d42461ab6cc47b26c55b5e2aa87b2adab0e1401856d38ed214243915445a88a1dbab68c1f927320652b67c6ff22ad5b363e49156a633236c4a5831d0ee2097498c566d86fa59b2b65c75f0fae1afa49dc809126e24ec8ab92210e02107ab64c11707d95b1e0578198ad8b415474781c31f1559b615f966cad870b1413c822ead8300f401d8302ad7f1d9c23e90fead7b06c475256bb805a0622b5cc10903115ade23a917ead6b408c7f281b91ef540be15683649f633a240e18f829eff3e1c0e18e8a9d0b3a147bf81c3206d3aee08095ec9cc73aec7de81b11cc53aee0d681a91d753ace759902f1efa070c7414eb39d663ec40d88e60ad673b8c78781c31c814ba622392e8ad6306b4b57c1b11cbd5ab68478eab2bda06a47d456ab858e10d2b54c5f70bf21ec43908436ad4f15bc7a856a58f4617f2b51c7d30b5d5a86a228770ad3f21cc4a35601ac0210dab4ec74f0ee15a6e36c96998fa21afab42c19d01d64a3a957c46f255d527ea4f968509695a5e24a84b4ad2b0554a9c56938db24b44b48d5b90d4d5a3e02784d3006146861c091a1250a0a8c140568d8e2a17f2b40d17506760d0c1539680ad171da419d53638fbe) (ReplayFast.packedGroup 6 0x3292c5ac709103230bc69786610c0637046089567241d62ce0ea821ab163351c6c1839719c962be3848819315b1e843fd98150e321eb433385f5314330bcc508bfab1570a948e258a98d0a1a1cc15c07900ee1bc2349d8890d0a1a4c34386c5185a308c61487270e9651149778b2d0d0a308c384881f26a22cce2298b748d271a14c4487ef0d8a1ebc3458859305660f46178b3318462cb43da98a7093e1a4c49f898f223a23c45ba843b0755629e38c87ad0aea2fec33685f53143181c608582b985e30b4c4498a10d0a1fbc3d68729184660ac2ba8bfb314b18445f5582b8f6a1b1438d86850e121a1cc1558a38d0e30a2c15c49f09e61a4c378893f0556263cc158304b1431a1c342988909ee47a2c4fd4af241d625e3428687312e308ac4ccb57068e2cb2c49c619182162263d7989b313262246a29893165a08ccc4ec3af16e9626e3428c22b13330b434398978d8e30a2c4ac68f1845461e3639186b1131a14345988904b2624e97798878f42621c3fc5891ac1e1222c44c7af31120eb2c47c7a10f5a19c433b85aab1131e84c4487f8b11b1a1434582ef31170a9c12a588988a61e84c43c7fd0ce62162c42c7a10ff1620e1ba87bd057208cc9438f23073962063fd84f923d161fe6ce81af034a330468a952582025492c3ec7a10d0a1a1c15287fb09f21bc2c3dc76109aa5922c3cc0db23e3051410251a1a3e24682c3bc2cd030659eac3acf571e6e0c6472a587381de40ba91ec4f5247961c68078e0b05aa409ac37cb4b068e2c82c2ec0d301514df62a6937ca3e305c48f852858c7e58ec29281faa3e30064039928508e247c41518381025e59e421c82810e2e1c84c2e865509aa486ca18585db0ba18fc26a86750b59468623887e107023e4c0b89679234144aeb6a912aa8c31f3c4289460b0db1bb43778080ab4f1c1cad3586b8fb21554c31534d8a124d32c34d84f2f99619e36d96f2a34304bc32a84712cf60b2c16691a125265e82c32c5092445618e025804f0b6961862a793a6b0bf1f544be4a05940a28240405613810a584ab0fc5232c3d617632a81f6abb7013caed57878aaa5e1a43bc29910ed616e0a99546a32f265c88c899911d2266c46b92470e660ae41ba843d0f7a08cc9a8919705ba0e74c13839f0d32138c14d8992b0b3371c2e252678ea6499ac2bc4410572118cc2ac7550f195a0e23a9682b0a70fa40f083eca623117498858518a9e5f529a6c7650a611bee31285490df64d3420f89970dfa20c2c27c4e909ad61363e2862b1061612e3c88814ae07203c38c850f2e055c2e407970b0bf91be62a287c50df161263e18830b08f1e8c2f7883eb08b09ecb2452db8a8e4b6ac21c6870fba13543b097a10f661b0c09794251d3d4ea628580cb0a6124e633f872f127223c2902d205041d20ae4c8924726a11e36415878d0f224ea23c6d1ad0f1a20aac20c45f292551b622983aa933b1ca440a4907933a241c1bb87c728d9499e22d927704c2499c18e583fa89609fc15183aab07b0aac12a42cb870e0b2c21c583b9f7e06a475e5839896215ea981c81726061dc2bccc7c329115b5e3e29488ac970244018479b901e5b5a3cac79b0f2a118c48491648de71bccbcc964b102960de01e83aea56f05c495b50dba4325f127a4cf490ade436ac1aceb71f6a06a48194dab808a36aac19c54902c217aac18d21911e160be853868f20c90d96072832506c960b62318469171d60ae21d88f0b05311ac5cc4aedb0522bbc3128aecb05318a43158c4cb04f0b7c06e82dcb04b052c107920507f1467e8cf882eaf2f1104bcb582388c620ba3cbc82f105a1bf43cb49838f9a260a941d28320d9451e4028377228e465a1a4c3490ee560863a6882ea61f15142dc880906ee04643e6930eb03f4da491251358cb244d2c0ec1452b754b2e26892cab03719342fb58198f8e5e5a359c25d0d65605e8d991acb02b174c3fd58138e9a18ac3e28828b02313ac26b580f8fa61ff291bc73f246d5ae604f96b8b01b03bc1b7536ba6d64f5ac05c097031156c627b95b09fc33b740d48fe0b0131424be658078e7a214c40c58058f9e212489a58038cb244fac00c61f28e31f148ff538988fe561a2d9c0cf030a14cc26b44cb858a5b4a138c12f0fc219543b480cf08f644ec0fd80f10b6609dc138919d271251c42d7809d09961ec419f880107d546760ac84f5010116ce23d8655233a16ccb2b84cf05925b52bffc5c70a9a25fabfec54d0b9216babfdc2a104520c7c13f57f98f9e211a6d5c28b1b554ffe44d88cb27fd5fde04280b6afeb04dc09887d328495fce8588f370ada429abf8c44d2de95fbe075836eafdb098461456f5858e05c4b7a57eb82fa5b72b87d35d2e1e4ae2bf4c44925f95f9e2a7832ca8ef252ca3b53b3a3060452128c45125ea094499984b127655f9607b886ea88f0af41ad8451288d4ace06792b2afc713fc4af57e18e7a207a35fd1ab29461afabefcb2d04662dd2beec4532c055f6621f8b748837119420d48bd851622f2aadc0d92ab551f631d947ca64f203c99353358f764cd2359c7c30d655c4638d9710a6a31ccc9a8477b80921dea426c84d2fb10e9611383a4930b113c0be97bf1309500e1f99402a6cb050c9b242518e86114497a825106164ccc25880af2c3549c63999351046649c2bedc14510dd5f6640c86370e0e))) (q (ReplayFast.packedGroup 6 0x1ebc3fc86c51c62254c4a294e9165a60f49a8989ca9d30e843d7970ea4db1c6c3d7868b0d1210dc0c1817f148a2904018524580fa01fc2074d47b13230b261cc7092cb129c661c8d248d271a14344869314e213c425b4c399a321ab46964a718d261eb42bb84ef2bf11a4e5388693075252e2349c6850d26308a55ac4e309ca368a349d7d907422ac4c5c86870d262aa43568c2895631a1c34594a68d2753a434988570d261eb43f985792ef6013c619989f154230e455a4aa99b421a3c69f469394e21a4c38494e90e221e2cc4680f3055a1e8492286852516056c6a38aa894e31a4c3d08ab10fee2ac4bec87ad0f5e1a142bc8a7107622fec9368c2330fa34f466c839b16e961f63478d410ada3332538d4e90f1229c2bf6cc9b193e15b46444a718e1253a434586850552095438d830901da2ac4a5c840d007a1eb42bc8a7129d2214cc528c2e94e329c429a8080956313d40ad97d929d21a4c1d087110e121a1c34586890fe61e2c40d82ad01e60a0cac1957f00c600c4aed8ab11ac21ab46d957d98d2637143f986931b72369c3d698bd19c15dee42994e8abd31e8484454e98d161a14a7482a904aa4bbca5c838d0d26583c6d38ce11b8a21643f9865d1b7213840a4856d2bd20452b07d897185953a6a74960f185a1a4c3f998971b4e36e42b48bfaaef30ab4b4354cfa99e3322b07c7ad0fe615d26a3cdc51b521a3c6a355bf8f9234b2a74c6930d0a37146d498951a8d53760bf8183237153466e08b56a4db36346c3856d19a91a4e349987ca2e762d46b65115a9ca342282ec71b0f5e62a26e0d7ed17491a4e29b869318352ebe34286871b811a4e349868707421a2c15882830e221c6c3428baf0676370627b94e8975f1a4c38d87110d0e0e8434582b1050661f43c3833d01ce2ccc3f887f51b7634bc33185291b812d660a995832bd92cce0ec91548f332f2422d8ba48d271a4c3fa86ed8f5a15da349c6890d0a56fc3f887f50d0e0e8434582b105063584376869329a22d62376c7f50fe21a2434295bf074253445d746938d0e5fb229fc8d905bd0e861d086930f421c443848853148a290429f878b29ba1fe229fc3a125de2cb45208a450d0a1a2c349885320ba0954376853f0f32417c07698b68f331a4c1d088530a7e1bb48b992ef165a28fc5218a41148a1a14611868b20ba09541da87a10ff61e64936815524862dd4c36823301a634f469b8d1717d6128cc6591148f331a4c38483a110a61e8436292ef165a1a14611881b0f5e0fac3cc8459315611bc5e48b3324d74d448e5d77b289d14fe34986ed0d8a1a1461183a125de2cb43998a41148a214c384881b08761e849358b750a7e61b482f91caaa431a14345988aa4db0e84935c7092ef114fe1a2836306be2cb45ab823326a20adc93543a1aa420e845208a450d261024c368c2f0a7e62fa1d0cc2f24da54841d0868518462cb4b0794b9315d583e2029520a4db1c4438c87af0e122914520960f2a4210145e48a452a420e84349871b0e1252e4bec8d8f24da34540c798dea4db0e845e497d91b1e5484a5c8a450d261c6c384926d1a5a0644c6fc307267b1e24c6f526d8742338407c815f1b1e5484a5c8a41148a0b441da814531ca2b8c9368cff31ae544c08d98e10c2222646518a27267949b65208a450e321c6c3458689025200c4057926cb1cb06940d08d9d079e33fac71cc2f2fb22f22c70c0eb05ea063c22b9367205d5346a688ce4b1bf1c2403194dcb1bb323c68d82d51a2d5c66345868900da5c62c6dc25507520c22c6cc2a50501635e3d6871b0f5e1c243458689060e02bc0c79386aa4330bc520952117d6627cc6ac6091821634e5ba8a410e221c643d787092fb2110c5e4960f165963460758194b19f01dc03d821ab19b05643fd58cb852a0a6469a4d799a7635e41cb8cd6a397472c62547838f421ff43c187fab1931ebc1d658c78af6177a1d0c7a10d8a0e8434987f910ae306c61787a10d8a0e84c62c7fd09ea1eb48b9857b1871630e34386890b3a135ac60c7af274a62341d658b99a661a3c6ab4c398c1a183c61c589bac1a10e21d0d89b0d8a1c24349871131721e2c617871b2a4610143f98b75074223c488e843b060a2cb21d0c693148a2904c5d840516ea548c1f983a1165a312429a905e8743263c4748991248e1ed439787ad088608cc6a08699074262f62b698bcb17f627c62158bb8d0a1a24a6458b9948a2904349878929b962a6b068436a9bb52ec079905e98971e843d786870d160fac4b487988f93537468b46b18f921ac2621cc430c06312a621cc790c1e310ac4fc68b0d12627ac47c0df304961fe38488188d271a4c2028c2d312e291452098b90d261eb4c5d92ef185e101c20498a90fe21fccc5f897f15c661fcc608c4920bd61fe3d087ad311e16c4696896730fd630627398a6b17f625c6dc8687317e36c489298a6b17f30142c2858119fe36fc4b395470ce2190c6ce8d151a5a069457158bd8aea2feac5dcb752972625c3428c23165a08cc6a287f11a8d62e63498c2d0d0a62a442c92ef080a548c3f88c23312e2cb4c57d8af16e962d6668856d1acd62ce3848191103d62be1198d44b1531a4c616989730fa3712c44c233165961f6342868709ee4aea349c7a10f5e6224a5998a90d261fecc3e83e907da62bcc5998b5183562de6a38d7305aa) (q (ReplayFast.packedGroup 6 0x226401a87a10f5e1e9c3438cf507e204f407b9515023e15fca7c8d67051a56446d295f92bea01e406980e7252e21a465c8da1062e13049c955f5833e14a4afa8cb90352348aafcc13d01ee047c2bf87a10f5e1e9c343807d02b64a5c6d193eb1b4157d6337821aab2315fc34386890b0616246d198111b4153e60cf87110e321ebc38482ad29e632e402480e527020ca40689553002a34340d081b91a4636940ab821b0c826242a79c19f0352070c6918da502ae03bc10d86711b514dfe15686870d160a0c9bf91c507a60c941da8d9719ea32e40e09514a9df01141488868a9d301140218d5707a633d2a5ec7f11b5152ce5d78da6a90307540e98d97190232e2a36c1590ff94e1e00580a6a1e3011469e94f3043e43c28d4c0bd27fe220a826c3f30d0a1a1cc6091a9077633d482684d9236a369c952c78723d1463606b80db1972326c0f58329011e034c068504da09a348c1f998c123520edc6cb8cd91a7a0e5c3d783af028e53bc1478045166a0ca465c80d723191e16342868709b246d43c28da6a36b136455a84df31863682826c3f3318246a466c8d3d072e051c147904d01ea57428d4ccd9028e0a3c69e821f072e098c46388f507f141361da83bb076e33d46cb815103aa04c26bcc1911b0d35de6bb83bb2b2135de1dd88f5112e231c68e800f023606b40d48d539b4a14a465c4785855e1e143784d37a52e368268ec28f0776098a641c16f23713206343868b061e0c6c1438d56955f30241198b2093c3052c415c0df2c4e0d3a3a5c0d701be32d2349ca2526a226fa1d0c82b0342068c65540c98192116455783a116ae1a4c4f0871b0f5e2904571845d31362f22349c7110e36320a1d0caaf0e96032422c83a10e221c6c5ab8c810d26320e024804d06853206388871b0d0e454c9d2833a8d2732043a58d5313c203241d0871b0d0a1c24343868b1a6e0edc3498d391a9e4134a7446938e962dd468e8bc9155e032422c8b5719021a4c1d087110e36115c641833b29f2530ca4093b699073204617868518461cbc3a58c8316e934de6408c2f0d0a308c397874b1aa62dd41d08d1d17922abc064845916ae1a4c6bb84571a6e320e1a2835b185a57d48da8c829a6f1c4438d86850d0e1a2c344833b050653e403f8d7f096e52f268ec0c908b21c6c3d791a8955f278406484590e361ebc22d846715c62f245228a41155d1d2e4f080c908b21a4c38d87af306e1d2c22d846715c62f245228aafa9ba10e23a5cb571902032422c83a10e221c6c3438d1d22a60cec1a1952106b60d5c1ac8049155e1d2c3f788592966482cc538c2e9a3b1a4c3d783ae99031a4c3d087af0d0a1a2c9778d1d19021fe4c1e83ae9a3b347469b844f179134de06484590e361ebc2188bc89a3b320406489e108b64bbc22c86930e221c6c3d7868516ae214cb40946c990332044f0c3a1174903261d08ba5019257e44f08d1d0d0a308c617872f068a10ec47889911296320c3c48c2c99071a1c61498971905347655787a10d261e1c3fc4aaf8d261e84342868731021fe24a2c6870d160a841414939928a34723a5c693310d0326064874b13c211245ba40c98f5e1a4c3a589392ef603245ba4939b06e277a064c69307421ebc06483ae905733ac0da8cae81931c6c38892890f5a1ebc343868b0d12454c19e833b090e03240f581e5270d1d2eafc8c2f0e9624e4b07474b93c210ec342874b089a20aa49cd77b155e35e4bec838d10ae1dac3d086930ffa1ee440183730e361c4494489e1087624e43d786850d0e1a2c6148c23147e290c5208bc90d961b2439788f1089a58344c8898f04b253a4b3c924711d24c7469b8d350d320e7c1fb8567254a2fec06980df0bb2086c68b57d98d2662126bcc74b13c21134362843b0d0a20ae6118b2d105623c2557c4110e970e3438d87112ef64a24afc89e10d260e8422b874b14822abcc6b94c31af253e424381eb06792abe388871b0d0e2aba3a5d5f90e961a4c3d086c5185e631460d4aafa2a62aba3a5c74b29031b1434987a1312e1fe442b8c2c8e9757e44f0843b0d0a1a1cbec8857185e30a46118c2d0e5e23c43a59480afb357e434998acaef724e45ab55f993c2114c640c68718521f2c5ba870910321a2c977868504b21eb433e837318462cb4a7487bd10a6320461698971a8a4d443f789471a8215dc439856317f553e6343868b24db0a9414149e1b146278493654e996ea6224611526d8d261ebc1d6926ca9a3370405b526d96ea1a4c1d0868724da353c8a98cd2a98b0214a37526d8d2635dc1dd8cf3071a1a4c6bb87a10d0a1a2ca7c94d304ae363c03f86ad1b12630c3fe4e31aa5637066c58d4b916208124f0c6930d0a352c6e0905b19a627826e0cd4b1aa64bbc5208b75165a10f482e8bc89aa7634c6174d4b8d266322641c74b0ee1254e6778cff0d5a33da4a2d4c51a3124e61d086870d160c3c1438939090a53446a9493987420c3c38d87af128a24e421b988d0d0e1a2c143868518463704699844925725f7a4a2c6870d160e841878287148a29046e094dd0916354a49cc30f07421a1ca68868707421a2c18782871aa6122c936842508761ebc4a2970f0d0e30a43a983a10d0a308c187868b050e354c2458d4b19061eb45968d47056e214c6178939274e304427f8bea928b1a1c614868518461a2c18786930f42) (ReplayFast.packedGroup 6 0x61cc0679224879f0d445138d0d0f0a326c4a18d67055a40bc69181570e360e3446e840f00aa052409e94ff1b4633d4168867507a60f3cc3996572449250e06e8b5929fd23768178d23071a52e469e86c511ba03c40ab8d0d0f0a326c8c68351111a289c01a82ad081e250c06a8cb9009247dc977933d06da0c94a8892250cea4e3c6d151f782ae5de41b287892a224a2c33a922492870a5ca7f82d104665de43b5894291bb40bc69180f11a1a1e1464d8351144e0164a7f82d116b2359c15688dca05f34343c28c9b06a2289ca8082d116b2359c6bcc2ad01e623761b787891b511e1668680f9231a0d444468d791a460514086838d297234f43c2902f05260a5ca598d668f0b01643c287f51b4e46d426f8cf511ba368444e88850a4a555c65c478581da00ec6d18ab50f0a13746d381531b420ac48b3518d808a53a45588d569af346346b391f71af203e41a8888d021a0e341cd94b91a7947de0ab80ed00760d448ad8149027a368c67a84f522da490c6ab82a91a7a06446c382d32a15463601d80f906a22234156918d021a052409e8da319ea13d4921518d8d161a149c18d3d073635e2817cd0d01f20d444468d23028a04341c694b91a7a0e6c6c3902f1ace0ab45d789490f1257a4c3f98e0a05f348c0a28d0d006a037c4368883205e32e4b1683170632355c6cb83cd156140be01a8d23028a037c43688b51a1a14a46d281a7040e198c6d18d378fe636a25acc6850d160b4416a93a11a7913261cd810c898301241568351144e1a14345803d297209549c1838d05a2326c9e694ff027a3434a928cf486a31c4438d889906a22ac415183d3079a4dfc1da91c519ea365ca8a8b59067d0d46260830f1aae0d4467a813d2bf200d4022889911ba21a40698709099234dc64d80dd01b603546b38d2319720ab40ab987300920db497780810f12018a264c91b09ea13a427b8da31b42369c2c286ad099113066ab835119ea04f4afc8035008a226446e886901a6130464d889906a2237467a8d571192246c69b84f509d213dc6d18da11b4e1614a0986ad0022131a69bc03b1aae0d4467a813d2bf200d4022889911ba21a407b87a10f5a1ebc3d386871a6e368ca6b92971b424facaa283bf1b2e53e46b380df01b2348c65c8049011e062ca7b4d379aae0d4467a813d2bf200d4022889911ba21a43d6815b1a6e15fcac88da50cce631a69bc15b01ee04f44b8811f033e0efc6cb94f91ace037caf18d2291bb33d4343868909b21e143fa8da709be368426b85210a4a15fc6d28cb9038625c23c2c4d90f421ebc3d3868711ba368a260cd5706a233d409e95f9008a00d43d087af0f4e1a1c3c284c100fa056c0ab8da31a46036c43488dd89ba535c69b47859102034c07380f11972348c0d497f689830d4467a813d01ee13046b3878519722264817811d2b222372817c19f2bea36940d68d230436320633c8da88f0b037444097f7038657d46d244c186a233d444084c119720354a7997f689830d4467a80f7027a130444c8c811b2e53e43c2811d03e256446d24c819aae0d4467a8899077e54545acc1c511bb14a46d24785855a0ca420793810906554cb354351898222040a98c811b2e1e141a88d6711ba2d6464d902f197207ac19480d1004a04c25acc8811902365c3c283511ace2d6403988dd055a054c260804b1aae23243d786850d164e0c69e9161043e0a2c4a4826530da369c35684e91b4140be4408c811b2e1e141a88d6716b213640a984c11aae011401a80d52fee067c09b85cf1b460524b134b5991ba0ab40a9804b16b202040cf81d503d600ec6918cb919364634bfb48dd81ca03ac65c93b119350d46388871b068a40bc19e80c70982054c6408d970e361c441a2902f067a07ac09b94811aae0a343c2804511ba00d48fb8d23028a0d4443451f782a613046408d970e361c441a2902f067a07ac09b87a123ed52063d080d301be348c8fbc5290a4a086c33a8558a05f32046cb902f01a6037406f80d91936348c65c808f03aa03421a8c34502a6012c342868709b246d46d382b125761fc4040876b007a00ecc5b8350a05f355c6408d9702a6130401a8711297a369c8da94ef028a05246918da303aa1fcc09b848b0b3647da3c2cc811b2e054c2608d57061e1e146b38317197207ac098802501ce03423c2c30f1902365c2608881205e1e1441d8da88f0b0ab46ab80350f421c4441f91fb0fe21e143f9836d1b4e368c069814929dd40be187848b033e52040f581e11a4632e4686918d272932060a984c11aae1164b07830f19020c5465c8d6701ca5f6406482ad061e1164817840f25d260b2becc2ad148e0db2b07cda91aae583c6b3828d02a6011401a87f11b4e46d4bec886901a6037c06c8d23197219e4befc1d304355f660a4977b8fe6368ab07c4591aae011401a87a10e221c6c156960f0192210442387f10f0a369c3f98291109e368c0a4886901a60db42948342ac1f583c6d45627abf221a2b07c2ad08b2054c2608d57008a232401a86870fe21e146d3840f0fe60a446d1814910d2034c3c4977906da583c9748da10d5a09a422f8bc2ac1f1c6c27495832cae04c2260cd5711920ed426083cf297a369c148960f04c6087ca918d3cac1f365c6d4830f06360c5465c8d67055a03943c4836cabf30a44a5e8da689830ed46ab80451192))))) (q (q (q (ReplayFast.packedGroup 6 0x3d4086950f073635344a48d4e82c7001424786870d5a55545e1891b02c634ec231845f167d058e00280390d0a1a1c10f868f10ba058c63d4bd58f5e1e843d6970b0e960c1c02880d3000a00e438d86850d0e35746a18d1319fa36bc6df821f1b2e123c34786ad2aaa2c2463d891b03d6217421c816317a9336627b8cd89b2f067c0d280d10652366a684c08f009200ec68491b89acb572408e4d098f5a1ebc08b810a8e97037c6cb874b1a1235940d6918c9acb3424024803b011e46e407a8d65231b14a46b74d658cc20824458889729b615fc2c483511ad534266688cf1175e14a46848d6f034e35948c691b5a78622344598208a31b33442b780049acb14a43308d6e9a6b0a2414d829d052e34d46b250f1998214a46df505b81be083a826c0f9034654ba817c1a92b1936a626f92069b4f0454446958e9ae31a143458d712706498269ac71b0d0a1c243458d3531b652e24a1d12d2a29039607289429b4b36e414b8d409af735ec55894d89b431a143438da09b470ac49054da18f061bc262ac7110e361a1c34582a305020a0c8b683cd01e64b4a627c7a10d0a1a1c6298c51189e1b1c3fb885718a9365e06f80db192936462c28aaa9b0f0c3c05e4d7b808e01146ac4d7783463644b164d678fde15da6abc7a10ff913266908d17060e346410f80f5011e038466487ad0f5e33ac08583bf031e502c68f888b0991354e3d687af03a607340854d4b88be032269ec13d276934de10d8c8382da320a002d8bb0009348e0ac80f1033e578a686c13d2fc933de2f18589275d33d610d81590aed3366342868725492ac61e98ab099731dac3784c9b8e5e1ed48e84c81a96a32042c0858319ed32066d6858919f531260a895a4975f012c080832496b3568458ad3b9014d2c4e44b97929603182457749bb8c0a18445804005800a33624dcc7a10f5a26de025804f0b61242e15287f891bb0124991487d912e352a3c2c78928010d96330813f040d0d463438689309d0c9634586890076592a183c2a1064a4712002c0051a1a03e41a88d7b06ca0e3418381472ba10d960028d0d01f20d446bd814706ca043444988fd060e0d443c28d7a86cb001468683511af60c1c0a380350f421eb43d787a70d0a1a2c1cb83931a7a361c01e98c129a6416c12c918905f6359c6d382d11aae326c06e804529fe21e443693f3236a36842929290800b0d446bd80051a460d941c9818d1b0d0d961a887ad0f5e1a2c34483651936237469e83af10fa361ca8d82d9137626dca57857b162a2c4c3028b1091bb0014691836506a21c6c34287090d16630446e8259031a0c2246ec3510f5e0eb443ec00516b10d96002818b1a4500161a88d7b028e001406f80db01ae359c64d8cb9318200ec0c780490a5254946698da519ea56440d693b4800b0d446bd8307028e1a143458baf040a0d946cb8005071a0e5c1c98d3d1b0e00f412b905b04b2462417d807705a2355c64d887d014e020c04291b919720404aa98cf5061e35da43ec87910fa238c64043078d0a1a1c144829d0532369c6b3878709ee1bc2002c3511af6051c5d7820506ca365c0cf820f006a1a1c34588dd10f2242c46f80051a7a0c1c4b48d57209a0c3cb1b8cb9036206a46d28cf52ace14846d18da109ba36a46d58789088b0b441b3430786a21ebc1d78d3d1af6051c3d68d67060e26e464d818f0af6361c16984450c1a2c4a4dcc03505aa029c9e689b900164f3c43443078e361c24183818f060900161a886850d1663046b3800504b246241688c491aae0d3c1878317258232e2002c351318235ec0a380350f5e1a1434583ad1a6e0fe4a0d88fb000a002407b9207031e33d48da8c9b1b4e029c168983c9a6f109401e87110e361a1c1da91531aae0eec67a804b2a4a0cf424148dd86a223746bd4baf86a235ec45a88b711c20f3c69e8c81071a2eba640c3511af663046b38299028e00d4342868b29a609648c48da705a2355c9f9834f1b420c5c2928cb8975f0d446bd83cf1a7a63046b38299116a237647c8785828e0ffa1e7c8b511f2051c14a95d286cb06cc0d78d5286a336a41b28d67079e348c06f8145231a00d43f88da705360d4467a91b5240e24bc3f98da30ad619942e2435186a222349eb856b2ef513061838456879f0d946b383cf06a2289c38c87ad0e1206340c58d87193615ec40f82d701ba029c0428cb90a5217d46408c3286cb0f3c1a8888d0d0a1a2c1b28c9b007602449c1818f1a7a361c1cd818b1a46051408680f501ee46e40258cf486cb0d445138d3706ca32e40428785014d0d9669b88dd175e369c1e78351111a012426080971a7a0a5c8178d23028a4f3408682d101ea03dc8dc8cf500de497c0ef91b502620d9418783b521e2355a817cbaf0f42055c0e692250cea35e633c87f69a6f23741e78351111a1e843d6805501b603540868d23197203d407b8157039a14a467a9225026619d429285aa91bb0f3c1c694b91a7a0e6c6c388dd01b62d660c68d2291bb0d445138785014e002469b88dc92870ca4aa948dd871a52e469e8baf1b4e0a5c8c68da3156a05242b5886e8f0b0b446bc43cf86a2289c68687851936250c6b388dd175e0f3c6d348dda05e348c1a88a271a1a1e1464d89431ace055c07c888d0e221c64086811300aa052409e856129fe368c67a956505a213d433a98c30a62) (ReplayFast.packedGroup 6 0x4c002849f0f5a0d442228415064a33aa222c0050d0e349c65e8d6d0cde33641838c812722145c61d44158cba037406a801300aa016400286850d0e10546578d1b1a4a3364183848f0b0a29c42638c3b18e6246425289290b7d1056002849f0f5a0c963378c810aea058e28b85691861022e0458c9d02c60c9432e8013191e105433b8ca4882b001424f8ca119161e843d686870d12327c2d7858309da328cbf68579189d0c96009866f191d058e0458c9d02c653340fbd4d706a1058e0b1808b193a322c06987a10f5a0d442d781f7190e036464a8ca504d31e24aa541f7809e004c647868b0d1207646a980cb019e32640188071238a324ca8883bf13c9058e0458c9d06a21eb4002849f011632740b18ca1299a15e4bf68c89191615fc07b8013191e015438493d71116225c08e81f7191a063440f8203a24630ca0fbc1b50a5e321a0b1c08b193a322c0098c8f00b2034c3d087ad0c2e058cb9685ae82c7322407b8005093e1e843d787a70d0e4a5c27597ed193e02362c185c08117322c00287a10f5a12fc2478c8901ee023430b85890b6a058c0fb808b0406321c0e1808e84071624002848f0026323c02a805901a6526c04784c3038a248464c88a10666047c64983bb22aa325a045c589000a123c0458c8c83ef1624002848f03ed058e2c48c8901ee0014247816303ef067c04741638cba185c6448013191e001424f87a10e221c643d681630cee20fc2fa857b019215bc57641638b120014247805500b2127cbf68c9f0b7e573c494408d994202342948c86811b32846448005091e322c0098c8f00b2034c24f87ad01b232543378cd9194602342bd81630d1e3244a90988d25de086c61981730335058e002856f0952245c44a93d6811b33643d0815728d9022e0dc808e8027016406d80d70e96022c6438cd9060e328c6498525193a1ab40098c8b000a149464e848f0a52322465081ad0b12572c4b8401381b6022c3a58cd91946035c64383071926149464e86ad011a0124a928012811b00143428687007a2a943478c908027036c0458c8d0e96035c6438307192633646518525193a1ab402480d3000a1e84388871b0f5e1a143439723311a32443478013154a11148dc8c99087206945e18b0903da04a44238d4b1769004e04580db0e96035c64383071926324410f800519b2328c64480f90a4a327424780510072020c00989212aa9022e00280d70116023465d848f0e963364660868b0d0a4e0c658868f0076016406987110e3214c40b1804b03ee13d4ab281550ac2020425482a1122232cc48c955483ef00ec045868b0e961a149c180d7196202340b18cbb000a3364660868f00b2127c3d687af197a07dc6598ab1196e500c65441f7800a123c34781f72aa9058e06b8cbb000a1d2c66c8cc10d1e07fc3d087ad0d0a1a1c3458cab02c601ac27a8533197a16c42c28c7318d61ab41018cb315f225a464181f282c7035c6558005091e1d2c66c8cc10d1e01640b18cbd0b0a130c0fbc91b122612a42b68ca882c7035c65580050d1e1d2c02b80d30d0a1a1c0918cb32aaa1ab448f8aa7119e48ec9dd8cb6824701344a2923b1895023e02a80591ac90236002874b19b2035c0458cc10d161a149c18cb10d1e034c1a884e90a4232fc0278005093e1eb43429123011a2ebcc618cad197a15d42f1856918b5023665f803b03fe1e843d68685195616bc0d6923b189632dc4a28cb307762b140fa816d0649022e29287090e96022c0c7881f000a127c02487ad0af61c6429485f5175e00ec04791b901ea0c1c66c868b0d0a4e0c06b80550f421a1c2da808d0246331c66f8ccd199e336c34786ad0b1231ca091c05500b20014342856f021e222c4488919122a048c62d8c630c1212aa091c005093e2aa4aaa98b8811b33fc6a290f119c2363c6d881ad0b120e6c9da408b9a12012401d808f237203d43a5830719b21a2c342938300a2015402c805701a6001401c87a10e2219f4294852517aa048c6d88cff1abe34546a28c85091e11140d3821f19c2211c6ce80c9104a209c6e2878902c6043444588911232228c42d88c30986023404591592a66161c312895f0d2205a420a88b882c733843458685270635141cd94c31292363a091c68b0e961a149c18cd9011e012401d91b901ea3424294852517aa034c0b181a70245058e18380050f421c4438d87af0d0e341c6828ce91a1e555410f84450d5a247c42384391a162f0c46780c908c6504a091c68b0e961a149c18cd9011e012401d91b901ea3424294852517aa1ebc3d087ad2e160c1c02b80d3000a127c388871b0d0e07dc22288470872058c06480d1061e048cc5c868f1552555469d86ad123e2f0c467845f04d1048e2928529009200ec04791b90f421eb43428aff0c4a2be42d58123247a0d5c9cc444583d60ca406841f7800a1a143438ced12a61a3c2f18c7a82c7033c345874b0d0a4e0c66c808f009200ec8dc80f51a1214a42928bd50f5e1e843d6970b060e07fc02a87110e36211c0fb8439019204a40b18cdb1ab234fc6d98789088a230c448810d2a1e0e6c6be89491b11111600284452c81058e024803b011e46e407a874b060e1a2c342938300a2015402c8005093e123c0b18ccf317235843c4885d11162464261858118ea19cc6ad485d860e1a2c34293831a66012401d808f2372)) (q (ReplayFast.packedGroup 6 0x29543128a4f3012033c26b93ef04fa1b14b2b833924ca0ad415e82c7068a276c4e189f50f974d4421e977e8f9313b4040856d08f6185c3e493ef04fa1b5cb2b80cf10491d2e2b684ed01021f2c3a5482586720af41b747cb8c2e58143e4c01b30d21c34b92474b8ada11ec27680810036185cb5f874b09ae1f243e58769019e58d419f8345104a187c3128a8515122a3429b8751230e2a3a412c60514e51f2e30b84ed010215b43a5801b09ae60223e4c01b09ae185c302980915291d2e23d93ef04fa033c348d65706720af43c3836e8adb13b4040856d134119f642a88188af31f841bc879a8adb13b4040856d0e96142431987c90ada13b404086910cfa15e23e4c4ed0102185cb5f8a5b0c561f24525467d8c561d2cbf589f708ca1f2c4e2861114fe5f3c53c84a50cfa27748e591128f974bbc3088a7e8f9315b428484ed010218cc3a5c74b0af11a462b684ed0102185cb5f85090d22488c53746918ada13b404086910e9718ac311912314ed1a4630b96bf09da02042b68509228a29bc315863314b919f6229867c8b5f11542d7467d86f25d6a2d7c2bd0e8a540a2bcc6172d7e29022b6c4ed0102185cb5f8a15148218a44d044ed8c2e5afc0258049009e13b40c285090ada2a5c23d89b30c4e1874541963b154515b602680490e421c541a144ed809e0134024804b0c2e1da40c285092c6a0d0c23d84ed0ada26ac30d963b135d15b630b804f009618a4311963b150d13b6276862b0c5229d2276c9a50c4a26aa264c4e72f7511160208e6d0a4a3f5a20ac17f071259e21d0c1bb2a550c965ab826788ca2d020fbc1a1027e537a0b1c7db2455048e3e593e08117004c002849f0f5a1ebc342868b0116048c675818b0322331c2bd810b19e615bc1348cab01b2058c6788cff270633b48ae868f29f5058e09180d919b233c2091c08b0026015402c8005093e1eb4091818b031e33242bd80f70ade043c445891902c6346c06c8caf0a4a14a469295891a55058e0098d1f1992022c002849f0f5e1a1434593831a2e0ec4192412382c6022c0098005093e1eb43d786850d16042c13481f7195e340c06c83a11a3613d49c18cd92b7e034c045803b0246004c6648005093e1eb4342857b0ade29aca89923b127107de0b1808b0f5a1c642fd8005093e15ecc5986751865058e3d7808b02c6099c20a844503221eb4345868527064574002849f0af233640fb8db919ba35046c6868f073653520fbc68b01161a149c187ad000a127c2bc94d706a233640fb8ccd29ce33842b495e483ef001424f86850ada07dc6d88d891a7e2aa4a7d41f781ee07da222c01300aa00146938cc91a0615b407b83a1021e222ca6b8351112e551469244158d161a149c187ad000a127c2bc80130f5e062c0c78d271992345c68f83b10ada0c961cd8b8119b256fa133c68b01161a149c1803b0026015402b80d30f5a1ebc02482690216062c64192c1065213220b1c01302c6346c6938cc901b203dc65785251a4a07de2c2826682c7022c38c87ad0f5e062cc5985fb021609a40b18325197a16140fb43258afe03646b683510b0a35aa0b1c059064a07dc06c94d702c507de0fb8cba864b1eb402c87a1097e16c40b180d9195203dc1338cbc84d300ec345868911b9099e02c80050ada17020b1c7ad000a127c2bc8d6d19a245cc07b925718ae180c626408b800a127c3d6808b01ba09a4a6b835104ce35ac6788d6d0b0a15d40b1800484cf09a4a6b8351064a022c06a801301a6001424f86850d0e336420a8267076a25142768ceb195e349c6968d1914e234941df85851a4231cc19487c92aa662340c94267882a09a4192808b01aa004c069800504ce0c1c6578cab197a45540cf8ca90ada544a133c41519b209a4a6b8351064a004c02a805900ae034c002844509da349c68c8a711a4a123c2c284c72b9a247c007826689db33649459155055a1e84388871b0f125de41b692ef29fa5c7442c4445882a336413494d706a20c9404580d50026034c3d087af0d0e33ac6558953166645541f881db19022ec220accd91aae09a600282690116037406a8cb50a4a35ac678841502b213d419287a10f5a14a42da8d6f0bbe16242b085172a9109a604580d501a60c9420a82690a4a336466084f5009e0d44a668cbf195611146258cb7128a32cc1dd84ed0afe056402a821b033e34dc9de8cac89db0014342803d09da27aa222c57f02b2015406980050e221a14156923b043600f46549123033e32c49da868f071a2a64545840f0c365cdc064426982b200142d782690436067c2228945060e0ed46558ca90ade544a222c15904360ab466c84f50d221e242228cc119761ab465945af99b213d42d7867d04d333643d082690ff116be00286850d0e0c1c0918cc1007a16ba33ec15904360ab427a86910f1219f2348c7110e321c6c1b694fd2f9919f62228cc28b5f2a94276c68f196111160ac821b055a1c2402495112476103c61c8062882b022c06e80d5002632bc68d85290a4a004c66c830714e234b4692804919d613d40698005093e1e843d686850d0e34ac2da858918e629f43e4923b31810c9604580dd01aa004c0028687064a105433a83510cce33ac6578d1b1a4a34ac66c83070b12145c5388c3a882b1e843d686750cce578465743258f421eb4192863b0b5d0c9604580dd01aa) (q (ReplayFast.packedGroup 6 0x5c5184571a26600ee169803b148114563e791dc88ff116cb2e403b857600ec4e24369835e07047bd42bb8f9e01be428922a807700ec4eb4063810a494a00ac015147100ee00a8a39120227f4169803b13662904038801b003209fc2f38803007e1a8c00a884f0f9e018c844873f0d8a289451589bf0d2619fc1198753056e27d2036d44f0466450447f403b802a01bc0368515109e5cf4031897b0e7e115c4a8821b24fd005615d8015003601b403897e110361d141b489cd137e28c41a382bb002a00ec01e844ba12e387c16c90648577212428a401588a6005200bc01b139a26fc1a3801680e744d424140178036273451589f113ca0aec9334015889e14543e788490e96005423f89c6802b1d2c28a87cf1092112c405806f00da005c00a807304361e1c343875f24522064b7d870d0312611cafb857107a2177c3fd47878f0e14543e7884908965f3c037807100e615c4bae884b0bbe4aa23c3c06f00da112c10d8017002a1e1a4e3c8410e0e2062413c7bd26711d2e28a87cf10925f3c00d807100e642243a58483148e57f23a5c5150e632124c01451585a62902225c8552c120b4c00d89f713aa2acc3a7874b14b61cc44a8844b10aa01b401d803f00e2206494e87450876271c1b482b7068e38546b48515104e5f4c4ef49f790aa1f3c915496587a21ecc1d1919488970b4c52d84a514dd0b4e4d9844b05a625944e2c06d00e615024b2d7cf144a28c400d806d00e20db4037803f00e6254442a8a0513fa1294853834713ee26fa29fc8552539112e4e28a39089610ecbf0444b90a628344d9875512ca275cbf0844b13e25e3429f4965af9e2894506803d046641bc4b2844f13e1259639e89b3141a0adc3aa8463289e292c48287c311b625945154a4b86ea4eaa50ec6651e61285622797e0941b28344e297e1147128364e28a3908aa26fa4fcc3971e6d27de22a96c093b710fc38249c5938a27f2382c46313b514fe93289e48a23144428b853f0e0927d62218735128e253c4b088d90a2a0b7a4f6c609142927ae3ab986693b70aecc2a478d88821e324e1c463268d26ce00d89cc93570dcc4a948dda282442431184650f2d1a463e389c28b5f465c90944ed9336252cbda401b80360b4e4f58690803716bc27692650d22006c4df89e513da0b4c51c89b30f8e5e5a169c9bf0d2201b401d803f00e25f3c51288dd13fa26ac25282d905a638dc70a885306dd2376276926513ca23744f883770036117c34889ed137e5e3437c874d141a276c90d8a3093db1eec3db8a252f9e28e24edc01b0ea21d3427697d715591dc63a6877089db1a444eb89db09da2894be789eb947218444fe44ed937e08cc2768a3913571a44036803d007e01cc4fe84a520e62154429854089db26fc119868d0cfe1a4400d806f00da01c4039844311e226444c78989248e23a4884869322261b144f589e509da4fbc4d549eb8f7e20143e3837310e6159c1cf49db93b627f24eec99112961dca4edc9c50b5e28e24e2c6110d21270e15c9146936744cc4f849b180863432348c06f00da01c4039869112a22812348c691143a15c450a860113f926be3a68729291126b63e391469357484c51549a5858e4d9c1c091eb04fa1f7cb2b898c934352dc88949538cfe48fa45dc54911764c2200dc01b14821f3cb9a89a1033e01bc036803b002e005401f8953134a197451c821b032a06742bd844f0a9e06224a9c953134b254450e4969b0a206224a9c65d007e067c037806d0076005c00a821b032a254c52b818892a700ec32e806f00da067c10d819502fa180c50a4945837a06d47c449399d1a06e472c491f88ae067248bc7b10af51e1e0c496fa8c7b1e8c2bd4571807e295a2afcfe71d0e3e0200dca410d22006c2af87cf0c9a4cdc4f8455f922e1d9c00d85712e861934a30841100de01cc2af806f002e04c4427806d2a9620922b8c41100de245c3b3801b28c201cc4ba973f0abf177c3c3401b922e01bc0368017002a247c433818900361974baf401b923e219c4ba891700361edc50e863d134228544f289f11306283200dc91f002e005448b8867031201bc03689392ebe005c00a8917123e219c0c4806f12ea04c43e7880d003600fc31e855f128a27b44fc8a7f152205844c181191ee615c47704945802e0064c3f97d324f124e64338975122e1f3c40680170032006c4d689b10c7a61fcbe9855f24f1247e4288a1d1092183451c49178f9e5cd23c3c06f002e04d44f889e5141a26843c38a1c91bb112c83f48258fb24e5a3c3c119007e18842dc8cf91dde3f342b8930e8e975f3c512469180e601bc038806d140915b604280d5162a5fda276c6172d7e13b4040803f0ada1d2c3488a6f2a62006c30b885d104a60248a284d70a821e1c9f748258c2e5afc5408a950c322544550469189da02042b688250d2228343128a1490bb033c3b4847b067e0ce4390827d30d1209e33f896111a64a1a348c0cf08f6006c30b980909ae4fbc13e8690904b15b4067874b08f613b40408617025e44ec0fd8173007e0854a988a610c3629923a5c56d0e9604bc23d8617019e07ec10a874b0c2e15b427680812d7e209c42e95f11049217652d860b1541209e284882514b6181454a4825942a186c3028a508f934fbc13e87f507cd1d2e27680810ada1d2c3e48a4b08f6006c30b96bf14b6) (ReplayFast.packedGroup 6 0x345eada97330265345607f81b502cd344e5f383471689343e0268223190d343642a924c9a131a143d94d0786f20eaa682c28d235104860d583b9024133fe3b0964909a2033c23d834305920b1464a803102525b6267ec46326e533e636d919b2dda1fe43fb84f502b601c2678c751309128fe10b815c945f048489695a0945302540594a23858602bc0b7926e941713dc2a049bd8fbe1d84b76987b09aa4d4c13d82a5088e2cfc285853109ee039c93a8080888f4d4cc3d82a504f613543ef87612dda16acbd0812d02aa2bb465f853086f7111c1bd93328d6f1adc8a948d9868e5a72381c8072fc51a5e46c8a2914361a5c3818a0a929f213c6204703a246284c30089fa8d2f286c3818a2313f6183c300860b146e284c50198070a9e28bc34b894722126004bea8a3e8e07286c4a78a370e821c0c51f884910311c0e3a08033006e1d44c039603145e10ecc00899b1246235c4a589fb0e565be438192ef05be26f24a7ca1b0c1e27ea46cc8d9129e18244fd4cdb8e5e336a371c6e3243d253e4a79145142533b6154840e929f253c46c49efacde32b24a7ca030c2227ea46cca29146e236442a964d1379236642a8033006e601c517872d253a493421d8a230d2e253c46c82df0572113c4f74ce9887614fa34bc7270d2d2576315811923aa33a2472c95d11c933a6315914a8d2f00dc01c86c70d2d1a6601b80390f7a1a6266fc39f1e460b7a66dc7b50d31333e01784b6913f06dc0a083b9152a227c8b54ccd976e10fc5b24cc381fe06dc0b24cc187764dda62ad50b0736230c4488a62802b005462a4c83802a320a65fc015247932f600a952499770054a6e4cb7802a583265ac01520b932ce00a989e99630054c364cad802a5c0a108c015042132ae00a95da995300548954271802a09c2652c0152339094600a8250994700548e14ca1802a4cb264fc0152e61327600a968e992f0054a4c4c95802a5b520c0c0150301324e00a96a099230054b744c8d802a5b9a645c0152e21322600a9684990f0054b384c85802a525a29ec0150a7931ee00a966898eb00549214c73802a586a635c015247522fe00a88be98c700549794c5b802a52ba627c0152291313600a951e98970054a424c3b802a50f261cc01525cd30de00a92e4986300548de4bd5802a44e25dac01525292cfe00a9292966700549474b15802a417a4acc01512b1200600a8800961300548824aff802a441a57cc015237d2bb600a91d2959f00548ef4ac9802a46e24c3c015130d0dae00a836a958b00548b64ac3802a459a018c0150061020600a80809567050c6c84aad97de2aa63048bda951f0b545474aa79c5e0b548374aa58f5a5e9c0024aa3802a1eac1c4838705824cb2550c7ad0f461ea4bc54a99a33e267254bd1fd038206bc7c64a958282046a549c07f2ab2093425e45b38c8616ca548c80725b5119e233932e940b0efc50240cd81b603320fbc0ff03ed0d9606d83648df71f1437d4a8f806e36aa4efc04713bd09e632a827884cf11b41334a8d89ee36823e5c2b90f952a2e21e98829513038c599490788be241a542c6472f0d1e563aa87949507516c61b4a63827a298a540c0f92a2d29fe26d95c080e7142c039401989d600624d2c46f13492096324882494fb193cc0445578aae5e3a53cc64d269929de06a97f6888b010c2224a75839a526a539c64930d529c60cf96ac94df1f0ca324a6b8f7a49c2468c29111a1299600a84f9055e2562531c0f7021929861e992bc94bb070c09e80f70b122734a754a5b94b6410c82b81c71d21296e52d90f5035e3b7252dc1b303623b2237bc86322320dd4a1c86f7082d295e3e9948a94ab0054b88987702e251ec16591de94a30fc41f481052ce929065208194949f113cb014a398a9a28e2525ca4b0c0617fc5364a4b94c618345494a478a9a17242bb4a4180ca007422a80b29473013c02585c90fa616c2518d24d0fde4b0a515c04f00961554b114a2580ce019410d4a0d876e2ce2502c315051a4ffa4fec59b260d27de3f3942493eb2b2c564860f159d27c607191548b4f054ca9c93c9026204dc2d3942493cb0de44f246dd8dba464a4f6c0152b6127963f0948a93bf137c16949d781ae41324eac0d71aed2736442891d0172003426149c585260c54aee44a9891e136c25449bf8362081a4d9c03301aa21824bdc7d50ff925462a687d324b5240600a87a30fee582c15892e291ff033c3b48475258909e600a87690fba135436197cd275209e48e99293025616d23c2c4f50f091e1e01a80331bb91d2ebfc833303091a8e277857c8d270ff444f81208ae31cb415b834705b9135e5838ac308be2b2a1e0c1e11d750b4e01b936e82d7050c08e40cd82d65402039c2c9019a0282038c01501e6452491d87f8807f1d8cb02969b29465a4a01dc73b0dc61a9200dc015009634c200cc59d0b4600b426b40178772545200ac0170ae200ec169801b003201c4932827f007e1a4c52089cd13ca1f3c1bb845b002a0fcc1e08a2b2d961d7c3f8803d80e6210200ac03f0036273401d926513ca005400b803d076610ecc1892768d2700ec93280150ae20b4c00d8a411462291c8fd89fd090619444f6403f8ae227c200bc57113e200ec01f801725ea289200bc03d007e005c3548a24802f26fc00a8441007649942b8803d007e2894353873b0db2)))) (q (q (ReplayFast.packedGroup 6 0x6346f68efd150a0b5478e829f22a6512c1d3917522d2523c89884b3042204da266c151009a50fc1d98131026a0a7c8a9944b042651ac2668080918f464c68e9193118e42042b08f4127ae222c6c5838d068a3a9c8ce90bd23a24334bf48483061e121c2b08f4127ae2244470883b219233d40c68ff7136a46e267ac3ad21721ec48b58cf501a603a41a782d71c5147460e781d91fee556c75a519d877e46749bb90b9036e06347fb48c78ac2464c46393d7112623f40a083451d4e0e341ff51b98372178c56b516b8cee15da463d1b91e4e464c1a28ea7071a45ac4638f54a373464c68ec11706f21f541f648c7877605041c683f911ea231c44b97e91a3a47447b5883b23723d9a8e8c00f01fe098c77e830f039e120a8dcc141023e2a543108583173619dc7b14d1d877605042438485033e0c3c08d800f1a3945ae1dd814107f223d4463831522d634747a5800f031a227c77e519da7ae222c46383bf062a4ddc13181b700163fdc0c58e2905ae03748b9516b82820eec8b588f5118e0c5468e800b001e227c77e818b2f6637b28c9d7e923263d0477991b923263bcc6718ce106f246749cf51b982a23c9c6718ce1068a4754729831723523d540ea8137026246e424351a988b20edc19c8b38a327464c1da97e9068a0e342b091d11f6642048d4831508b2475475a833901b22d0422e972b03963fdc07c952b27ba044a8eac15101c6074c10d8865026d474e68d8b56a3a30d1475391cb871a470e2b091bf828e46f69ea8114a3731f641bf948aa3270d1475397e9071a15848c98b5b235335fc6c090bd1f6605440ea919d233f121c09b81310fb250928cec1d513ca0f8c7e65193868a3a9c1c6856108b22d6c7d99081062a464c8ce87db06f20fa28cec1511b0235fc59c833903a65fd28c9c76b02a211648c98453287e291c9f88134a32711648c988592199464e0a88865042a4fc409b4b5b828e506408a4afd96b62bf28c6c043006a26c44308561112e177c2bf8970a10725c49ba93d6a0f743c444150778112059a753cea720ee0a6c1469080a0ef3a9c83b829121213a9e147829d053241ea59dd083051a424a560c11527ee12a22d0c5a1154125763e2895c95772cec560846915752cee236846b167539de7b88fe7035239da736ce6d037606940db8e589cdb157c0d181a11cc9251649c89450342069c73649399d4e251449c4ea79ce63db40e18fe89d2f04fc09e8f029a0b0c641df8d049bab3a5c75382d51ba9461e8aa98cd043545ce9b580a6a2db0b549e84e11857621243e7916d02ae2064383883f1c2221028b6c8490f9e271c42487cf0ff6056440c8707107e38460ee9440954f0a5414c90648897112c7088aa6a2cf12c4353515989de15028a4c7a50ff21ba43758080a28f1904992513b88820ae439b984b082d33e63e88cf8a27319ec89ac15701e227b2899c2bd0d0a1d0c391478d85721e32896c73730ad44ae3e2861f105932fe0248cbea20f13c43f6815b22f24f942ef423b94c6224443d88c3047a08ec02b9386a20b089412950f1853a00d40a393f2a0ff05240a6814f1e09417e012812901a1402670282d52011027604b809d067d4176272814d0cc62aaa193c69f2c2a5582171c223064e13cc34f91752aee0b8a826c1012ce93f5e07b956c9f9b5094a434f738b0a03dc2e04f2382b2177a76ec803262924064808576928b068c4a24e7984664a1c934933498f31da4959494d86ea2532439c37510e64a9a638c0271cf10a0e115828297630b542b64b07828e052c7714af78f8e1f0c3e28bb095eb2bd457b8b0718e2189c63c4ebb8bb250bc0994e878f864ab273cc025071538563b086be98d31194a278bb3a23660825c6c04d054a0202091c37302452e2e8d991ae970f089c12c406d86ea10f4036441f8572107a5c2c5390a6602025c1c70d0e0e0124027853096b72d6c30d861f17052d6e5c4862517092bf65c68b8b0c322e1a57bcaf72e9a2bf257bc62915ed268621e89a096870a740a5920507fd2bee3dd869489af135c2328afa929b209c4a69112967b1f4cbfe4b03a32e600257dcb3d17652bd657a86230c4218746344af595ea2c0c30c8afa95eb187c30d8af4967b11745e9445b967a2f4c5d9845b16b52cf659e8b4308d22e4259ec46308be2cf235fc7d10db21afa4d0c37524d6513c362890512061ffc92388e907e626826e2c02d005e0e2a6dfcf75035239e26d9c07f00f6177a198c3310a3e1c8a6d7c7b9087e60626d5c3ad07661e941be983d0ff1368631198208f930f9c3e482a50de136769f8917524c5366e286850f0061365e31f867a9b234de47e44d89880a1fe26bec44f283935de32893fa9adf05ccad74cad8a1a32b26b5c7b3317615d26b4c64f192d359603a840e9ac31b1c9a84d5f871205fc219490b84fe0a8c4854d5d8f7e0dd437c4d598c6a321a03ec07d25fd353e15582b1075d353639597ca94ab11c452a4d4b818e0d64a394d458c3e4424a384d4386ea254a67fc27d19fd34febd485769a772ab4303861117bd34de1d4825289730afcafd4497892e12e2699c2ad05520c0a502ca052ab934c601980dd240d34ae0a184dd0b0a170a106c3b9041a354454a4d21886e50743d7838919412a160dd856c8def10fc37b44478aaa447c32384471509347e4248c409a3760b459c845f1681) (q (ReplayFast.packedGroup 6 0x22d4102819f113e2a843308abe87430b84552838d05ae037cbf483e51686114c0a5876b11c208140cf83a1113e06b40d481ab13ca2afc42c8835107620340848e51012e25a255fcf690a5239524f2cf530a52392a44fcef513ca198442c883b1de10e860c7845305360e341d08101076a0fe447d8aa1113e139426f8f5f28463d92550c8590f9e1ff4523955093cb3bac33081af1de214a471e43e581be0f92170c0df05ae0f9417048e182960a6c266489f9a6237ba170c76b05c121d643a8189012e227c0d488c78356392a44fc14b040a2afc45883b91b16392cad08de490eb052c0cf9733040a216445a8f5711f254d21f2c38d0cba2d0a170c3ad0f6207fc67a42d785ae0b8481880df0ac23d040a2838d022a2234459820f040a21d40cf8d811afe5fa41f28ff7034a069c85e90c9113e0f8cabc87fc913f121c41d90cc87cb36046bf83a113ca1994aa890c485c30b840a0829907ca114c16b97e9071a15844638aa102820a643b580df113e0ed4c1281f716b63bf40c78ce31bd9227e06f81410532227c4708b5b01ee0ee41dd95bb033e06840d48fef200239ec199848291c3037c0a082991dfa06842668204913f050414c88e1031e05043b58ded113e338e06f86611ed63d9c42c85291076394c7aa8ce1810a06a418c94d0918f0b840a0829905ae0e342b088c715433c44470d3d527ad231e1c682e10cba227e0a0829920b6133699488b485c30a641c68561237e0b821d0d5372602479a170c2d707ca0e8414c97e9071a33846718ef31e22037c0a588e1099a3c9c44f8efd05c23d544638aa107c62794a12813302aa5bf27a5c6631ece20ec7b542e1829642041704aa1918e120c1878aa10cca19847b189fd1ecd2a8606f8aa0913f037c14c838d113e040479380df19c6338414c8345071a3d2c7aa83b7062a46a4c1281df0cca493c7b14f4b9e96078424387d9291523863d8837f06f223842bb44cd85ae3c440a580df1de60f941d08299071a0ebc2668efd202a0ed41ef83f91eaa420647c81a52ab9405677e8f110296037c14c876b28960c3c5508f11032a19947b18f9789ea52fa550c76b143e286c4ea8c771ca6136497044cd9e22037c7798299071a133444fc3b5304a19943308f632ace3d9a266cef3020211447888ce3071a454ca47889f026a19940aa8f6287430e3432e886507421ec41bf83a70aee13341bc85d5028e04d47c58f97079e416a266c2991de63c4406f9825076a055409a43a1899a5fa41d083ae899b219432e8299071a1584840814716b604541da888b111a362c459905b1f1640541db90411e963fac55081eb099a42e2550c865154142e60cf81eb2c5e3a3a840c8650cba0a641c68f271de63c4406f814b304a0ed41db8f551e963bf44638aa195424c1c2bb48c781be067c0f588c71ca53d2e0f091e68743219432e829908a20e342b0889f028e2d6c08a83b5111622348a9944b1b1622cc187905b1f1642047f5819527323a3c06c83a1011202dc820819f15423d2a840c18f1c12479c0cf81df14ee3a3a44fc2991de63c4406f814b304a083c1da88b12896362c187889f032a3bf49cc8a8593aa394a44fd1e7031e067c0ef8ded14ee394a1f2c2d7071a15841d6943f0f620de41f290311e82037c0a28115111a22cc102819f113e21d67d981ad035243242948eb487cb0eb416b838d0ac20f9443a8a850cba4202542c14105322a145ad93d70776223480a88b320b542063b58e318f6233d60ce94c10af52a1614c8f271e220eecc47487585ae21d40cb48f58ffa23862ec85c90269231e18b8e3090eb0e3414c83e523860eb41bc87b1287e3bcc43a889fa49e15da43acf27068a07840ef8f55062a46a21f2c2d7075a0de43d283b3009a46448a983e50d79133606c8e8e87cb06740cb87b1012215ec2498c7285af0e342b0876b118e01341f28f4105ae06440c68e291fee037407c80870226224443d94ff2afa0b54860915101e213bc04082170a810b5e7a0804d0ac20eb41d990b90f4a1ec41bc9191053e454c2668cf50d7a3ecc71482d701ba45cc04184d118e50f961c6856107ca21d41da8379075a06340a0829916b60fe477e88f501fe225c54a81b9036a3d9c2948e5290eb15841f297e9118e23842298191031a0e3444f8a8510e93d2e8b1848690eb050414c8ded10ea3bf268ec83b10b121d607f808701ba00cc021804d10ea0d1c16a8f1d053e512c1998e53036a29dc441888110da289c45284d901523454108860915c121d604380dd28de0c3c241819f03ba21d47b3489f913e2a169eb889311fa050414c83fe91c30f94463804d075a50fc1d987a50f620df48c8829f22a6512c35e8cf5150a1584a25830f009a1ec414f8cf5066634749eb889111c246443d291530d7a0a640cd829f0f621ebc3d5804d0aee15ec0ac8cab0926034c639834f013e0b4435091749a3b0a647a58ded1ca60b5ca624a85868a2a140cd4cf59a7e420244fcf551dfa03fc44f4a85813a15ec249803087cb0a64463838d0ac22a141da8379075e0eb4111829f08a209545ad8aa5009a338c77989e507ca3f3410884b309ea15f2542c2992fd22a142b08cf51a394206aa785769a3b33846718ef302a207548cf4a858532231c8e58a8499eb051c1c691bc950b01341a28ce31de63d540a891d51ca60c6426684510322) (ReplayFast.packedGroup 6 0x55ba6f5ca4711f537a63328f64951f389c3328deb1e362a3c7924d31a01a3e2c704829305aa4f1c4d84ab39c6200d414d800720963bfc7c243a18cba3d2c14d8e2107422acc3368ef51eca3d7c7ae8f1e9567389c710829b1dca010c5598deb1ec2393c6988f629567010c6f4803315662aac2c18f5a9dcb3b947788eed1c7a277c7b1c8b7137d37a66ef8de91bb63d7601b8ab29eb30514b6f81149ea712642bd43a18cba1e1c1d08ee31e162ace0218ab29e973c447798f631bda3d7478e80df1c4e010c01984dd0b0a0a4c5554f3f8036100409a4f3d964a0d1c5a74f3b89c6463279cca5b04093c9e1028edf9fc606a476f4f0985360f74003920709ca43e26f1c05900a2378a77fc4e513613bee0429172888b13943318445240d3b6602081b10352481c2728fda9c933be47248ed89df306c40d48fde9c97037c725829b000238f46e48e4f1ca2010c0198ef88003389c0008e7b1b813b06639803104460ec2000ce270002021476084e51bd53be62c1905c9d8301049898e7b836206a47784e4b9ece3bcc7b185831e962ffa724c6631db539163b283c121fe56d447d4de39c62045444892071a6203646e64a0581be28146f14e31829204f47c34a05853638c401a8145022a22444468007116608147228ec11cd2281474e4e4580823f5427288689c63389c7188e3d1c963914502c1ab140938c67128dc19b8202e2713c13f029a3bba712c1a9035e3baa710c4e509be3d62701ce53010a37b26f1cde3028a045444688b3040a379476381ab1cdd37960d481af1f8d378e7b18f271de6394c0a68317035253426d3ceff1dea3d947af939b1ca93676b3680af159d27963b589e501e236746d38da989ea15026d3c0f122b215f26cec76b000627945ad86751aff4fe43fb4d1d89ea19d42a04ce1aafe58825adc0f10cf245643f9857c93cb1dac0ce80ed05ae13d42a085d305ad133600d840111f50b5e0ce8197012215dc2be87b10aa213bcb109333096d08ee16a8b24813b05149d99878800f011c6d440038006001c1c685610ed60274078823b1e860b840c8818d1c563fe406e80f9010e044c448887b2afa4564861423b813a03c43b5954b13c902a65918347169902760018007071a15843b5809d20663d0c05490c709ea15847a1838d2066051408a888d1166037c67a82050cc2432ca5f81952ace14a4bca8fb48153199467a409d8ed6000c266845108a6001c16b97e913ca216427a94bf032a6144054876b148e176414d838d0ac22d6c6708d7f013a34741bc83a711f6401c7be82d513621b3c11d4d1d954a216440687cf0212158468e409d954a1dac42c880d0f9e04242b08145022a2244446887b116608140cf88e1033e0d140c48083012e029c7598347107620dc04e8b551b03180c5a54d7f954a216440687cf02120a6c1c6856116460b5467a9007074e34769f283ff20562a847be4cf5828a04548c1905a99c321642b08e03028a045444688b3041e0814330819f1c4e238441d8df5035638825adc0a910b23c146f18b5b0cc23cfcab3852910763ba47248f39027e33825adc033154a216440687cf02120a6c2b08b23143e0b5478b83a727ca0ffc79d8ee909c6561409f88688007219432e8aa5000e0b5c2b08003042a19e433a866f1b0a3d0c9fc90c721963f342728fb501ee160c92b40038cba001c1c6856116b602a400190331e86338e0a28da68007001c16b8b5b01520f94229865d071a1584339943b000502a606f80dd1c05000e14d8ce319ea000c0a281492059000e01981151122223443d88b3041e40b42729207000628ec0548a1699eb00cc14d8f3d1e0a41fc272905b18ee22cc0018a3b142e289c054c6090151338e6f18e031c4a1394ab14b5b87ca114432e8561031e2d6c8198f431ff2275c9cc8eb696b719cc9fc889e87cb0f940ce4abf9be23814550c4e3136127969fc87fc922706f483b40078ac2001c1c682d7053646fa47dc1010269227e33987fc87cb0eb41d981970f6202442bb857b2c421754125921f2c55001e00383e50ed6227c05588f78f461fe244fc00701e2227c22983e50ed621643e7954b0ff9227e00383e50ed60b861d687b1015734fcb0e400787ca0b841c6876b1e261334229845110b2001c1a697a51646614459740078ed60f9417082d71e26133422988590f9e1ff42eb845105360e342b080ab0f62154c2b98f0909c652fc6ee81950a2e0ffc7718141000d0ffe52388590f9e1ff42ec88e103c623d4a19971d30a64f7c1278d9c800f00e41ff88f711f6244c003920681571dac1f282e105ae3c4c266845310b21f3c2288ccb154a0a6c1c694552ec21ecc2bd8f0106fe530447a8ddd1dc60b540a083ff2f4a2c8c47b860f0155133671883ac87cb0b8416b838d0ac219741f283a187423c3433c8f6487cb0a6c2729202874319d43398f1285c30b5c14d838d0ac2052c8de83a105ae0a6c06f82e107ca114c0a581ff071a1dac0ca889f099a08140d081ad03563bfc77c8d1d1df5227e5a1814b0ed61334102819f113e279477a94c10cc215f42bd96951ed1279642c883b11c21984778489f833e227c4708eff034a3d5a470caa510b21f3c3fe85d9148e2034acd489f9dc2069477543a1871a0b5c14d814b0ac246f4170838d05ae0a6c06f83e51686114c0a5876b0742010c02083ff11f2))) (q (ReplayFast.packedGroup 6 0x1dac8ac80e72f120d2c36c872724710d2e9db874d2f6a25b44b59119221210744178a9713e90b3e3f484f91a9e4f9c68486f083e728144f2845100021e4c27c97e904aa5f4c1c685610ed62a942bd81f3032a05cc0b7816d0bb249cc3f48ab307f65d841bc813508fa339c2649577096e008c167807722b10b3e559819f061e1dac37880810ec61b0c06980c30e460b3c1a5878712ed0d2e1a2876b069661c443a91bf013a38aa43acf4310ea3bd2673c4b1199731cc385c06522b107ce2bd8aa513ca1144000879309f20954be9838d0ac21dac0c785d924e62acc385837f06f204d40f9847d0ed228a45ac8077092612c424a8bb1abb24c825acca29012a01946394ab399ce23046c24a058ba61e4a0f9d39903e52796000879309f20ecc15585d9140a279498f89f7151f03c40404a5b93a20d1c4e04a05940a067252bc65b15ea432c4608f68940b00043c984f907660aac4f2931f0bb202c404089f780465eba4f2c00104aa0eccae28daa92ef3d0c7da8e2b1df63ada3c3c2990f0e050458348c1853246fa45ec7632dd91e4e12a960b0aed095600087f100021fbc12a447d8d361d1a04dc69d0492026c01843358ece2034026822322ea00c436c869d05920cd48a9847d067d100e0a28e3081370b2404d833c84ab100c228845300021b141a2876b0aee15f43d884f3075e353c34f917504aa1bc411286a30ec60cf429293208d471dac3514787a6560d3a385cd4f064e0eba351d2991b3e3cf2201c001075a1ec46b34317901a50cc41a942485ab13943c9411383ce602a031c04d1d8100063b5800101e2347400080f10ed615f48ac800127f235e2001c11514c605247ee40018806000c4f280630fe6000478983a9068a0e342b086a320b20a6c748900f1c1661c406c8085014e21e444788c12a1a044a000c00100c613d416a80e708890b562b082d5071a051408a8891006a100c18b80df0006279403187f307460ea42288aa50f0e0a6c71d83dd240e138c36787ed0e161a9c71b823b20e51c2e9f284c90e161a923c3c145022a223445980df1e4d11163b5854085ab100c18b800313ca018c0ad87f30752111406f8ef51e3e39546f781a9010a0b545ac44038ed600047cb8062862f000c4f280630fe60ea41c68561062e1a8c2018145022a2234459878690d7068cad0484792ea4c1a3c3c0df032a0f04ab38f388d47056c222c40b197d100e0ca83450782559c78f8e551bde296cc3a8bb0862f012c0ad84f501da08f6205808080c7000400189e507520e343b584030d46034c0738317088a018c2b089771c6204544488ab30afa08f434684c880c71e1c7718f011e1a37747888e4100860a5c16a84e50286018a222c561108e0e340a28115111a22cc4488035062e1a8c07380d30ed6279400084032876000c1d4844908a615dc9fc857d032a15442a9854d29921a9467a88bd088a1484784886b10b1111614d8445040a3b6473581ad1dad22f63528205033e392432d8edf10d70e34b7e83450a4220ec32c91c722d2062498280831409211e00189e507520c5c3b5800108061a8c07389d50536389c069845108a60e342b0857727f215f42a8854d29921a344238def1eca3c7c1ee803309ca0b54a7a48478d4a1c1c1c6876b10b25bf44358e4b108d21ae35289d5068a148441d8e21238e45a4982886a862f27dc35180e700ea1dac4f280010806000c1d48453071a15dc9fc857d032a15442a9854d078237aca648d1707a61a3442c90172ad6403c748904f20b21ab418b88bc93ef27dc35180e701a601d43b589e50002100c2b0838d028a045444688b30006114c3b5857727f206542a9854d0782551c68b88591e7127de3518075000627941d18a8f1e26332c6648a5713ee5bf409a4a8f8d4601d43b589e50002100c001845108a60d143b58577032a15442a68deb209a551c722885d10b237a40544a85808239a2351c6a30ed600042a049779c120374698486b951e02a2201d4c10af900062e980008743036406e8dcc800314cc8a2853910ca197400189e507460ea4224838d0ac24fe42bb857d0aa2154c25b868d0d4a1c1c386870f1dca25dc0ca83a1000200d467a823d00ae378a11ece31022a22444618d31053608f44d884e51c0e55bc805423d9be23de416a823c800300043c38f011dc63c346ee8f11052e0b5411e804309ca050c06e886a8743154c2a88049012e14a42928189159e1af4c34822f260a100c56240019c4e037c32e83a10a42275414d8a85008600047278dc91ca2139401985831555000614d80df00012a167138ef11dde376c71e89bf09ca00cc020920893ab037c7798ded1e3a394c70182d503522d624bbc00310ca14e429985770aa63b944f283a90afa154425b86a50e1a1c1c34693f90cba11441c68561031e02cc9cc9411010625dc67a8e31022a222c4488d8b1186275414d8a8501b20d3411e8e7e950b2acc290893901723a2c72c953d1cfd27567f58f8b1d1e06d406c939492ef19744ea8f131dc63bdc7868f110cda251407f84e512ee160c78749d58a6614e432e80df1c4e369c290956b05462b14201827f061e2a144ea8e43116e081c0d08e7b1c7d390e44280bb1c9e54f472149d59c7a27547704a85950a3bf26d3c5310cda369a772c1531e7d047e07b811e9c7700d414d83dd000e481c83a8e3b0d9e) (q (ReplayFast.packedGroup 6 0x2240da8d152a8a05942f190ad082242d40278211007a196a18fc32722bd031e32e82190b8a2b0c26e90ac8187603475785770aa21ec42be830f2ac245748af8e1f1fea06d453b40ad813615841c680010fe210343fa857d148e10142bb8553026a02b485890270cca030c02480e71b4502b63b5809b05625a1a04dca4700020e342b0887511e21fbc2e985d90fd2026c056837f06f20e9c09a80c700ee0a94157918720fa424c79b8fad033e3302063c76b301a424c79b8aa7237d02b643a809b031a064447887e90bb21fbc5528001071a1dac6a7980d0ac235d48498f371c3e3fd49f28147010e429c08a8517282a2244856887b30ba32aa04dc8f10bb21fbc5238001071a158404d8289054a353c157837f06f2424c8138f3720fa04d40a581151f5a224c1dd93e88137026c47887ef00020e342b0876b015a15ec3d883af22ea031c1b390931e6e41f414791be818f23c42ec84f9013602b42bd87b1075e60f40108081044a45d43b586f10ec6031cb43833c815b23c427c809b0ed61bc435585d90fde21d45238aa500020e342b0857306960dfc1bc837d074e04d4056827f06ce41f484990271e6e41947d6828f2776052c08a888d119102b6523876b00022a9447885d90ae60d2c1bf8379026a21d41be87ab09f2026c37887ef08a65fa41c68763015a0c7c91487472aee13245d8431f890e5a1c6e1909e815b1bc43b1819f015a124c24a874726421c8c18f832f21263cdc7d6909f07724dda1a5c7ef07f65a1c6ba409b91e21fa43f78a4700021dac36c86eb01360d9c34684f9154a0e342b08d7521263cdc0a381151122230c48a834b0af6429c3d884a9252e42b21a5cd750d1a0e342b9869f27ca596c83282832a6641f204dc6eb0db21a3447887e90bb2174c3f784f92fd2291c5528001071a15843b5834b0af61ea43d885510aa6153c94b83af0d3a092434d929b12ea58443b3957922a65ae40ca964501363fd48138fad03420dba34dc76b015a2bd432d90cb1ed243ec87b8147158102b60cf836f006202b4040436f80960134032836f21263cdc83e8cc11f590d2e47885d90ba61fbcbf48aa50ed612c434d869f075e1eac1a5876716b2065404f8cca86971a7c93183af0db21bac141876b0e1631cc8a4834b05920304243876906850d2e6399149015b02b41a54901842e086404048f18aee1ec41d7857d0aa2558243ac3b3075a1ec41be857b0d3e60f23c9cf210636391a12ac04901873abc8138f371f5a035c0d48f5881573abc8138f3713ae3fd2000c00101561fd406181f388a203862bb857d0f621544ab083b08187030c05580010fea50ec12a97d30ed615f427980e12532296c48082190152180cc3740e18156101400087f50aee1034061857d0ef613cc2a887b10fd60ac412a8a832ac21b641d8844901c207ca16bcc0f0c022fa2127c609180d07ce3b581f304264562070c345042a08648a783390576121a061c24f0f6202ac00087f504aa15f407080ab0002030c3f5840504aa0b5c224803d05ae112405580010fea15f4061824f0aa21eb43d4943b0fd6103415882552c221d9c2799409066a5ae40ca42d7815600043fa857d049e1ec415887928187093c3d880ab00021fd412a857d0186038622893331505030e12a97d301560b5c00087f528761dac06180a901c24a623c9c3270761030e12a97d301560b5c00087f5049e15f4202854d0f6250ec3c983a901861b141a2876b22b2039c3b4978908b223c4595872d10ea30ba478c729188621d63a697b515ee605a061c5512812030a3c9c4f307621a7c66793a285af000405587f5049e15f427985532876103415882550cf60b5c2288449066a0654351cb850c8600740c4433581da3382127c0ab00021fd42bb40e18c1e21d2061c7b12d8623c2055c2552fa600042b0879309f202ac3d487b10f461eb42a885530a9a153c1d783ad1a9e11442e985d90186038452d8a8e81c30d141c680e1230e01940718a570ece0cd419e809b278903864bb821081871e4c2ec80ab0f620eb422880011a9e0ebc2a687ad0f461ea427c97e904aa5f4c362838d0ac21dac0618a5b01021a8c36c869d0492093c56780ad032a05bcaa8809f07da1d944b540c38f2617642e980ab0f620eb422880011a9e0ebc2a785530f5a1ea427c97e904aa5f4c1a2876b018625b40ca80e113c925b60c48027307a1a743b4809e818702ac3d883af0f26153c12a97d300020d143b580c3032a27d4070c065015a03844b649f58ba617646a784f913cb02044bbca21147a180c50c40c38f26174c05587b100020ebc27c83450ed605bc2228065018625b656782250492088c19e8763305523c63d687a30f521d8c45e8acf012a027c0ca41f381e2461a055c7930ba607cc3b580aa859f23c43da8d6283e7279422887932fd20954000838d0ac21dac0f987e915660b3c1bc896b007b1d9401e496b9a8e121468d90bf11823d5a43acd13165d1e1e307847d9a262c6a1a5c16f032907ce12a834b13ca1dac00087930ba615841c697d315660b3c3d781f308a215ec23e8787298206523c3c79300021fa412a87670ac20e3455997e92e825ae21a5c561071a09540f987930ba649ccbe989e52fd21dac0008ab3059e0de452b87af1d760dc422883450af611f4b698509056a56bcc3286170ed210ec0af84870d8a) (ReplayFast.packedGroup 6 0x127c00293e5033a109c424800108ae04242e483272b020ba417e876530a252b4a558722864f21243b5940d096e55dc014802f064e25a24ebcb8704b226ce34587b292db0a246628ea692d70a5414e9062922b175c2e9876b297d232614a88c891e3174c3c248e198e20622464c397237d231e4d98d8b276121fe3568b6090eb011c0228f9a8fd701140208e5c8fd306b40d581a91ba220ec6eb456d808615b23d5c04d054202023d4c7a91e820a5c78b47a9852a0a7478e479381c60544bef470b8e163fc40e08f6e8ef73abc7fa81b51f591c2e0dd81b51f411bc6ad093951bfd1a7eaa38ff48d37409c75781a91f59184e6a495a0864f21643e7876522b201dc27783270cb23184ab594308ae72a5c764904303523f222b6c0411cb1133601a94f0892b06dc00b43ff812e07940c443e5863615b21b2c147028a04f47be42559aea35cc3d941f3809a020201ed6110ece5ae2003cdfb107637da001ce6d1cee06bc0d58e568003000c00384510ed6000401e8b5b03e635fa000c003000e487c2288001071a15843b5819d032e02c41ff84f52a96150432e88650baa0f942668ac5092a2e141b282f104a9125622882d10002092c0299065212e3eb483e844598aa3cda1ffc0af08a215dc2be85510aa6018c25b806b1b390d961d883b30f62056c19ac57b1a7e58a4040432790b21f3cb994321837233da003c007000607cc9fc8d790afa13bc170c0f1088907ce078876b1a3906163f988e081373abcad58e1e80a70a9c15683b2807b0b841d6867523d9001e0018001071a15843b5803d00a60a24193819d032a114c0c2809703e6026c29485730ce60c8429280071dce3ccc79a8de11e5e3a5c0d6803301b64fcc45a8364800f00d40a281151116224444b833501b60ffcadb8fab000e3e921ffd0b3000e42a219acdf31c36385c2c48fd686430004813409b80d22a941b382a701361eac3d88c730af6459c24a8747064106161938053007a00041c6856107fe06142b9865d0cce0cd22b9c07700fe11120c2c03d00a601a4001876b06ce0a8404d87a50f620dfc1be857b0ae62194333956b15da06122b9c07700fe15021ffc077074f1dacaa540c7818e3a0406a8e00863f178c30941119fda3a440da8f8c80a700f4088805283e7025c02484490202562cab381df0b3e15ca088c5d9197d03863ea8d8880a7014c193803d0ed65a1c1c68001032a0384088902700020e342b08145022a222c6c58eaf1c3e0e9c7d6411180023cda070c5612ace409c79b90b50cc20382029c76b00060c9c0ca819d08a607cc01e87f3148e17645528859101a1f9408483ff0bae1124000838d0ac25a1cc28869b022220ecaa580d300a63a04700902327c63dea029c145022a223445980530d6a0c7c34f46b5835206b4755469f9cbe26fc7d4469d9116362c70d95a11d550c7e3308fa88223158434e80d3063e3dec8bb9019203603dc4d883b902210c7e2b0869f063e3a84756829d237d1a7e2b080528d3b55fcb9981888d371dac42c8f351bc23c0c7238f291dce036c042836f03521a6c41d8f330cc221fc4df469b9dce0e348bd8f2b07722d0c5d1860317310ffe47d837907fd15ce0c4854f13de17d21b7c14b027e3ba219acf3701c3409c75790b503620382193c1f3007a0b563b58f9683e7174c01e4113901a04dc09983170fb61ad2029c1452766081201ec00300021daca1d857727f21ec42a987fd0fee5bf4205840d007a114c22483a903e6216419a819500a6012404b811303122b3c0f2971d2ff24f7c1428717045d014e3b58001000615dc2a993f90ffa1fdcb7e840b081a153409a803d08920ea40f98453066a06542be943b0ac20dbc193885907e60e34277805305aa051408a888b1b1619947d38e191d520e9e0d495a0864f40847408e011e063dec812900509ca03544d84053874e03840cf81892afe034c029883b064d0e9e79a8f311bc23b9c78a8e2709ca00cc06d80430ae50dbe3b5800327f21ff4205968685ab287478141f3a7f21ff4205840d007a0ea422485770a9a154cb7e87f70afa50ec1c685612d0e0cd40ca83a70cba04d433681f30d36067c1b7818880a7051416a831f022a014c02f8ead1d260b4c448469b81c240847bd90230b0634f20f9cee71d2e07ca19ac3350af91716563845f15c515ce14b8c34895338944638e3c85ab038418f8ead1d52373c16a8e5e81370a9c15683ae807b15dc3d8857d033a065c1d8809b012200f21d3c04901ce13bc040436f803a2e12070c145022a460c070433589de0cd21a5ce5b1cde277c734432f9d023dec0e19022864f5ac4538431f86d206a47d041f39e6a3c547998f311bc23b9c7818037052e13942c180db00862aaa070c207018f036c06b8dce81873c847948f2b0f26283204ed0251e6a027470e403d807a02b603c8b3281370194599403d8aa22b3c12484b6800700042b08a4700060b44228803d033a066c62481f30fea13e43f785d9263e0ecc1d682ab0f6227dc532808101a6038c79b8fad1c3e45cc0428eae807b114405880e10fea13e42ec931f07660eb415587b1010215ec0119458800700043b5809b0fe20ac4202840d0fd61fd42be80ad0ef6603452385770aa604d42be84f30f6250ec1c685611d5e42c479b8fad0006052407b888b112a362c44b88a31266030c063831f1fea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ecc3fc83a321112ec655e8adb156e01b45634b8785564b525b0c1a3034239c25adcb5b16c21dac2e985d716fb52fc0ca447d8ed602a423e986e96c3174ca214b5b94b6600a5acc6e101012d0e3b58da8965f1834583c5ff181d2bde80d81b71fc929c677c8a711cdd2bb604880b28507454c14183ae941b34fc50647e98f5e1eb43f44ac1857e261a55fcc7307592ace5598be12fa22f6a559cab3183218445f84ab38c16183c5fc4aab80d6019c2ef4aa1875a0ecc3d782b2951f06740cd8a8582b2568a53bccb31865277e02189de94e306b476d4a5b90a21dac00391432a95295eb3788f092d3055447d4341868206b40d08ff285cb0bdc172400b92d2002c8308297212108de11b87af0e225c2c21297f8846f20343d98237084e5a34bfc4a1d95ba1b1c56d42a185420a0a185c7090e360c2a506c54f2cde5eba502c2e705f21c8a184c7090e360c224ebc70d26151a96383977486cb2b3c352420184020d9241bc2e925f120ce2328dbc8d4b60e401843e9ab0655fc0c4429388862c6a003c00702b219dc1499440849f093c5f08bdf0c062fa2127c24f0c1e1804607431796fa2ddc3018b78849f093c60c42eb93ae560468442b385fe0baa149c00704260e9a0f7c60316d5061638696ea82272f0c3638bc0800f1fcc0038001062e20ecab38833106e166c08987ef030a1a940f7954113fa040c1f441ef8cb20c5a0c2c7ef0002001c18b86692ace20cc41b859b02261dac42481850b3605540f781350aa615ea0f7c5d700962954ab38155009600040f78293010206540cb80b108ad0a4e0258001056609b42bd8195032e2b3c057845683df559c0aa804b03de634404041ef8542245c0f7411382aa012c406849f09e200140ca8197022650943f7884911ea29541498456864f47c48c193c2862f1f94a8283270b92001c0aa83170f5a15ea4fbc7b9133927d60a595968083011c02280411d3920d6013883493df00d401c80331bcd26ceade93d313650dbe1e487b30e360dba4efc04715090d961b28ee302823c124b6c96d034a06847d0496d9fe206ac7b7496b85120a147534969801625a204ec09d2122418c1cb8f34922b00d401b80331bbd23c601496ba9193113c0ce4429a14a10a470e48c795720d1c55b447d8c0211f243cc22b07b20e2a43ad5bf31ba2c921b7c33f238907de1dc81f68007000c1b74835805606223f5c0891b811fa60858ac88d9f1a24b6d46a5a9461aec8c4461380861faa2b6c1b11cad157e1158030899b010c43a436f8abe39b473981c11ed90d067b781a71f510b4e0d081ab035a3ffa149c49f000a0bec18082ed0d4a55dc3914237901a20d421087b2840305141b7400780021fbc3f988f1064e0b4c005876b122a1334003856c80170a6c149829912da41a2003c8490fca1fcc2eb85c90ba61fbc3b5800700ba002c27184db2a9601dc07382371c523ecc1008eb4846f08dc7378dfd1fb2148477c8612846f00042b0834104023b4c29082371db63a640d691811166289c8b643419c7208dc70788c913a908deade802f04464f62005c05d001637e47e884df1f9614942908e671f9e02140d88d490171002e02e876b2a96039c0058e2304023ac2005c05d0ac2002c1008ecf09be3b2c2908ecd035a4604459888d27ae3932005c05d1c6a374c3f486cf040a22c44598d8b0682456c05c80bd076a0eec005830f068e384c11b944b1c19080604281a92302534445983472995001e3b588790072231caa580e730a2001c4b58e6100821a7428b93ad04022f824b5c96b13fe28ec3048a16800f37d46e5814b00824c4c0d781b1000d25ae2b0814b0019231e01c85610ed6010c09f954b01ce003409f80430fd24c4a43cc76b10f2231c7d7814b2a96039c73380410d39231e019876b008604fcaa580e70d3a4c4c0d681ab1d9a20ec75f48798ac237e44d88de68adb1dac48a832705a6133447887f30fde00048bb80a70ada411427185250a423e2c7048e8f20aa070c9d6456d80021fbc3f98915064e0b4c3b584cd11e245dc05388c710f23df4aa580e70ada3964583869c90f345dc3b588790282552c0738e83275a3acc0e0883b205121e62b08043001b00e443688790a2e55f400692c8918f158470487d7957e3772053c76b1c0a3e0c81580430282552c0738e89010a1a748228521208e3ec405c8883110223e451380a705a240241fe94a30776404234ec085006621b44638879068e029a266c0d32a9510a69d68eac87d737cc7d193ad1cbd0b4e19388f10fe6175c2e987ef000215843b5896b07d63ca48468f9d21220d949eb84e3008622444d882d312da41821f5c76b0ba6175c478891512d60c9c42487e50fe61fbc000856112d206544ef814b2a9601dc073842907d60b4434e84cd1bc2391c79681a927591a766f98fab1f46397c28b84e30082442a266c0f727ae26c44f285210d6a1a74330952e8853277c0a584291e6a3b9c6f08e471e5a010c01981a92bad10a60a584291f563e8c72f8f9f09c601041c984cc8853052c9eb89b1111a279445985210d6a08121f5c76508ae10a4213842507d6541419f85210fae0a14061803513ca26c46f98fa31f4a21d428b957093cb279485284db2155279627184df2141277e781901d1ef62a84812496b81a615024b4c96d12d50c9e3f785d30bae1f9448a8195101a) (ReplayFast.packedGroup 6 0x1724101409d850a002c2e894410fa617242e7876b10164934c3f88190ff25ca4a5f85410e0e1c3c3a2982b01ce448c620809d09aa1b0c2cd91790456114c0ca810911c221e43e4809b04ce11f4baa409b918e026a115c22b08420e0419f890a850b173c3b594bf0b92448c61982850ed6173c2a0912300ee1a2c229845504a617243f78685000a1a1c5b7891529850b863028ad6850b1724101800b0ba251040ca815f0ed617243e985cf0876202c40b8455089e21242a080e722465ae43b4852709120a142e7876b0a82039c2e885c90fde4d4c0059441032a113c891883508a623c425a8455102e527c4638a1d0851099e192826708c22f22142c28504020c9413384611a2a2f4a100c20121350a166708b0485072ecc20c4201ad7a406a005c00b0ed6039c6d4400b8b92002c2e782e080171dac27a94bf032a002c0b9876b18661fd43f687f309ea202cc3f88190e0e1c342a080770caa14c42c989651391002e3b58f97001507ee22a9398818b1c4c38e85308017002c3b5819501e236a2061ca4b14ce2a7c3038a868017002c0628b42801717240b9800a814f036405e8887069d002e3b5800b0caa30cc04ec7d310161fe492688190e0e1c24386870f0a621dd426a982a811f427c7d683b92125002e3b585cf25c206340b985c900150106408933080171dac04787e503f6010427a876b0a82019400584cf0b26148c061848107d5002e27a865503f607843f793530fca01042da87b125be0a143b587e50fde109421d8859102e58d43b584f5297e0784005847b07da11f4b8b828080171dac42c92c303c2277cb1a84f50a82034ca5f8201033e1214bd1876922a60a0c680800b013a1ad405390450d3a15bc00687d6813b12141878459122a232404e860b18e107ee020865509ea1dac0fd812f0fde4d4c2a0807718f20fae61992ef08f901060208285909230ca047c4f500ee1502020c76b008221643f281e10caa067c047804f099e164c29180c390b2202c212816d02de320c5388ca90f663314242408f8fde4d4c3f285d10b6a063c3b5808f13be080427a80c725be27bc96189e507d610a433094a90d9a1b4463e40418caa13d4ada81fb139204bc2cf85950fde4d4c2a0807718f225ac14294bf2d12067c61980411016109c65d87b28083031c02080c317623a0470090252032407c83d95a0976300d40a28bb10cc2116ca54909d09be426268acbfb0bfe3042670c76b0152351c30d986e976342a484790b3008e0a7426f931287d7423c7d490b31e66428c14e8f3a811f40947818f7b01ee408c80f83eb0b12031c04794c1091e40725adc0891a292c163b580a930de351c2ff8bb9226e2d1a547c29913e929c6229885894b7196c4eac5092b5d18f6ab984930c791a56a228694932b46bc8d9877086b354a4245435786b20d5c040434b9a3a2c6a04ec0c704020d2c04e49939b3656ba48ac7a92a4e1804415cc090d8e302a3d4cbe30d8e2f9235ace091d1e1ad4ad5434b922a0d2c10287a913aa22c445a882b1b164fcc05e8dd4813b08041a582050f52027445a4975a6aa30e4b3d409d922a02749f98f2e86970814459888d116e043c9eb80091b820d2a34ece411bba3c2c26f869c92430934a06491f806a264a2afc04f2ad213442af48c998362c8c5df82f31735211ea1b8772908b1c9c3968b248ae308c42b8483d81ce4b0235ad0490a2e3822354c845108d1a865a5860916a902ce9cc8995016519060d881ad1ce1128612386a8885b29c4b6243a19f1a415c0e18e9086630cc4833432f885a0cba063c3a1018d0fae1f584df203d10b635a96af1f510fae811901f1d023c0c52e8f7a807b00f452d913e86830d04b5a43e9b07640e216ac7b308565ae205dd1050d421c8a01ec64105aa00f2030c0d701b6376201ec76b18aa19341f4876b14b62d6c3e784f519c21964bb584590fea1b146b185292ace185c406852107d60c3c4338975160a0004a2f8aa5107a042401e83fb27ca10ec0c681890e4a150c0418a0b2802034cc1586ab040224544ef8bb1306a2a9c216987118e234c446484a3094221b40308883124202ec2628ed49193302494f8bc0885b3474638409ba14e026c28b8e1e87d719641f48a5b16b61f3c27a976b1ac615842949567085a3844464848311e20ed425b876b06ce0faa216cd63085a000422b883dac322a3a216cd6307d2296c5ad87cf2ed620f4406842d0ed6147455287470e450fa63268d6319c21f3c5ad8a5b0cb25dac92686eb0bb213d468b83e9000203c448f4d178ed6282c0788d1699c334ec67086590ed6296c3e787f91ac65de42b08b5b0a52559c406818d00022a946d480772af619348449107076a25d41f5c3eb08fa1a6a1f5c8c707d6544c79b4d638c9a296c6a4d64d049d34ee3b596191b5134c676881a91fa52c160838b049a3b2c843008b229a2f10940ce4b05800223820c1c183070e00c2574caf1160a18445744cf792ca1fe2673c077081d338652d87cf2ed5333e5fc860317dd332e66590b68743037c1d04ccba0fa1ab48564cc590f20e2c116833c99830aa496a4c7196ca2f8c5db926b16352d8669d8bf917d218146074b5b8c822d6a580cf370ade429a4ddc9bb15e62c04572411182222d8473e81a91eed26ee4dd8ae71376181c5754c61b05e42da5adcb5b0ed631568a18da89887)) (q (ReplayFast.packedGroup 6 0x1f9c0a9959a834306940d08fc48fd7068c3f54c5f81aa2d6ca4695569583203c2848ac10ddd2a561dc8a9498bb08fc1174bd3957a2b8421f8ac6972339ec7284acb8cca36da0d4cec51f8a06a481f44a18e86128226bc4d717a62b2c2358b9098b33d242b4856b1e8d311e25e84bb00fe54fa621d6a721d92f5e7f481b71f112f3e01c9312976742bc33290229763528c8829656970304fc1024b0b88c64592583d7bf2b5d28ae5838a2a959b2b345854b438ed244ca276c4ed30412c2e5d08bd716152b365d0845f15992cbe1c187d51a112b362358acc960f197c330903c960b03b45764af98f6e1ed43dc8b80893b13bc274849c95cb18343078ae495e71eb43d787a70f4235ac002868518262fc42528be08b231eb43d787a70f4235ac2c84af19b7619946974aef8e9a5e142f54aeb8cfe20241ba969f22252b7630f98929573061c57c4aa39a8a251a54fc8091a852a6e5f5860517f52a663008a878c162fba542cb2114e7180458d4a678c022faa529cad714a318045684a2ba07e19948794a0b977a27ae3008bb693bf60ac505496586f2101499f87d52f0102b64b289df01591d163058bea815b207c3a280ad13cb52fc0ce49dfafc225924e4cbb90c162eda4dfd11910c644ea4b5c1732dfd2596127943b156508f6206823c90831e8c3fb475990821d62433c77710cd253e15f8030928b153c52d85f691b32bac3058af29087203c8fc47158e2a210a3f5c0d70fd5219e3bf80ed1451210e82b866521f9210632f866120691d6681b866521c91c5632f866120a51c2e60c8bbf087e2db22cbc7770b2d1bbe39f91d68ba3174448246579336174692385cfaf4e444a2cbc77f0e4516465978cce88ab4e641b0c75b0a61030600284e309b636c204dc7d301821eb41b098630c8e026a1beca67153612945294361818232cc04dc00b0b92026c060980717ee001434283610b92026c0059807128a2fda1b0cc7f094a311a04dc0c10e32026c32391ba846f18445f0422ba44257fa060c0c1046e1e24115435784f600c2115c0c10456288438542378016305c115c22b089e08da195c84910cd0b5623a8366846f0d844a78361046e212406087d30b9e11541b38767253621042c88597249a0caa11bc37d06c2203406085d10fa6173c16a85550c9229cc8dd976f046e1c542868357290632a424142d58b92002c16a437d86c2002c2e489c917ed0d861be980706c10dfe23288d886c30d841bf91230b92333c2e4860d08762c1c5798c5d08362f421bfc5c9224662821b0c37d01820dfc1b0435f86ba0d7c04043618b9e17441b08a9886ff0df42e785d101822cbc1b0c7d30c9628ac11b836106c602021bed12306fa002c616843b137e30321bec5c900162fdcbb18964846f15544f28456818325ac4a780c10016305a060c0c1089e25ac4a780c112d61724005823705ab2cbc5fb42378fa615543248237108503064b58d1f12d620342e885c90fa6002c32b9123165e2fdc3ac884f24ba47ec06085910b361e2c3779443197e0b541be81110c062bba1bec11115e503068fd859713d616443ac884f2b3e1f4c92e880d0ba21724386870f0e7e5ca422b849d28aa45e424183a306fe0df494487f924da00c465880c10679195e4b585c90016195c8fd89df17ed279665691ba93bf25ac00589c98cae47ec3068c2a92d7448c4b589c9089e17245f785c915522fe24e4c96b089e277a4b5c9e512d6172421d89c914a22a7c39e885323362a145e78c5915e22a1c62f4a85950a1cf4429919b08762b4c5dc8a8717e92a7e2e48a99179e316420d8af0953317245f785c90c062fe2543c7511d0d2a1639e885323362b5c5de8c0b0c46119467889972232114c22a8b6b14e3513c5904a5192d6601c4ef4a4b88ca2f1a50ec8050f864b1c90949e592d6601c2e497631865277e5978c190c0e301a4e4c96b300e306c2e48bfb0c1a30ba4b5d1230b92002c4b58bf6937f2f1420d8ade92d7002c60b8965801625162ff8c0c927330ac5fb860d182d245688d8cfc80db1ccc03648e1a48e444a46cd19719e10cae22a836710160cac8f487f9055a33da195c32b06461b0a005c76b001613d4a00470b8fa6174403843cb8e160f2a3cccd1b0f32474a263c48f09b6131a464cd511fad1cbe5638abd15c62b747c88ab88adb1cbc49c8dbf035a15b2463c971139a2272320d87f14ed0e861d086411fc1221e3d78aa290f3035c4df48358e9a2a623ebc7b114a110a60a284288cd7398c74241838cd62a120bfc17f03051aa693d86a88e5f057c4a242cf8e5e0b3a3e4c73d19f1048609f81208f0b1cb446c4775834a082238ec13d2841047e09e811e8e270514713428b851658fa368c2a91a6d1b3633987848d6b1bac490469d809232f22abc5070aad16d63a793188a231ce4288407189ea01c22c9c655308512062288c7a8853036cb0944278fba327a1f6c80f19250fae3ee8c9c87cb427c7fa81bf21690f2e7528e5f036e39d21b4c3b513e90d3ebaa83691cbe06ac740428388ca0a0a005d123001502761f2909e8017002c04dc5c91865002e3e985c9013a1fcc926912710321d14386870730fe202c3fa85d10b9e002c3b594410a8252fc03b80e7069e1ecc67b8c4322d20f2c2b9809a869f16442c99430867f198456c43258cc256ca142c08118e6353a04ec09d0457) (q (ReplayFast.packedGroup 6 0x53b439788691932538cac2436d95ea196c56541fb8dda07ec1a1ca4914ed0c1e3328db885eb02445788709103207ee37680050d0a0df453b410b832e042c57887f10dda001424f86850d160bd497786d103f6342cadf8bf283f71bb4002849f0d0a004c3328da519ba34446dc8d410ade03e455a868f03f50bd6085920f0b2107ee53497da821702440cb8195060e1c24c3f885325de59643d082f5021625cc3d087110f5a1c6c3d38cbb03f6101c1b7833c860f483c134c6ed1865042e668800481671bb4002868506fa32cc384818f103e30ca048c0911aae2a34155806919b21e843fd885501661c6c3d787091a9e32dc0858baf09820672085c0911aae2a3415282890cba022ca6b8cef06a233cc497409181661c4438d8d0510ae024407982ad06da042c1e08ab10d3a0d0a085c0910cba02cc6cc8d0510aa19b43f88857055a03cc1b6977902160674c4682d10e32022ca6b83511af603046408269060e345a134c0050072498443495eb22b635046ad96411b71042e15687af0d0a1a2c5d7818f2706535c1d88d6d06a203046408ca91361024668287f110aa3664002849f0166197434286870d1602440ce810b04d2103420284510752529c43a9261189a001401c808b29ae0d446bd80c118ed09a638d870929721302048cd050fe219b442a8d99016619740028039093e1e843d687a70d0a1a1c3458baf0116535c1a88d7b0182320404882a91366548c1c694a71ae221a4af5888d19ba298c67d40918166063c32e80908217346c6d540c9800a1a145268a5f094a29ea059c7a101661fec3d687190cda17f442a8005093e462c5b040b3832a1974002849f0f421c4438d80ed1a0a215c42887f1032e0bd4059804f06a21494274857f29ae2c5400d8ab105120cf4064810b156a13846dc410b9b32369c6938cc92a76340a059cd050f42065c32e866d10a203b43d687110e321ebc34386890b5609a400f810b02a62e142998407193a16cc059844d019109a638c871104d214c2682c7a10d0a1a1c3fb94bb0a6e4aea679cd05000926c60458005093e363c66a8d3919e6316414b89b09adb1ebc65a92af00ce4582048c0910e361c241828aed00ca5c6465a80f51ada1ebc1d8871b0e120c143cf4d6d800a363492c8cd499af27cc4ec843f147924be6cc80050072481c63b892f1a4e342c92a4cd19ada4454668436f879a0dba064ccd7019136b62b492549b57112465b806900ce103a68dc7a10f5e32dc2128f9299af121468d8cd69b4f004c0c7800500721c6c3d7844d08724e6424594ed033e52a26ccd5092a311cbe34382670e5d342e002849f299d335e0028d9919ae53946854da38cf21fdc89c87fa99df01140218cee999f01ac03285408e3b4dd438e42878e1e08a41434b3b959e15da1f0c489090e0f84a394af7999e2cea4ebc6a50606275c8d1825692db25b457b8f7a8b2f14742cb4027804e007401282c319411de63bc82e49b3f3b1c6f290409b371aec1d24d0589b613846d64253a3564b0c129802f0969338692692cc97a3002c01e4315862a366a4a4c0d91a091c4e3e985cd0ff51b763e9881b01361fea143c27f0dba0a1a35cc6b931b10c5618a8d9e8d270afc11744038e26100a0bfc17f17690c060a0869285db0bb418087228d270ee434942f585ea25245e897ee8807100c67081431dc52d66b4c86df8dbe2d626cfc3191d35367687285851f79366e83c8ea29acb01dc6b24d8982a2509a583c15b0bbd1f26274961c85bf08cc39982de8eaf214c3ab87c8830f061c5834d8588c608acbe24d739ae630ba6bfd86f1819325e2388c969af316042c48fba8d2b1c9c34a4d4d8dd212cc35d43618092013c1b04aef8d8e3532476c54915dd1c7e38f8b448ea70d1c5a3471f97d611a45c943c58d021d4c381420b84c211a43a8868106e61f14105871f2aea23b42c483c489a31f344d543578fbe5c14ab484d106ad35ce5aa84691745082e3aa846906e64c741054d6b8e6a2c6a642c1871862321250ecacf28f51b863408a1c84df1f44370826f2ad109d63e886e104e909ce13986e12d3133fe0a99426917b1f7c45e8cfe9acf117c5cc4d63a1c2437c2c18fb89aa31d84b4c4d458c2e116464bc18703fa325a6a1d0e71f7e160c87446fb86ea1bea69dc7b91db9322e3e8945692eb322c4ba4d378f9a0ddc8ab49738152305a48ac463122a25ca698ccfd1a3b446c58546918cfe1eec3484c398f6230e268bc71106a214c213ac2752ad134565df8c1b08c62d32680c7a50ff108ee11d909488b7116c86c4a59b02244947a941a194b2068481f4cf9837e3f9c0e28f6c9767197c5d94cf781aa571a673c1a32b55338638984031e19333e147829920f93316a3d8381187330e421c4c4b989617ea65ec07d28810f9e15483e69977491403e8ce70a8132c6154825297a30abc3fe4bcb9796183c5e84ca998062eec21f8b6891e34bf44788abe84774a0c836823b1c591b9637386e50101327e27792de993b012c0a98b15026d2f5e56293d894db03c48aa4a5983422f5a524ca4914da29243058a5899271d6cace94c898ff1f54a2944f389e62e32524c60d0c1e2922572c14302923baa3c0c8170f02216246ccae511b131f62328bb698f71e249b441a183420b4c7ba81b31ee110a60d88428837f06e40df8f8098f303e4af796e098e3) (ReplayFast.packedGroup 6 0x3434977843b08a62f8c4228b1b16ca19fc3dd88728f0b1f543c28be10a7e215468692ef08a62f8c58d806d16c91e163e2861f304226644cb89252232478c08b92ef12ca2c6c229878492cb4bbcb018b1b12ca1e16a278b648b6b1f545ee87c51042113c4c2972f23c25f8429f8b4515ea2b44236934b1336252c5f38b4525de207cb018b1b108a1c1c3c28d13056e16d43d44357ae0a013c1ab435986b210d24c2c9850e1e46c24bfcbb129460a9cba748dd8c46119421f88dd0dee26244cb911692fb11c46b4494f8fa624de2a68530925f153c39148f38e6e20523efc7df2ad123b6118930285870b0c4a74143828603dc4b8856b2781236639b8d6a918318ac7e248bb8c5218ac5fe433b88ba2f220dfd2df1a1106860d0833b037d119e2a48466910f05c4b7848759ace2ef2106c20d2e1d214e31f897f0f621f84097847b2f3e214a434c4631695219e0a294a890a72cfc13b83f09087033c0af845903f120de2368b4a82471b1c09147e988da2d12233c7cd08cd1f5e8d7974b16a5163649b87cf0b191ece3628a6a8f5f358c6bc8d9c804f04645d14005800a009a2cbc0050b2d1de6002877885db001417647ad800a36223d3c00519fd1e860028a1c8f370014662478d800a2b021edc00507b51e2e0028c708f07001463f44cb800a132a3a5c00514091cbe00288428ddf00143774723800a514a38dc00529391c660028866808300140204713800a566a198c00506610b9600282e48177001405d42b3800a0aca388c005106d0b8e00282e28e13001451445a7800a169a376c005279115e600285788dbb0014c2f46cd800a587a351c00526f91a76002879a8d1f0014bfa468b800a328204fc005013d1a2600296d28d0f0014b304095800a0252084c00502111a16002954c87a300141e84677800a5092334c00528a91906002947a8bfb0014a1745b3800a50d21fdc00507f516ae002897c8b2300148b8455f800a1c8a298c0050f65130639497b488cf1a04479846687632d2c2348b9886fb00a4017850d130d0dbe235949286db1ee43da8b7a80c7018cb36436197225aca1a8c3511efe06c40d68e6a86a34bec82843438c222f9a169c46b174506fe0d081bf19f20b4c7b8433b836633e219bc00507b6121a185c33709110c2631288ec860f1d546c242f58b6e2eca143cc4b131509ce3de8aea818304fc0604269aff60a1a12cc1ab0db906fe0d381be84ab1884986420d8e7e221a0fdc7a30fad06ae42a8712821719d4a2140f38ec609ca075c7cd1175032631a86a28187204469040c183560832059c7650e95026e14c89e08117037c547403991b22ba200dc7a50abd005639b878c802703dc92b400d81e613d463540058e321eb4384800d0026001400a86770036207c51295f312ed005638c801300ca01ac002800d0cea00542a083610036060c0cd4015800a003433a87091032004c0c58aa50029006e0028013001a024433a8aa51555005690780c2800b1eb4002849f0aea005401c801300ca01ac2a08853003500e60098005093e1eb438485751032005400dc0050d0a026a00ac00d0f5a001424f8575002626e4027804b0cde32040644013816600e436680b300721fbc00a801b001a19d4384881f0f5e0eb45528cb5000a1c6c342870901160c14669879f0026535466a4039802a32d400d800d0166056407884f501021c2440f87a10e361ebc03887f9055600e200dc00d0166056407884f501020054384881f0e361fcc11e8801003502ce05980150e12207c6598268816700343d0866f1b45006e1548cb50035022e002849f0f421eb43d386850d1609644d98309015e633c0c58ac90fd22a940958db280730eac00dc30501150056006801502b2024433a84f50215005600687a1002a1ff494581570cf251040c88c830f421c6438d868b24de2b243f48bd51aa6075c68b4015801a03c43d084f7226a1fec3c186790a81004e0028d390d1e363a006c00d002a1b34009401580261e8400a8cd90ff1005605980130f5e1a14345801507624e0c0ce4015802602cc6448aa500264e940598709001a1fcc40d82ad0fea056c00287a10d0a0c2c0758cab1af6030427a801500e232fc00d92611a5e00e404dca4906f900e632e8667074200e2045c79f1b25004e552800d0026022c0598709103e2aca045c7190f5a174c42a86690135004e0598709001a1c4427a80130f16279400687a100261fe40ad870901661c6438d85cd0cce065c0ce8b05060a345c1548cbe802702cc00680050f5e1a143fa83ad29a6334c0098b6e8073022c00280392952051409f8cc6816707ec00680b301222a94555825510a629da12ac00d012202cc55291432a9607ee006809101662a94555864082172a942ef40b3801a19cc00687091032174c33387190f5a026e2fa8b608123173404d40138ac21e843d687af04aa33946c198b111810036048800d1aae1a1c342878313bd00360028d9902160bd43f880131a4e33246858d2d09c202cc5d78ab10d3a323c68c8caf29da0a4406a800c8167001469384e129ae33ac1a88f731a49004e17a810b1b320244009819d0e1202446cc810b05ea004c40f86ed068602ca009c0130fe2001401c849f0e221c6c384843b031e07ec977980710925de46679659236232cc6418af3060e2ad469a836d29ae0f04558869d0676)))) (q (q (ReplayFast.packedGroup 6 0x41f42f190650dd6244c75742cf8ad6197444a89332c722234459890d1122230c43d82cf00b2036c06a85bf204e3abc3378525216a160485642cfa16e13dc05180131f5a1974449902702a219bc0788c750d3e2e3485a82ab1fea41f42f19065063e53fc30a83972a66145c16c82ce9127016c103469f89ee05440788c75171a0aac83e9065072e4e140c6844a8d3715fc34f420981b6035c70f93991d5d004e104866f216a19d4858858300263cdc0a181c30d35004e33790b50cea42c432e90ad09ba3cdc2c1856b00250826813805b0412199c8588521215a3cdc2c281428413409c85a85071d5e1cec32e820911923cda39dc5890a391bbe11c90b68a0f04fc15788b1112e035c02d8f372b6e25c42b0850716011b9e17681968d37149475741ffa162016c79b869b1d5e035c0ff469b83ce077c85a85df9f5a160c0a141ffa16205c42ef8f370ad6063c84b816f0cca016c0ff958d1eb23eb41c6839b03c6419433d916f10361c2a2efd0b10cca053402d8e1f01b6081c4588d8b0bbe568475745df916a371c0ef8fad1a56147629290ac8413016c10444f3827e016c79b84f3216a1984adb82070ac22c0445888971fae141e2c495b9215913ce27a805b0cce47c4264c8b11166225c446897127964f5a1fcc5610bbd0f7e06b83cf997e3aba02dc1ff00b61a6c7d681ad13c10a0629790ac80b7067c140805b216a06c40d381b31d5e3fd484f81ff012e0404af68f37216242d4331804b079e0f7c33d856b16da2fc4a1d88f087bf063c70f80db0ad6338a1e7cf372126040485890b50cc607fc1c99097084a0ffc33d856b28762fc202dc2812162199414090b1079e16948568f37006a0a2c26e804704d2016c63b428b81ae0a2a02dc281079e15fc79b90b10ad6016a1e7c529050242c4262819f079e04cc0a98f3702720f7475780d7035e427c1ef8af70cca0fe2262c4dd088b148485643f9806a09a463b43cf82020f3a140c2812ace0f3e7fa81a3051714a475742818502427c1458155033e42d40d881a71d5e3fd408091c926c2508c1ef83f91c3e036c1e743f9aa0e448c237980a879f3cdc57b90b52126387c01a90ad008e09a4330820f18ee22cc1e784df09b6419485b93db214d0a2e140909f033e4e341e0859b1fea069c85a4281834a06cc7fa9567216909a60a28f36846b198485a40ab9aea03b4277873b2f2208d428f851d0a0e5a5c85a95610ac24fb40c781910156198481342359aea03b4277873b05a21a1c17682b30dde425c83282bf051612f426484b70ac242b4246823500f604ec79b839b022a222c44888931232230c47e950b20fa09a414083b50d56131402f84dd2162056c1fc9092846b13bc25b8023097a158484b8d7501da1cecbc882d12c5613cc4f6828920fa424c10f8391046a230c44889f8851735d407684ef0e761bbc15f82b320ca0bb484b86870a6e5e44168868d2eee453437398d920fa0a2c461889113f6482c02584451f5927ee6ba80ed09de1cec09d8d750566419417690971e6e0e6c08a856115651cee384873b2c8d27961588ac2855f198443c4239855e0ac484982ab20ca0a9483e8239214e145c70f86eb1186224479b8b012c651bae9cc82d1043e50ac79b423980fe1bac11c868d097a158415782b12126052c1559065054a41f410f8f370dd658cca15888d05a222cc9cc8e1f01b6279410746eb855e0ac484982ab20ca01fc37588c3112212f42b089f9ac663cda11cc2af0562424c1559065054a41f410f828913f208e24f2c66113c314a485a40b583fe0abc15590650562424c0a5856102be02d47578ff501123cdc05583970c0231e24efc39326ed26e61c48175257126ce4d9970716d519164288644936726cc5b9860916c926ce42a89b30ba60854321867a93675c1c5b38b6b0c0a2d922e2c17d13250cee2e2846b067516fe2b585be9363016410349878826330a08dc0ff077e046a4a1c1c1077e250caaf49658eca5a94c2397d4926b19dc92748738b9a00f2429c0f70ade043a38ec71d12e11ece025927c8f0b19dc09c46d7a572443488746918fa61a722dac6d7153a528caf343efac060fbc59241f583f207d4097848489a3173410a8852877b2f742da8b93300e2f9c3a683bd17b64bbc58d84d117c6293cb018bb708765e32268d80717ce00045b292ef163627ec4ff87c5100a1a445f0861f23fe26648cb84d1176e1524361c98517bd1a46c038be700022d949778b1b0a7e21542e9844f176e117c4d043bd972615141de8be10a7e3434977843b089e2f8c58d8691176d0ef62a28b93300e2f9c3a687c5100a187c8ff85b9133626644ae921d124a2b448f1858b097e1e145b284530f662f8c33f87bb22ae0dc41bb83bd176e24d40b896f5256e2f94a0e87170fa260fc36147b3900a1f142a2861f300e2f9c8ff8999124a162c25f87852fba2d923c2cb930f7e26ac9b88be325a22f922dacbdd0b6a1e14c038be68f0b2edc3ea878517b64bbc0008b1b16ca10f41ba887317c221542e98d0d302a1fdc5f183f30f6521ce0008b6506ea4bbc58d843d05721d344fd89ff0f8a187c8ff89151336265c8cb8b4522322f8c20e960502be2f9434097ab09f656bc2f28bde8f0b2edc3ea87c5100a15143c2846318fa2d14568887317c2187c8ff8999124a17fc2c58bdf097e29f2439c53f10aa) (q (ReplayFast.packedGroup 6 0x21c19041e7802642b4019902701563fd402a8fad01fe047444e888503b63abc06a9556823b01547d68141033e2a5408e909f0b1202d60ee90b48067079c70f80db006602ac009814b1fea42b4144807b00ee01a403f819f001e07dc757854119ce4e549d68883214e4fcc85b80b50dca51720fbc1e71c3e036c0558ff5010e004c0a590ad04123eb419081f7216a07c484f420983ce387c06d80330156004c0a58ff5215a011c144819f03da42d4330931329c2137c37741e7801e079c1048eaf1a924e62104d0ad01ae021485384db0026052c0238289033e2f3a0f3d7650157004c1f990ad03ce3eb40a080ab1f5a067c0c581cd039e074470f8eaf011e42d42c48a2e83cf078c0ef800f02e6093cad3881882cb0c9c79b4121810a429a055d0271f5a004c1f98289033e02ac85a81e703d23abc04780d713e902ae81381ff002605040cf86610b1202ac75781e5213e2c4c09040ab80f601fc00782af09923cda04eceaf0112004c7d68141072d00de7fa808702c9004e8498013010a0274813807700fe067c007854105520ac4630803700ee42dc144876b0eb6531c576820927323fd475793951106243c36a4085801e53043ad80aa806f42dc00784e309be429c85694c10926324a009d093013a409c1549065006e01dc03f807b158a41f402282b1216e387c0428013043e42d40f481f11fea3abc13184df0889098e06d828910c2362c435421fa12602748138e1f01b60aa4832803700ee01fc03d8ac520fa011415890b70512067c13190b1032a021404e90271c3e036c03d81e109e63eb2042c09d204e387c1549065006e01dc03f807b158a41f410f82b1216e0a240cf909f010a3abc1cd826904c90e6e26f851c84cb036c83e80452625098e0a684e50cc652a2042c0db20fa011485b80850636557c44188cb285a09941da83bf0d56332c7d6801921620534881409d80ee01fc03d8ac520fa0aa40cf8263039a062c0e7818d1d5e387c225809c84c70df402a8fad00ee01fc03d8ac520fa067c7fa839b03223cdc70f813d010e0f9485a82630bc63abc0b381d9114e427c44d811a87cb01547d681db03ba3abc84f80d512850e6e7fa80551f5a0aa4832807700fe01ec562907d033e425c79b839b26ee298c1df888b213e228c0ee81d9216a3abc2f18b5a872f0c8485a437d80aa3eb407b8f3682933cdc26c84f509de13a485890a72fe642b40a4848f0b02130c18fd3bf123508e61c9909682cb3fd485a83e52bbd01560a8800f00aa0754a204055801e1e4c7578f3702a2427c11c831f033e072c0eb8ff5216a03e40448263212e104c0b288a71152223c4428a81212602249ca80bf00aa0c6cb70907d071a56a21b5c1512881098e7fa808901f2067c0c88e1f01aa178c0b388a9110a1bc211cc151001e08e40e594408473427c025800f1fea06ec131823907020b2c21c8721059a0c7c0eb836b225e093a18fc1510517003ca20426382a2003ca20909f0096003c0eb812f216a561c1318bff18361894bb28c0684c7098c60286192dfe3042131c61b0c3e118c5fe8b4906fa217211cc00f158e2efc0eb812f216a561c5dd861f179106263078ccc802709a4813400f801e004c8138f370292098a009c269001f004c7d6865d001e42c40aa828b204e016c11c8ff52ace42d404b8eaf01ae21e445888b31b1622340c481e1213e0c7c47d80bd2b4202e418d8e1f001241f40c783d31e6e425ca8b9092863f004c7d682391fea06240f0909f0516409c0b8800f2162559c85a865d00b6025c7578879116225046c580d70afe04bc05e982d0c6106260098fad001e42c411c8ff52ace42d414590270cba016c04b8eaf10f222c44a08d8b123222dc06b810102aa4d84a11857f0b8e42b44e695a114fe18b426f8e1f214e178485b818f1376589440d40978202077c28f883d012e562ca9b86330312171cb9789ba84730a2c813805b00263eb400790b10cba057c33390b50bc60b3c757823903d6427cb6e80cf063e224c45888a3128205a4434862e863f409c06d8e1f00263eb40f5909f02be35d4b6e851f0a56082491682ed212e104c5de4239801e42c40098fad02aa1974145902700b6199c85a82cf1d5e32fc14485e302be35d428f96dd0a4a14ac4d389a915ce42b411c90b709be52a406d82090dce387a167c0d727ea21e2145c00f04c719d4858400f9e6e16dc0098fad0cba15ac1678153001e409c33d805b05161314a978d5501f21a6a007c2cf0ad616dc0098fad0096197433790b5227242dc272831f0afe54ec2df8ff5126224ac08083c10396233c44692bd14c2427c1da907d0522043c0078263285a0c3c41e8eae863f42dc27280f100263eb432e8c491fea4e3c07c85e32a76222c2c088a3215a13a418f819f03a6059c0448eae863f054ca438137005a0f5c5eb42cf8ad6424c167938f1fea0c7c08a8393031a425a18fc56b0b6e1974813867b0516131444982d9b0b222d2167c5b70cba223445982cf204e19ec1458892859f424c1678e1f0ad6197444a89332c7242dc44888c300263eb40a880e905b213dc63a8b8d05120aac83e9065008a0e5ca99952d270a1a3485382d12c8d0b6684982cf1c3e004c7d6856b0cba22544999639216e2244461888b114601642df857f18923fd407c80e900263eb40a884f70cde31d45c690b50556) (ReplayFast.packedGroup 6 0xc2202ac1c1129100e608092f680270114958400f8072409c02a8fad00c2003c7fa81b9216a14a43bd400f8072409c02a8fad00c201ec85a81c31d5e038c79b800f002602142b5972d2161021601c902700aa3eb4030807b216a070c7578f3701ee003c0e2909f1512424c53a833320fa0eec0a0810f1116225c39d811e80f700e48138f3700f6148485680551f5a004c08590b109ba16142b585c080f700e41be902680c300e481380551f5a018485880870b0a42b4042807a810f3cdc01c902700c242c402a81431f59021679b8061216200e481380550bbd018601c902702b2004c145405b81d25cb202bc19b01d2455201cc0612162021470f80db010e3fd4134805b00ae198485a95671f5a3cdc01c85612b3100e602b8661216a14a475780851c3e016cad580851c3e0184858805b0026003c28b8039214e4934b9440858026021402d800f0a520cfc85a40859e6e3abc06b826900b6023c85a82af0cc222c46c580b9001254bc0428b00811f021c7fa8f3700c242c4ab38fad1d5e035c134805b010a429cac98852810f021c2b080612162023c92697291601023e04385610026016c0078038810f021c06b8eaf02be016c009800f0a3e14a485a85f90649021e02d816480c3016c009800f0cca2b6202fc8892729015e007805b00262b6201bc8a1112e24cc45889b10b85004e01b90270026015c0ff8ff480af01847578037204e017c70f80db002642c402b8fad027e067c07f8525215a21f4aa2405f810e017c4508933002642c401b902700ae3eb409f8085214e138433285c280bf015c7d6819f00bd021e02b8fad002642c40308eaf0b06161414090b48027021c01b902700ae3eb409f80611d5e004c0cf8cbf02b63cdc849808f213e005c44c8897111a22c4c3c8e1f010a214c853408f80c23abc01b902703e208d2043c0571f5a01847578013033e32fc0ad8f372126021c00b909f0a4a25c40f890ad0b1242d2043c0571f5a3cdc07b9093006e409c44c8897111a22c4a8b9097010e036c70f8085031e3fd458093c2810f015c7d680f700c23abc01b90270182501c84f81e51fe9015e79b80611d5e07b485a81eb213e077c7fa8037204e021c02b808f2162198c3ba408f806e409c009815507bd015e043803700ae409a043c0611d5e077c7fa88b3111a021c9c790b0810f0184757801302aa32fa030c037204e02747fa806103c23eb40f485072169018601b9027013a3fd4030808f1f5a078c85a8f37010e22cc0519097111a22c46c5814502aa427c0b8800f033a19840558009021a0e3494e870a8157018401b902701ae004c0cf955f20fa13d407681f28147063c70f86610851023e01b9027033e04fc06b82051162225c08b806100263cdc07b981d2a2a0e341da9071011d018604e8ff5006e018204ecf37006e409c0a287ea810f00dc81380d700af067c8f84037833e01547d68037216a077484f805720fa0efc04388831136545479b4087833e00dc85a81db03a23fd40ee909f00ae41f4757831b011202fa02bc0572162013400984f50421015e02b80551f5a1614856803700f7148485a4057806e42d40ee909f03b63abc0438057009a01ea02bc0570026084202bc19f00aa3eb401b90b503a23fd407f8057216205ac44e891d09de13a48538a7f2159021e01b86552169015e01b90b503ba427c0ed8eaf0026056427a80f1010207cc83e8339063619544e94037802600dc8588159079e00dc85880551f5a004c02b8589215a013c275821080af00dc85884f50026084402a8fad033e013c8568057113a017e4b88f3680af221448e95a114fe048470f403780aa3eb42c18037033e3fd407f816b013a226201bc0551f5a160c0cf81cd1d5e00dc02b805f010e055c79b909315ee25c452e829d154e227485690b7044622146c386b8806f01547d68583006e424c0ab8087839e427c0e68eaf00aa3eb42c185b70c2e004c79b80f701e2052404081f30f6601ee83e83390636274a01bc1cf213e01547d6819f0601004e009805500f5004e01b8ff5002601860ff902680670e3438e4013806e3fd4019801307e6067c007817302da018470f818f1e6e425c1c980ab1f5a07840f1859d0b464c9485a934315f901ee7d680371fea004c1f9819f039e06340478f3713be425a030c0a300c201ec7d64061806e3fd40b6803300260a240cf805503be168c813806106d101ee01b8ff500260a240cf811700f6073c1be808680f701ec81380db09e502ae1f9807b00ee01a403f800f1e6e02ac6d9857f012208e469e40ab8b9218f452c86df0ff10276446938f1e6d021e7d6814107e6427c04795ad152900de01b8525006500de01b90270026052c75787eb204d00de009819f00aa0df47d680871d5e076c0ec909f152a226444688a5006e387c0c8909715023cda01bc37d02be00da043c01300aa3eb40a083f30112021c70f809d216a07740478cf6813b01547d685e318bd021e02a8fad02820fcc0cf8191212e3cdc1c9937718f2023c2f180b48067004c85680ab1fea00cc81380551f5a03fc08e8899114a021c70f809d03b60774757909f011206444c39096813b067c85680ab1fea00cc813801300aa3eb407f811d010e387c44c88a5216a178c04e81d9213e06440b48413212d021e00990ad0066409c0558ff500aa3eb40a081e7216a))) (q (ReplayFast.packedGroup 6 0x48b2093c4d50c760f3c09385ac879f18ec062c4d501890f163aa982282b710f448a401d803a056a002c01d000901ee00e807a873700742684397803a17121c9c01d12f90b0e00e82c2841b0074106400d803a00321bec01d22690da600e8b3a86cb00745ac417f803a05fa1afc01d19090cfe00e87a0867b007461c4327803a1e6a143c01d050d0c9600e8ab8847b007411e431b803a0d7a186c01d13250a1600e82848603007455f42f5803a25d216bc01d06c90ad600e8d68855f0074480428b803a2e12061c01d01850a0600e8d5884fb007452a4279803a09e2138c01d14c901c600e807084d300744f64265803a32b2131c01d04e1096600e8ca484a300741284239803a328a11ac01d0d15087e00e8c94830300740c04213803a0fb2108c01d1921082600e8c8c840b007464341ff803a14f20fec01d090107de00e88be83e7007418641f1803a318a0f5c01d18b507a600e8c4e83cf007461d4111803a30da064c01d1861025600e8bb48103007459f406b803a2c52034c01d12b1019e00e8800809f0074584404d803a2b3a018c01d0061012e00e80808093291c32d40238e9a211a00fd32703cd007600e801f0046012452081968093013c33c804c8047019c01181f7147900760338023009e007c336866f0c860074024804b022226ea00ec01f003a5934b10819480cf013c00f96dc8047013c29b8023009e007c0358067082228f451a87290e9a07c400089d919ae36bc06489e914221f842e3809480cf28e402785d30046007c035806700d228f44f98a3514221ca43a681f100021f144ec80c903e64ae488787a50702116420791af0ffa51dc4cd40c98f8a492ca4484590c2e18ac0fe89a28047013c2e98855004501965238a5a809f013cc038cce809f07ac51e40218ec2592200fc01f144200840f48a3c80430324032861700d6007c0af882100424bbc4ec89c1009e27cc0be81711472196a027c04f06ea10f415c9137083a2744910899f2426489c516910113d1032600f80c91441019600f8a2100ca0326504860b1401019600f8a2130ca28643008a00803f007c51e80c900ca07fcc328a0883ff007c51e8611140107de50c86071411032650c860914010196333801f147a28043048611143250ec504401f80ce007c03481f70cda19bc03280c883ef21540fb867b031a2e0c40d41f78ce60132032c065089e593459941f388862702035c1f305762912026cb831031008e027804d004601a403588192c1249346708707264221020f9ca4500ca01ac2a0804f009229e4c03897683e31edc3dc8a09000227620f7c44f0a7d07b615b83c483d728840f4c60f140102562a689b680434bbc010802300d6114cbee8095122e4e8a0f3d1cd0cb507960be89b483c71f3c42487fa83b71f3c42487f683a3155440787d31a1104b6ba490e8818b17343ee87612dda4d4c27c91cd054a0744bd08155137a1b6c3f7812d0b9232fc8939431018a155c28585fd013a0fec0ad8031070e164a0e8d353239a0a9422381d10fde1fd42a68cbf2b4e096461941d18b2a41aa093d353239a0a943d9812717090716bb18bba83874e6410987090f92569a0e0c2f5215e198481041b982e244ba0c4c731010d05a632c8169300a021a0b4c65923f5021e15d8169010e24e20b6d851181905a60438c2b0576305cc2886031819059626a895082b731cc298412d89aa4b42043c2bb010e30640968d7702b504b616b8c18810f0aec0b494ad010e0dd41bb816d16b9021e0b481b903120aec0e080870f7207ba043c2bb0cb21f3cb8e87652ff211640e081890e5205946c0965d025a021a0e0cd77156506e615d816c83131ca432c87cf2e3a0aeca568b9b169a11fc5b6816d80022aca0b4c16902ca2f1c301860d179661445de416982ca0aec5df41658cb21d9428a415b97f2182c5f441498f7e5c020a0c1650e160aec0a481650e165c1c3cf814109120af40ad872f1855056e0a4815b02ca1c2cb83814109121164c718bd30f3e203c3a685092242448c5a1854316e632a4610984d0f8a2a7c4cc4165a24605240ad8165185605a4c71874d0cba216403e850917d22dcc1ba879f101e32a4c00899b132e252c88c97b7068a05b42a792232b5e0cb429485272a8e057c5e98cbd152e2c2c2b9925116aa121c1f08531056a0f6419e416d8cba2aca0b4c14917d261440c441658292056c3cf880f16e60dd40b48bd302ca057c284868717d22d5423091652442267c0b681898c162fe20b6c15b08c2614489198e3195205ae3aa984c82cb1e7c39f875b02c905a6327814902e628f43cf80058e7e203c002878c82cb052451e850915fe1e7a0adcbc7029333340a4860f0e150526096843f228a18445dc4141ae0e0524617970717a6292c3cf880f0a1218d48a2912316862fe45f48ca92e7205046104149825a2f4c5e398e306ea2d54b6e912302be32a43e2862b1a610506252862b21dd04b60968b6716e61844666412d96e604745b5854f224206243854121825e2cf208ecb730c12333208bc3770f8e34c2060cc7d17d50256b0184b680e7025403940bfa0363a940d18ff0816b113cb0040ab977e106c60d40a3a5ee4de43ec8676813b24d42cf9306811f172401e4087a1b62052042c76708ee5fe203dc7e1242e09f48808763289a0b2426983eb192a04b49b1406189fe) (q (ReplayFast.packedGroup 6 0x43a40089039008e439c331812d15b204bc75e80d700d2438c2d4857f1b1625049ca80bd0c623ff4187882103c205fc22d4069802240e402390e7029a075c87486630afe12fc26e85c31252246453f84c321ba123427789510969011e008903903ae43a402f8661008d014e376809c808f0024034859d21c6004481c81d721d23654023819f012e3ff41678ebd00a6037c06d90971c5e147c29580cf0e9611541b3405380121674871806900a6011a04bc0090b3a438c0348047002240e40ef8ebd01ae014a023c047002240e40eb90e91b2a2b64ba481b3034e43647fe85b301ca0f04a9b90eb001e42ec1da84df01be463a034c0351e99002600881d70cf6004481c805b0cba15fc0eb90e90b3a171c2e590e300a600e4080953700125d240d9851f107a436431992af07fd002600890391e9a05140aa805b0cba081c04b819d116222cc45b8ebd01da24646c5888d139a02e40258a7f09be002486e90eb021a2a4c134895680a705542ce90e30afe014c02fc011044640e202dc0df01b6035c84b8e2f039a3af2029c19f002240e40eb90e9040e22c445b8d8b128218b42f18ffd03c2077c86c8ebd139a02f426f8319041d00e600881968057004481c81d70cc243a2008c02b0022439c0a881d700723ff40e5917d1e9a062c2b58e2f26022f6c28b90dd09de518a01cc1d7005643a400890e71e9a057c89485e30ad64c045f7402b8022439c0eb90e918923ff40159487020a3d342fb856b0bc615dc5f7402b98923ff400890e703ae43a40cf81d31d7a02247fe8f4d01f24e3c2f195ee802319d401580110256042a008c4f518ea016c01c8ffd0056167c2ce857f02a204c40e981d521b23d3475e8089033e03c427a90e300a6003c18c80d9016e004444184df111e43ac1be82ab2176543c8374053a1c60ab413880530f5601a436090bb21d6421c4ab83b710fd004601a8ebd01120a2402380b900be220c008886d028e42ec15882ad054643ac18a88d1210d016e015812f021500ae0a881d7189200ac0998135271243a40cd80e904b236ccc30935f0faa101c57e87f90556255a015cc491ffa05440eb90e91b2a04147a6805b051e4c1c1bc802b01c6417c3548033a4662bd2015ce2f1d7a06f4ad08e2f1d7a03541ee802b110622040198a27217653fc9ce82d11962112a147cc491ffa016c7178f4d02a236540cf81d302520f7475e80d5272a220c01990bb0fda1eb202dc10518923ff40eb90e900b607540948d5f21b217dc2f18875264a3042019c88f006a03d41f98147006621b426c83f9021d00ce85d828f05320a7414a81b7210e425c875906f00664372107d09703d243aa0ebc20f03ae19bc1b5420fa072083c16c866521cd0b66ab38196854f13ac3fa87ed0f4e0f4c376849927b1083e10782578a42438a107d0391b2a083c0aa95671ffa095c0cf81a52a8227f4a9c90d902060f8c2984257841e559c7fe8f4d01f240e40a7952f0ac25592107d0e709ba40e40a6804704ae053c7a6820f30b63ff415382070a0e22ca153c19f034a4e3486c420f9e9a00d481c90e7029a083cba38c77036f42ec14a81b6841f40e40a682d9041d06de0db906e84af166c87385a521c640e40a786651e9a439c26e9039029a15fc2824223828a3d320e6d3991b2a0b9c17c86848297035c75e8661013714a48744017a176052c1c689570136436400b889711622e048c080d301be38bc84b82f115d9026e187814b0136421c1dd828f27fe22d45c080df01ae425c0728ebc81370c3ca51832305a2026c00741b7a17636541478299053a421c84b82e321d5053e06b85291d79046e0cf81d9039a43647fe83bf023623344e240ef89ba1384871849321b900ce07a8223093e0a9c6ca80ef04e2439c2708f4d2e8e053c85d8157230a279486c90e304ae042433b8ffd1f7e16140db803326c9095e1ea86b6829f09c4873814f07e6138407a8025005a088c24f82a71e9a0c04ba394a304ae0bc43468e2f0a2e4ff425542e9855e5872112c22505d260f228ac65d186901a615380688a1713d433a8f22898f5514a028585098d0f5e24985232812570c11483d68a0f22349c74505925a16fa01cc1cb007112a62548f068a072ffc3158c1a89f3306c236846508d62d345df9367173513ce0008bda89b71554a3f85b10c96169a268d1ad1a8a20a209fd4a9029a04fc90044c988ca005224ec5030a0a216a0f1c6273065070e22696648373154c1c4853082235f84240844f037258041c4941d103e1c3c386811103de078c0cb881f0e0e4bbc40581dd0385078e0cc81d9014200c424e961c811f023c0f144c58ed60d9c00784b78ea62c72247c7270cfe201c27f96772f6d12062408a9917b512060f78bf084575df4232822a888b11144248bc70902183c5df448190a2111223fc577150615f223bc53b04791186302860117e111163b3928d0c9a0aec5de84438c022efa0d1c1a3034a14a476443db8a9a0f6c59e4429a2463012136c26d18b90f1668e83c488271da46a541e78ec24b2a014c029004a02bc0f3440f88ca3682200c32306090f9e1338db515c50a7e14f83e687af146c2af437986f21c4c1eb83ac87f710041258d0687db1f8439143ebaee22d2a1f2c3bd17d50916122933e86631b141ab40e781ce0cc21f0c84925390f7e5c597b687b314d402543cf88e2) (ReplayFast.packedGroup 6 0x22c8a28ad901b22b7c571912315aa60044cb91190a12153c2fd815f01c20dd497780d481c3000455e40d9b00e035e5708ad1011645143078ad881172b4c04580d70e82036433e8ad881b7212492640d781ae2b6406ccad10c162b4a06bcad115a6035c571884d05c1035e5688ad315b612949778ab701ae2b542a287c510aa5f4c55e8273158e261417040d790aa2b445698adb094a4bbc55b97d3157a06ac0f7853f07e62b1c21d894c81ab4bc455b40c5920617a420e40c3890e484424440bd837e12f205dc3cd264102e6a5089d68137026c16080b9017a59ac21b838101aa11e406b92ef042a036417f80c501763404061885881b3026c06a821501ae03a40e18da881af4bbc16080bd086e47b406a8215017a5aa461940d5858202f421b96a925de042c8f68b60818b055c67640bd8316026a05cc0b9013502ee15581f28173062c9bd409badc6026a05bccbf0741028e0b881988137026c05185d325de2d82051d2ef049d026e04d82c12eda4bbc051819d016e1ffc33c8858816f0c0ca3c82c12eda06740788d33074a055c21884370096073c2998cbc81470c0c160976d033a13dc15582e881371f3c04d408d81ee023204fd6b31cf638f40d6836081371a9441f885125de026c04f8ab30b56093a04fc42b0335026eba892ec812f2f74315862515cd022e570861115a102267618fc281071354062963c80ff08546cb407388ae1e7c004407195ae2e6408c8bfc80d3058c241405f88b201b202dc80f09b501664048d3680ab1044920400d80fe0032014c4510051014e04f8072805f00bc0f34047901a028a022c215110d00e615f826c806f20440dc402d860608ea015c80701d50076402820a803302ec12d401785da2a82008c1790061003625995bd0d4d00260048fbf1e9a04f407b800d21ce006400890390296053c8748d432ada06b401b4011801a439c0048fbf002e00640048fbf003a00ac75e80d5036a0044717402b8032016400690e700123efc7a680f70ad600b492b401d801a439c0048fbf02863d3200cc00d21ce3d342b58039001200348738fbf0032438c2c28ebd1e9a011446383e901e203dc09e804310de00ac86e831f14fd006600e800d21ce148400c40458072007400690e71e9a00247df85bb09ba16f487190830a425cea01cc00d21ce0074016c529003100ae2778289036e055c025401d801a439c7a6801d0ad6003487380091f7e3d3407b813d1b2a495c087908309c2139426e80ef1116067c86e90eb21c6502444b8523023e0ed41eb9087077e0eec86c90bb01ce0df41f4401d801a439c0048fbf002f350c2c28256801b00b475e801d001a005c81c805b0cba00247df8f4d01ee04f481782070ac222c444b89710cce43a42c495d50056438a016c01d001a005c81c805b0cba00247df8f4d027a199c87482071162225c4b885890071007600e80178cea003600b81970216005c7fe80091f7e3d3409e800d21b207640ee8ebd21d202242f183212f72438c2bf8044801b13d40788159009600247df8f4d027a00b4006806b158a08f4676800f210e41bc02a811b1d7900b614480091f7e3d3409e90bb092a0ee4ad64017805a4a7400b857f00123efc7a69123186615846919082805b005c2bf80091f7e3d3400e90830ac24a74101401da07200247df83e9035a026a00bd29d003a005c0788182802f3d3481c814f0a5200241f48fbf01ee04f400b85612b29005e81c814f0a5200241f484f5160e42ec0048fbf1e9a03dcc0e8b8112ae005c45888972a2a0ed41dd944b210d007687480091f7e00b48718589003900b6016804589ea0564078850b009618f452c852304ea09bc1b280f3121500b67a680091f7e40e40d68661008a563406b802c808b3d342b0856f005756e486e401da1d23d340048fbf003a40e40d6866121062b6463781730c0e319a00ed0e91e9a00247df850b0ac2420c0cf9865227e2bd200cc65f21d100460c58ffc8013002400881d70cf6002400880ac801300ac00c8009002240e4034801d12d23d348da8ffc80731494871402d8a4a3af200ec02b003200742ed85d717e10076034802b0012004481c8d95003a0f4c3fa806b210e43ac06982a7008a0a448718f4d09be00d4433401d8faa0ed40348011207242ec045909702aa01c200cc0112072075c8748661008e439c04b804721ce004481c805b007200640348f4d028a081c45888b31b16223400e802d092615bc86e402da84601a4004981106ae020c06580b91d79007600890391e9a051407087d509d600246ca802d01ea040c082812927b20434684805300bd006603481550012004481c8d9512d204d400c8f4d1ffa00b40128103020a17f43b087d11aa252946849429003a017e8c489568073438c008903900b6011c8738069012e43ac26f805f0071025e0aa800900d2004481c8d950fea07a42fe90bb001e04d41da808a80d30024008903903ae43a40cf81a72aa23ff201cc04721ce00240089039040e22d40348969007101a60aa801120720ed403487f503d242ec045800e80d343ac7a6803521e2004c85d83d3210d011e2b58f4c8013011c8738011207205342bf81d721d2198c00490dd09c2170c6e388b500d2438c29288791d79002603490e30926004481c804721ce05340eb90e90cc6149475e8009116221e2004c1d70012))))) (q (q (q (ReplayFast.packedGroup 6 0x2efc58c8bc104aa162c9a88b8f097e1b14b82811280a701fc0298bbf30022eea029c74d00fe1194207984d17fd007e03f865b03a61d34005808b0c2e4bbc048818314b6153c3e2817b02ee007c94e881f28761f943f783bd0e0e20a42d5899b1296006c0ee80532efa2bbc1f740538226514200dc01b0d79007e0af92ef00fe10ec2bd849f00922efc551801e80930dd42328418803f2c648898bc08017074c1c6807f0116185c9778a4f00a6002c00f8e1503ba33c44cb911901220764024409197725df458e401f803e02f40489602817b007c2b08741071a01fc977880b0cb6075c6d98509226246ac2938018803f002c0298a4f0e82074c03f808b0c2e4bbc1c680bd2946007c0eb8d5103ba207c678843b132e44640c18d5d177e182c1f2401f871a4bbc05e800b100a014c527874103a601fc04586170fa6007c0ee86810f8633c44cc81df06e20dd43488bbf0bfe2ef20efc7bf25de0e3440591570a8614c41138b87103e1b44b77401fa946322c660801e83bb1d3497781de817b15840e9800b0e9a014c527808b0c2e4bbc8d597270d8a1b640eb80bd03ba077e5e1822b164d07763e987bf100a202c34087c319e226648ab85430d5e0cdc2b285631ea102f63e986e910160dc405e41d78db21b143df81d300161d344028053149e1d0403f808b0c2e4bbc40c881f0fe21f8c21d882f133626644cb921d124a44640c187c51aba15145df8bc30d625b349b891e304ba0dc4b648b8e83072eecbbe8b1e8017014c52781d3071a601c9778b2d17921cb44048375087a0ae4a2789051206235c0eb81d917f6002c0ee91ab0db2060a0eecbfb0f7e23a4596838d04620b741ce8d4707e600fc6148149180a1a445c3980e801701fc1c68a4f03ae07643a0881f10324bbc0e9800b1b6628c43f784f104a507663a0881925de01fc40580650a9e05ec0bb82d728762cbc3f287ef05d646aa0ebc07f183603065338c1080a7293c0e9807f071a030460d8053182217fc0248bfa80a7191c3a0838d03a6293c060808b04ce0cec5d2960518524bbc5968bc9057210f41ba88091016301428484cb0ed2014c109815f02ee107416b890302922fea060c08b04ce11643a0861725de1d3441984652c0a2f0c909899b1296075c40f80c128a25edc36283452356528c19c91230a121a242658769220a1b44109829f2b1625ea0ebc07f011611945df8bbd0c0203020e9c1d3149e074c977838d0116601c5948c2d0c2e2f149ab977d2442267c0eaccf1184a1afc3a4882e83a74bbc0459807165228cc6168c1f0cfe1ef4399823303a62f149ab8375087a0ae4bbe926b120a240c0e6924711ae23a44d69113250e609c413839f01fa159c271829b07ee21ba0e9c07f182e261460681cf8c022f9a0e6c2330e661ef415c843d06ea2414481924711ae23a48899287304e209c1cf84e30532247a0e5c45f2caa446c4ad41c78d021d4438141c38c3a188c60841bf8a0618843118c04837b1b144bf91aa837322f460e41b7927e173a0dac67f133225e432b41b394e22ef20d7c1711af906ae3f08936815701fc05541a780fe2f44003929c830f293c5de4183985205242144133900e04ca03fc2bb00fd02de4d9808a80ff343442a807f0ba611fa03fcd0d016e060c0c38a9b10aa2d945f192ef03de0ef458d8bb70b9a01fc4d084650115061e0c180b70bc2343442a8a9b030e12045b38a03140e2fcc5dc8ce925de601c58e8bf7232e610420d9783098a2e54045839b17d9061e30280b7816e061c56b80b71a1a07bcc0388552fa64bbc0d2cc1118122dac5de8b21181a2f7c086d77d021a241205bc0b70cde2154950818d103902deb6e81870c6a215433d85dd10aa19ec95182051a1a4bbcbe9880b011619f42e687130e1a1c3c2fa87b1033608bc33d83a1016e09ac41e419ba922517c47b418783de2154be989b3030e08549778d0d10aa2ef41ba8c0916420ae421e85370c86303433d85d317be2fbc0868e79120a61bc20b88430839061e42a863883072154be9417f86ce35fc00741638e5a10ec46b894b11da0b7205ac38101690566bb88c0c82ab11940b086fa82a324fc9a8414fa27a61320a6c04d0471052e4288bea828b173431f96a2828711145a0413d82de5b1a099c37708ba04ca09ac0e3181904ce2a486ff03c6152449d412d8e9e0d22071c00116d502668f780e301a21d9404c9752825706bc0d28e748253080409481c703663a02094ceab035e408a093c4b717ed047e2ca83ec82370e8c298410d91ae491c33f82b9087a444c9a8928705be1db428997aa81ef444c28982de81eb143c018407f8b9a01fa078cb57239e03c45a880f516721f1c3eb80f7020b14dc5a640f78c3e186c5a48447169503d60788617239e2d4407a861f137a2d2207ad1cf16a203c45a680f5011618ac0938b4881eb2d3407880f5169218941f540f5a39e049c5a840f1a39e2d44c10882d16a61f1490d8b4881df2f843028c06804f009c60140eb8ac2061c08840e98ada022a06ec0dd06a50396072840d25f90396072840b25f9039e56e8bfd0c363012072c53b07b103862a1832c81b32614603408b81b2035c56b808b0ba6294456c40d981ae2b5c06c8ae10c122b4206cc08b01b22b64686885508fd036652980d781aa6144045406580ca26d206ac0d701aa261456340d581ae) (ReplayFast.packedGroup 6 0x301a021c01300164bbc03f809100a2601c0218b23182e10f43a680c5182a03645ff81212f1a2e6a06cc68100fe4bbc5919807182e1cb415c896317c1031603f92ef1646601c60b8a1b143e0e340b28bff0f8a18940ad8b4d0ec61afc06e8c1280874bbc53980910c360144c038013001610f402181b30242072c5d04043802610f4c03809100160bcc0628043018a004c21e809105e601440058b9f024206f2062c09100260dd430d843d0e9a0ae434092131336265cbd591190bca1072028c0910bc2004c1ba92ef00fe601c0288b1d17e22fdcbe1843d05e60c1c5ca8b4704c606ca028d8070122004c1ba841100164bbc03f87bf0a8e17fc5918c17057210f4396874d2f1a2e6c0288c15137a22f45ff8d150df1014640486810f8629bc37091570189010e1ba861b087a0c1c977838d1c2a010c06c805104f22ce206cc9bd117a03e2009c013179226142278171182203ac54d401380fe004c06c8c13149e2efa06cc013028e293c00589eb012a03645de8173176e26d43058bb881b34bbc4c2844f23c205c4b7b8a15181a2e641d88d7f17be1d343e383de80274bbc009809501b203bc4c291e11642061c5cc40efaee22ef206cc013012a187c06c81c5177903663de868d25de261422791e102e206bcb7b8a15155e30340738b992eae2d2c96c8c0a812b01fc06c8bbe802701fc00980ef177d004e4f585e1089e05c4088400ba5de002c04a81510306004c0b38b19130a113c0b88b21022317fc0884167801602540a8801302ce47840da9807178906d6005809502a2004c0b391e10c2e051cbb88bbd0e9a03dc5e188bd16820adc1a3848f176d059e30b81470306059c0c38b8f130a2e620c3c1870d862eda0c3c7c706e61ccc3de8805030e2ef4bb1980717762f143059801036a2ee20c3d2ef130a113c0b896f7142a30346bf802282cf185c0a38183030e059c3008bb72d062d120c3c5e1171e113c0b881110c0a2e4a0b3c755056e08cc399867f100a0dcc3e38469106217fc4cd8999133e491c381895f11de26ac34c935122261244bd8854b09c6129c488849d04be08820a3cbc1130a113c0b88c09022203f63028be281f32d244e58b53139e03768cb978280a3278c5d089e716062e5a021cb4f03722e72009c00b012a05440c192ef00262c6c977860102ed004e1ba800b012a054430b82b9087a004c5f19807183e0bcc1838b9d169e06e439c92131336071cbb88c08802710f415c8375012a185c3de87330466014435587c30d2e056c07b9475128e234c473935105be4a1cc138827073e1b2436580dd028e237c0b3886d0026117c0218ca681ef1f0c6b08f8f23fd0146005809502a2060c028865507c9014611987bd0cfe10f415c8375100a01443a6875501f2117c41180f711d622e4413839f01fa051c0b388d5127e4d4499a829d021e505c1fe416784661ccc943982710ed03de1198733248e235c07b935081f308cc399843d057249aca278905248e235c07bd113250e609c251829b06a6239436940518e6619fc21e82b9100a0144a278905248e235c07b895e80a31ccc33f843d05720dd4402819f08be118c0c3914112c2107428084ff09fa075c07c8167114e23e402887cb14d60a640e9405186ea10f415c9141083a067c07c8167114e23e4119805115160a740e9c14707f901460cf80f902ce229c46588a9006a0a6c9c981d30d06014442f41d784661ccc3de839f19be23ac28988e083a744240cf803501f2059c45388ab1152232c471939306a61a0cc00885f141e5d8c50b4187846619fc40289470a22444a0c1c61725de01fc50f8a1b1646304c0778bbf232e060c60a87570caa305ca388bfe830701fc9778b23143e286c2d740ef80fe2614227817101de04420a8c18300165dc40a8818707c906de2ff8bb8830f061c03f8a4f0885054604a92ef071a01fc0a88183036e0ae4c038e1503a6305c5ff8c150e5a1a044b183bc83a705440c181bd8c020f920dbc07f25de2c8c0d9c6010779060e32a800a82a3002c32a83e500164bbcc03815102ef5dc45904151871a002c04a8375087a056430b8113a5de072c183977117322d2c45e847b1816484c4cd894b037a514204ac00b003e024603f8a67183500fe59687570db200fc61691ab0ae22d5a00fd7711821002e977807f0016007c5968c2301222f241ba82b9087a025432d811314b6153c0db815f2f91044e03f801f18361d145fd4095803e002c0488bc9011602543238c10812b4bbc596843d05720dd46118a9b267615342e8409180fe261432d8c11148e2a6a00fc00b03a601fc045861725de007c4c2865b148e12040488b230bfe2c82048c98500fe03bc03dc98500f630243008be280f71f4c22789850f7a08cc03d899b248e4d446b086c526a6302c3008be480f71d348a598212426116404a8381173e5c7c34a401f83a61d34977800b108a022c30b801f01222c645e087bd0466044c4cd914b3042484c5c7845904ce077403d93ef12de1b14a33411383a6022c005801f01222f049778b19248e4d4436293530225024630b80bd0c8e024205ec74d25de01fc4819221133e452c2078a1f1646304c0e6815081231194977807f2efa06cc029ca731645007e00581d30116185c9778053133626644cb9247124a44640c1801f0f8a1514048977d153e2c92048d2ef00fe)) (q (ReplayFast.packedGroup 6 0x3eda060d1b723b637140c040bd801602f40a040bb94da08b405d80bd885e447a05dc38b020e064a05ac0ab0a7601aa055c857109e002c29a8858812b101422893428123126c2ae80f4811f002c60c40838016303a03fc7db00dd00e61c1803880f7214462040739f8a39940d886791f0101c61048b4a80db0dd44018999132e455c43186f480cb020c8e69353024a0a941454059801601ca028c00b180500fe0058ab2805705e495c400b80a200fc015800b00b22d9cbeb8bf680b3601c5238c008057014401f802b00fe0164000805f97de11845ed405980162da45238b6680a30144015807f17be182c60340518c0a01fc2ff8be0807f00ac03f803f180e01445f084532fc2305c0008460807f002c015803f00b22dac2ff8b6680b300fc2bf802b2fa6212454c83e4807f002c015803f026a5f5c5b5403f8016016402f803f10962dc40d3800b00fe212c5b887cf1c22212404781db0e2a49344e382b10eca32ec29084f70175017e00097d32fae21246164059904215fc0de40538e7207b2028c07f00162db201fc00b16e900be3d287ed075900ae0289123001601fc01f864f25de26140158b6d16ea2da45878b632a3a0ae40178b6700ca057cc038b710e9a60044c0899716ba4464bcd86dc805f002c01591230ac200bc1f2402b930a00fc32791232cb25f741f2873d0056014c02c8c2d0002182c5fd4059a24600fc32789852fba5f4cb2c873d00fe00ac029848708a61c94387870707ca4bbc06a86171066182c02c8065287600040af87f3178a2e8408b83b32d022d4a02cc61717e62fdc27686c50d8e1484b798bf480a701fc5ff8bbf1836304c60b84d717361f1433f8001235e2fc44cc85450f76016201fc5090bf205f4bb8912300fe03540df803f07ce12242849223224601fc977980706ce426c0938973018a351a01fc5090bea1ec42fc92232246002c03f92ef0ed2081426582c50e7a1d041f2802f2fa6114c01584872d02457c1d587f3015900be03f8b6d0c162d9a015c45326bd007e3e8802e80271b741c283830619002e0058849249a004c00f8be30c02014a00fc00b003e004c9779851150a002c42487cf003e61444e38459253a113c009806d1415007e00588490f9e4bbc00f802b007e014c4b2976b00be2c82029c84912ca302201fc01f002600fc2ff8bf2808705a4045403f8056002c42487cf25de5dac22c806d008500ae015803e80872c6c3028b1c807f002c0288849007e010c007405190922592021d2ef177a0cac50a8d7e807f4bbc01f8bbd065628541b3403fa5de2614c038bb7088a0d9a015c01f005603f45f9402b80162124009804300a248a496e86170ebe19fc3de803f17b62edc9ac84791726022c1b98d1f17ba16e401540518bfe2fd2021c807003e002c424803f17b62f8c5db87bf0a8e113c1958a152ca22d145f38123172500fe2f08013036e1814240401f81b6002a009c07f25de2c8c00588490f9e601c1f0924d138e305c2278bd1182611644d08bbe801701fc00580130116007c01f804300a21784c03807100a6025460b8be1021a304a038c54f1419014e009808b003e188c005805100e2014c40f870d0bea15541f2860b00a2601c4c28bf700f62ee2038c00b2dfe0142029c08b0c46601c102898525de063403f92152246315438a81c1102e132c1f3848923ea049a028c03f003e201403f801301160144029862900e22f84609860517e201ec5df8a4717fe1f142a480612f06057c4cc80b513562e6a03dc043007e007c009808b017a5df2038c0130116007c029862900a21d34021822b13d6014c30080130116007c01f804300a2014c314807b0779014e028876b007e007c03f801301164bbc1c68c0717be06943118053133647946d08b992e5e20da029c07f0026022c00f8c070c46010c01f8c0901ee302c3e892ef155e1d34005838d1016491c4a593352f6e2fbcc378a472e5e03cc3c2807104b63e52028c043007e007c03f8013011601446038a17142630346048623142a1d5c5de837f1815014603f9807039e305a021d2ef00a2010c590405180fe004c045801f25de2c8c311803f00162614c038b19165202f4b7f815f009210ecbe08b1b0c162c7201fc01f00fe004c045800b25de0e34c03803f16462ca43118043164226140ec960316322c7421d837508ca1efc14186f902be44a458f404380fe4bbc029403fb00e1d0400f807f0026022c00592ef007e010c6038095182e081415c977d0e9a4934b01890502c6132c4b94043807e010c0288a4f13910146009808b003e188c1c6980725de1194bbe9221133e103c0ea4043871a601c00f807f0026022c52781d9180e2ef40e18c69181900fe00f80130116293cb01843b0156106c4f5401f80fe306c060801300160e344c2801f0a9e0764506401f885201fc4c28bc906ea4bbc59682b9087a002c60d8bfb2dfe057c20e8903124a241446b9247300e30b439688091486004c045838d02920954614803f184608cc0e68afa8027010c00f804325de05dc005809127f6002c009804300a210f404880d9300e0dd41c68a1714262ff40738c0d3002465c604811307790366c039763024230341798b988123010c0489763002610f40059807181a0bcc5cc812f04c6020c5a58f911815031630583bc8123010c02883e52ee22a1a028c07f2ee2) (q (ReplayFast.packedGroup 6 0x9a07dc00b028103e6005811c81ef002c16940f58016292a079c00b249103be0058d7280ab002c02a40ed8016093a075c00b0d41039e0058b6081bb002c18b40db801630ca06cc00b276d034e0059298818f002c4aa40c580162162060c00b184102f60058a368177002c59540ab80162fa204fc00b1475024e0058ba28123002c5aa408d8016309a044c00b178d021e0058bd880f3002c6174073801630aa02dc00b08ad012e0058b72806b002c3a3402d80162fe200cd77100321f9c0168035009617bc020404b805a013c005880f003200b401a86350c9a21642118596806b00b400c8035084a5bfa01ad1f3005b002c0458019101e1f9c22b804b0812101c02d802d040a507c15f871b0d3a1e2c0fd8d0f04ee5bfc0c7818d0be6024441e87e70fe61fc41a8809f085a15ac27297590016099c42c8073035100b6005880f0b4e016c00c8457011600b40c8818f017500b6005880f00961fcca1d802d07921c6c2f781950ce22aca016c0790fce016c016975907cd00b600587e7101e1fcc00c804b00b6169c1f887b1006a0e0c22b808b0fe25d640164035831a5ef2016c00b05a2203c0ca85f1050221643b587790a52100c2548d9f069e031c0168089006a184c272835480f3002c025805b101e169c3f383f10f62006422b875d0125016e005804b0032115c1e6805b00f220ec209848880f3002c02583cd080e00644b387e7078e1a743f8880f07a2156c04584570fe650ec02d807927b2133405880d30aba0b0cb7f81eb031a17cca07822f0806125c177871113de20e4244830b0d0e0d4404f842d065e2164272856b0536145202dc80f07a20f1c1e6840900b60634b6e821a80b7156c2ae82c3101e016c11782fd05f606542f9871110721a24244404b80161f9c00c8457009602ac3d8855d0586021c033805a810f002c3f3804b0032115c055855d0586203c2aa878b0f6249146b287f328760b44045843b0bc21fc41f9813b02ae02f40c781eb0be617bc10e80c1011a4b0439795051686132c6e192df010e1c9417e80a117b6031406c8fc1207606b487740d98a2e36b471940c5926224ac462888d127a185457c8815131e23a406c8f191e9e03147aa40d9821e04549eb80fb073a3f047e380c5852e5c4a046c7e70fe61fc41a8809f085a15ac27297591b8628ac0d48bf100e7023403940c1890e20e42418851109e1c44043822f17e20ccc1a8856b013d02f60058157101e02ac2aa878b0032115c04580bb090e21444278cba8177203c00181a10a5a065491882ec815700643f987e72876022c40787f10e3602ec0ab8153015602f400181a10a5a17ea05ed81b090d02ae0058457248a02ac6cd804b101e042474f82c3017a0304bea848681835a2c17b8688817b002c0c78457017a31ec0c240bd8016115c40785f50122024a05dc00b0032115c3f887e7248a1fcca1d880f0e3602ac6cd804b256a14242fa85fb0212063c1619773012502d61c182048157012c25a40a1988615a42b58f4e81231de4bb940878cba1502033cced2b5208ba02dc55b0aba0b0c0f58091040a00c40578195014219c44f840378b5600dc1c38396809f013c1658287087214342878057871200c2016c29b051a422a00cc01910a2015c016896b14d900b600580572cde203c016801910a207c40a0805b0fe61d645f88c59096a139cb7280870fe61e2c3d78bfe80af193400c404b901e156c367402db0a20066005805b0032451442c40198016016c42c96dd0016016c42c8533001605cc02d8859003207c40a087f1009619c452b818b0432019c25a806b0d4e370c243802c80970674005817303e2050440787e70fe61fc4025871b0d3a156c2f7878b096a3164076806b1b86121c86990d71e8a43547db84e50119012e005805b10b21ec48904019801607c402d880f0fce1fc415480570212006442c817b0156089c96a83a51b36560410f8205081212bc338971b009502ae005805702e6016c00c88590fce203c15481f102821fcc3f8871b0b561a742ad85ef0f16343c05a8409017613a4005805b0032216433c800b0fe6016c154801910b2015c407871b0bde1f9c2d587f103e205040b9869d0ab61e2c68780b5081202ec4c6848927de06742778b050d7602aa05dc04b055e585a05ad2451b86121c9ec90d31e8a15ac05a40198c9a002c3f9943b00ae05cc42881f10282203c3f38205044e1c6c34e85f30f160064536819d0eca0aca00cc851055202ec3ac819d17e22b6462c866b2462006205dc85114d9015e02d96ff017618dc3288057032d02ee00588590ce2065a055c00b00b6216415481f10282203c3f387f3188e316405580b52e0e1e2a05ac00b0f5e0fc46028c5716fe2f346d78bac8157002c22c89670f5e301462b8c511936314a049c00b0c9a448442c405b817605cc06087770efe02ac28480b5017602f40cf87e7101e016c3d3855f0f12213c3f987f1018a153c2ae855b012608a416284b527b212143cc90cf21ae434c7db90851ff6434435680ff098d024e161803119620b24049803b096a12143cc802c818b4e9c05d40c1864a02ea05ec00b064a050205dc8570fe629b4056405b816a1dfc40787770a12157c42b884f0bc21f9c3f9857f0d22016c11680bd018202ec29280c50b221c62062cdc30716121c75c90d3020e040c5728ffb2f72) (ReplayFast.packedGroup 6 0x4163b5817e800b001401b41018b6a00da078c20d006d03ae18d803681d31dac16a40d38dc600da065c76b296100ee01d8036818b511c01b40bf8d0e00da05cc1ff006d026e8fd803681333a5401b4085a43600da03ec76b01a501de2f3803680eb1dac062407190ae00da02fc75b006d015e39f8036808f1dac1b340418a7600da01ac535006d00c629b8036804b1dac01a401180220414012970d004a00c415a8b4a8063000c5ab803701222cd40b88025221e2c3488e89892212263c3a682cb2f062d248d08b390f8e0dcc41486030c2e2d3410a97572f3a07e45a880cb0d0200c454884cf12a22d1a012c003006e116404880f1132e218c0208b3513ee10ec1928024808302440008b470c0e01c2012c0eb1689001e1c380568007000c15d8007169a0046048860f1689001e04280408007011c001830f26d2017c1b39721137204c40ac8851303e1134887883b01d204d40c9400380060564428830f000e5c84c67809b089a20ec05c818b221d001e01280068007001c0ac8851061e000c008402582b22144187801181a61e1c4b9400382b2000c428976701d9000e001842b0842065a001c003000e05a4008805f2b6a4c5a008c7cf2eb200dc0ac8851061e0042001c043004a000c023c17d0083056442880ec804b0c3c3e79505006e001c1a3805f004a4c6c165910f01a62c3c58b88030f720dcc326852f0ca62c84b298b1f08ce2c9a012c05f02b20c3c0cf9507006e001c1a38851258214bc3298077004a528405c965304fe2c7c58b8f99164d00960be80370023113423e400782b2010c0038851033e32f2003c159000e20ec021819f061e00441a0832f084a541c0ce40118086067c02f81590f9e204401b801102a21e12008c043033e017c0ac8007107621443e78811006e00445e884250f0a00942748b7c804b01f42ac4011832e05f40ad400780be010c0cf815910a2001c0128129069e02fc2d091e723924afc0be80db02f204043e7804100be0c3c3e794a1002200c447a9531096252c2012c00700be010c0cf830f004a20f44b64025ab6a04dc09c80750049001e021819f061e001c53a85290131001e021819f02b2214401b810f02b6001c02383cb02f205d40c694a10afa00c4256961c808f017c023415b82b2214406d4159857644fc32680ec80db1ee4036401b8f4a006a05cd2e9017103e607d80f8814319d4050411d88a20472096c72b02590536b3e814c81ff11b40b540d5846e023a039c72b12c50046a50965301fe134c0ba8010806f01cc01b860917cd00de0b38c0d228a303406a803702b2067c06a8c0d02ca035a0acc15901150216326808481af05f44a240378f9e00da06ac15b17ee05b40ac8c0d01aa0594600815901ae0ed42438177159a30340b281190302479c0ad91450c6a2304632418182ee5b74606417781ae0ed40ac8acd181a05940ad8487018a03540bb8c6d17e204647e491e7128905de062816501ae300408bc3b50232188408b8fc921ea410c8f381a32005055e2e4943a81af056c06b8c0d2ec62e845fb87e102ee1924b5f805f0c92203c0ab950482ef022c2bc80730d462dc46168bc511ba451460b40d7981a30040b397e702ce2e8406b80d5185a18ac2a7880f02ee0e0436e417780e62f149ab81150f062dc206bc54f00e619a406b8b710dba0e045e28be70e6a5da4ba18b5282cf056c5fb4165a24630320b1c4650229056e1a1807282af0f6c241409b889a026a0a9c46b039222bc45686fd2ccd04d6194950681a31a8c2e981350aed009601280d0829b5bd4b5b81712cf211d416587a5058e10544089733008a08d48d2877d0f020d748ca41238c1a02aa079c02d0c16023a058c0f3011102be126804d816202bc0a640298e7e0af41ad8451024600a4182811d009a092c19a4151800e4c020a3d7ad133633f20a0c607155104ee10a81710892065a09ad36708de05e40fd827706d1028633c80a08257000402c412782fa4baa006c74306f626e48988921001a12c4157803102f25b1a092c74305820e1ca50824709721004b8740dd81ba18243078b8882470d8c91b409bb03e026a08ec2170baa06742bb80af0099018e3048bee809b15442a980630099046e3048b2081f303e45b54069821a214403441178afe04646c841158dee265c21f87972432445a089c2c10e861ad48cc966282231d3c1a3872d13ba447205fc0bf0256044c7f2405f8222017c2b084730576013c06d4113817e04ac0dd8e808223017c15d856102fa036a02fc2bb00be05f4076405f88e60aec193804f00bd043e0be804e81cb1124072410d90a2451a013c173287626d4ad787e5004d04260b98012820f1ff400c87f6820711249af40ff85965aac21a84330e2e0b341c48381084d03f666680aa815b07c407d40a18ff60df43fb40198032028408180fd0fe6114405640a18fe650ec05040b38a6a11da050c10301fa006420287f30166213c07f966f041202b41d4803b020e05cc2438dc3145612ec0508bf0820f17e4aa1819481ff1f9c00c80fd0166203c38c80fe81671fcc0818019018a1f9c3268209101e103420281890d1e20942058205283e5d6424182c50d1202cc124803481670b14284880f2d8608bc05984e9252d040e00c840b081a0a2a07fc80f033a046c2f7819481fb5dc433c8a6c804f17b4132400b8016)))) (q (q (ReplayFast.packedGroup 6 0x5fc423a96d0801f022c00a8065003202ac006805b0e522f84311800f172602b49a7400f8156003402d80090702003cbb387e9005d019600482090029016e3db84f306d90056045800d01560024410880517c62f7c3da8629002a2e4c0078b450fd24d240a0883513362664000843b248e2d9401c805b13721b5c351815f17ba1f1408f838f02760cc4b394015801a2f8c5ef808b100a1f1c1b7899901da039c0008b650ba626ac980854917b9003e055800d17c61ed4394874d00124abc4d2843b2f322f92006c0ab0012003422c800f011611ac3f4917f16ca2e4c3dc92af26ce269421d817d17ca2f7c3e18629135d003e004800d08b202ac3a6922d2e1a00e40328bdb0f6e26744c49109001e46845ee87c50c0e13445ef400f80120054022800d08b20024916800f001200340b88459245a0054b3c87a501565c3401c806517b61edc4ce899112960b2c39483452c861dc4362969125ae0a8447f4065801a1164004817105960cf4320801500ca10541cb80ec80cb0024006845902e20cf42e98576802b0034410871e801b0024410801517b600340458081042a019422683cf0d6a049402680a280cb0004045801917be00240b880ab0072025c41a87012c62185c31287c10f862f7417a80651755025e05587b9016d0206004882100ea013c076400f904201d4004800f234a5f1a027c171009e084423a80e92f8e003a006c01517b60004004800d03ca185c10880ab005e019e3dc8b64805f02ac01c8834801b00bcc10899b132e252c43180ed002a2f6c00080ab00122d944fb8293001a1b14260402f833e00545ed86230c52025c4328c3c802b02ac00480150c2e00a404586070c562f745ef817d01920742014c61701561edc004802917be325c1af843b2c622e4a014c607015500868d08bdc802b02ac3db80090c0e20d421d81f117bd002600a808b00122edc0108bdf083610ec9af80fc804300640174015805200bc0048bb7015620840cf821500422f74097863f2ffe2f6c3db80312c7605143a68729250a149422c81f5002a057c0b792cf01022c6c05b8451048900860108bdb005e00640334021805e006401087c5033e00a40048bb701562f7c5a2862519fa265c88c89c3016e44b458d8451023a0fec05c402180522edc055872900ce2f6c00080f90041019e055860717bd00a601780290032019c036cbdd0c4a2f7a033c0a1005e00a400c808b0c522f7a014cbb7015601b4045806702c2119401781632222181c5ed8b6516360004014406d80da019e033802e80db0024017819f176e02ac131803117ba51c430387c50a922f6c0368001016d02861318008805f00fc004802f176e1194045810901d900be050802f17ba0024054857901d902a60558bb7022a2d92050c617005e2f740048be10c46022c090812317b500be01786170c4a187c3158c3d12d6022a017c0ab001200bc5ed8bb7022a028404a860d16f10286055802f17b62edc3e2882d132e26fc3068b30805f2edc05580090f8a20b44cb89bf005e025458d402f81562edc08a87c5105a265c4df8b11005e1e441b680dd00122edc407850900262d0c0af83c5166d00be0558bb7001204543e287d517c2180c5bb85ab06e203ec379400997262edc05580091b5e2d92004cb93005e00c4004406780322f7a017c009000200640734009976e019c01f80ab001211040e586170141002600083770f8e02ac4028a4717ba00245f0881301da2c6c30f880f2876153c0699227005e2f8c4cc82650cfe02fcad79157168a057c3ca40099042291c5ee80010f8e02ac0049819120e1e3c3da892701520d2c0698c450c0630fa054ca472876153c01385b7011600cc9b6406788a22c6c5db80671726117c055843b2caa48844cf949306ee185c9c58bdb00620286c3280ec80d7187c3128ba900322e9a033cb930876072a014c0c50051016e0bc82cd06b100e65b2829301550096035955080431c145a2401981425fac14091210f621e8c29985390072041c010801905162e34155869300b50066bf58635014200e433d802122421e8c0838019228a327c3d896dd2ee20a042848633101e14e401882bb147e016c8f382bf0942032c3b0984504f6053429280c3273d008631a8031014200e433d801922421e8c08385330f625facbb896dd14ae05ec14085090c66203c0fe806702ba0eb41d791e71a1e092411280a90042009436640678a7214cc14240398a7214cc01891210f620a04bf580a1074e17740fb8151007208f41d7403982a21ec402d82bf007208bc0338b8d11ed054611f82430482066a050d1210f46028207cc43f01f1026e326809a8293012c046814900a10536172874b0339016e02d8b328067185c019413b81562facc10899b026e491cb398be2823f1524b67830881b7113422c922d28d22aea006c44d281e0032057c74d0e861134160862908d6452c4cb91c10bd6057ca0e800d0d8a26541a28305015e51e204ec9ab018101ae08f809c8083448c06d40358812101c1458075006a0104035413989fe146209bc7a90c1220aa054c2ab1971011e09d804700ea003c054860d0002131209ac0ab0002181401641318a9e50ec4da95af128a1664132412998222ef46d78b98815b10ec05640038ed6000a01bc14d006d00a60148036816702cc01b41138ed6044a072c0e5006d) (q (ReplayFast.packedGroup 6 0x4008808b000600a4003800b0012006405b911d1322252c01180030e9a1ca400f97b50ee61b141a2801b02524694c37401f825601140824019801603b2008c00300521d340038019001600243048bef01c62c8488e84c913122ef4884836f30262e643518bfc800f002c004800331aa001c00c800b00061ca4008801f17de2dac5de812913b650e45a58989057a4424010808b081e058c2328c071176473ca3e8c0a8043000c3949439131244244c8894b243a276c5a5874d08f65c2460586810f86484c69d861702422ff42c386b32cad007e00186090011004600180190016004400440078032002c0048003000e00460008062800f00a4001802100320024304802b011605c495c844d2dea0044160967b001630245cc91d901da266c10a921d027a593c003801f181500ae00189b91022002c00488030c122fbc5b58c090f7200cc1c08641035600ac2a18bfd1176604c3e289af133626649238953071e59cc3628357026d00ce00187b9001600243048c0910062e64c1483730f8e0dbcb18899b133203b492388ef12a6291c2e9854317fa15d49ad849f0722336a010c44d0032002c00186b5006604940738d4d01da174c0104033889a0e04957802b0226091c19f8aac8053002c0048c11004718240014021809a0abc1b481790331006e3ea8035113d006600186110011002e01480192246000c0058bff001b183c004400b8016614406c400b8f8a27540be80030e9a208400080ad0a9e1ca44ea97e702be022c01994890f221ee41418b628007000c03c800d00a2002c0479801132e446400480f3004200042a7832d2f7a022c06b815f01ea011a005c037026a006c045800d00a215240018079007a1f143a6880500960554044800b001213fc01183810126452c3028999005a027400484ff0e5602ba011d2b926ba057c22c814f2929002e0018079001a01443a680390016000c03c800d00a2006c02580bb01160554044874d1336491c46d8023011a26943b0809100fa11b415b831d04ba1f7cb4d86c526a20302011c99b0016000c03c800d00a2006c02580bb01160554044804f01a202440298008801702ec025801b011600340288549000601e401e865d0f8a1d3440280bd013e024c07b800b12ba452c1b985b71336266446b88ef124a02741e1858f07e60fd491a84dd191602340a496cd186a0e641ca834d0012029416d401b842a067c0018079001a014401e865d0f8a1d3405e809f2502266c4cc89971246252c492911900b6190c004872b0c0a13fc030802d02be00042e9804b00461dbc14d86c500ca0b445118067012204b402e8d2900e6051c18883130112404c74683cf13725c3c8d3852b0035017609f805d09c6033409c40678536067c18780cf014e3b5c74684e501be04fa032c215017601f4a2796f10111016e004800300b6116403c800d00a208543028061005a057c13e967f0161016e03c80c7008a03ba021c0190086020a027c0430059003600691230105011e044804b01f64aaa006c00d00871814004400d948e00b2001c8210006003201ec625006d00e694080378032020a017c07101d9005e00b819c801b01e4017800d30a200fa006c08300120034017c10d005e00f43228037001201fc04981430116116400c885100a2002c04187cd0c4e13fc099858d03c500de017803d0c8a0c3c034402f8fb201bc891801480431804041401581060024006c601011d00260558009001a010a004c00917d500360048beb001a2e4c03f802f01d900360068bb7005e2f7c0b0802116ca1ee400a872908ba4b3a017c02f001261445f5402f97b6181c5ef8029803200fa010c015000200845c98bdb00122fac3068be1029621cc9a0402197b60ed40108bdf0c1a00645f0402197261edc0048beb001a2edc4c18bdd00f618345f0401580122fac007c2bb013603b2006c009001a2fac15d8be0801b180c0048beb17be000c04d400981560024007808b001a00a400a802117c22c6c5a286232cbe040c5b24021801e208400a8029001a022c00480ab17c22c6c5a286232cbe2d9409380ec802b00a4006800f01160024055801517c22c6c5c98871132e218c88e8b652e2a03b200ac00926ce05f401480ec801b00340188009042203b2007c8210042265c4318009001e11c40068037015603c40178067002900be00680e5001100a6006803080430024007847108b2003401b8011005247648e7806b175602145ee400f801205c4006803710420084007871f0c2e46844c5806c804300bc0108009001a00dcba58010804300243e387c500422e4a017c0ab001205c498d899710c6019c004910f26360052014c009001a00dc9a28010802b02ac01c88f31635003e055800902e2443c98d8039001a00dc008875510421c7c5b288d923421ee4b6b8bdc801b0024006800f0032208403a804e801b002400781710156003402d8029008e085400a8459106a10ec0cb40158012003c023802902e202ac006805b0e521d34410910f263600e401794890f8a2f748d0863f002a1c7a014c029008f020400740298012003c30b8215002a208402380db089a0f3cb87813d17be00a4003862517b62f742e9922f12a1011e004800f02e202ac410804700ca11c4b684065801e002400880ab001a016c01c899d131244248ec8b5f02222c5a00ac21502e2) (ReplayFast.packedGroup 4 0x2d40af87510f86185c48480488037003c00c880f0036035c08781f10842253a00dc00f1736002c5b68c1b011e36bc5df400b8016006606a97e717e1002e00580d517e1002e00780072e2a2efc60d808b08ca0e3440780030ac2153c098943b0af6057c27880250bb2291c3c180eb17fe2e6c243811906ee054c7758cf51f41001e007800b16da2d3460d808f000e00745cd8209012a006c5df400b801e2d3460d800b011600645ff80ff132e4464236808f000e4d1c5df80d7007d00765a68003003a003c00583b509162d3460d808b00322ffc07f899911de11b4003920d26220dcc5df974516d9007612e826100ee305200cd123000d002e0039763001e007c5cd808f00162db43dc8019182a2d3460d800717fe038400e401f803e0e4c003400b8016007e007808f18362d345df801b000e000c00240198006001c002800f00322efc5a68c1b011e006e8968b228033000c003821116460064609867f001e023c39b8b4d056e001c0b98c1b0eaa200c00d89911312257c88484fb09a246dc3e28bfe8037023c003911d04122db200cc7d100ee040401d9607289500160b9864f00090046021803e801f000c007400b80060392003c0ed0062000e00180090c12001c00580110576301a008c00d0005001e00580e70006001c00580090236))) (q (ReplayFast.packedGroup 3 0x14008802c800b00140258209101e153c3c180930026055c0288007065a022c00c8116800b0014168838d003e0162010c60b0011007e0038009003e182c016401f82fa275200ec9d50059001600180bb000a000c02b838d0016001c04582110c4603ec0448375060e024415e86888037000c0174017901e24ba000c54f1a7e09442bd944908a235bca1d8001101e042c02f80b3002d004e063801b0025003e00789448037003c02a4019801e121a009c00f010d002e0078078800f03b40078c1b0032022c003846509f205f45df4007807e003c00c808b00162db460d8007000602b400d879d177e026436e8013182a) (q (ReplayFast.packedGroup 2 0x641048019001a00043ea801700590006005800d000a203c0098015132e4464016854f004e003ca1d800102be00441b88089083e02ea00cc00d003e0064016800b011603d400a89972232003c0af8046803305cc006801c802b44ac00340118fca14c2006c021000d002e005800d000d0016003800d002a) (ReplayFast.packedGroup 0 0xc0188001148e0102000c00500360024003860f00a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37103 : (runProg 6 (evenMask 217) (s37103,get4 s37103 0) p37103).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [48, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h74 h78 h96 h102 h103 h104 h110 h122 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37103 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3105,Z7368,(R u1 Z4 1)⟩,⟨Z765,(R (R (R Z4424 u32 32) u96 96) u102 102),Z765,Z765⟩,⟨Z1422,(R (R Z5621 u32 32) u96 96),Z1422,Z1422⟩,⟨(R u46 Z2350 46),Z6781,(R u46 Z2350 46),(R u46 Z2350 46)⟩⟩,⟨⟨(R u68 Z174 68),Z3384,Z7586,(R u68 Z174 68)⟩,⟨Z966,Z4618,Z966,Z966⟩,⟨Z1599,Z5899,Z1599,Z1599⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6934,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z424 65),Z3591,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1122,Z5034,Z1122,Z1122⟩,⟨(R u53 Z1881 53),(R Z6232 u64 64),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2732 53),(R Z7068 u74 74),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z638,Z3854,Z638,Z638⟩,⟨(R u121 Z1274 121),Z5376,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2194,Z6528,Z2194,Z2194⟩,⟨Z2900,Z7193,Z2900,Z2900⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3211,Z7429,(R u65 Z26 65)⟩,⟨Z833,(R (R Z4444 u32 32) u96 96),Z833,Z833⟩,⟨Z1474,(R (R Z5641 u32 32) u96 96),Z1474,Z1474⟩,⟨Z2408,Z6830,Z2408,Z2408⟩⟩,⟨⟨Z225,Z3430,Z7660,Z225⟩,⟨(R u68 Z1002 68),Z4670,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1718,Z6018,Z1718,Z1718⟩,⟨Z2605,Z6971,Z2605,Z2605⟩⟩,⟨⟨Z518,Z3651,Z518,Z518⟩,⟨Z1158,(R (R Z5119 u32 32) u96 96),Z1158,Z1158⟩,⟨(R u104 (R u103 Z2008 103) 104),Z6314,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u117 Z2751 117),(R Z7095 u74 74),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z706,(R (R Z4070 u32 32) u96 96),Z706,Z706⟩,⟨Z1314,(R (R Z5439 u32 32) u96 96),Z1314,Z1314⟩,⟨Z2228,Z6602,Z2228,Z2228⟩,⟨(R u121 Z2936 121),Z7229,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3259,Z7459,(R u4 (R u1 Z89 1) 4)⟩,⟨Z892,(R (R Z4466 u32 32) u96 96),Z892,Z892⟩,⟨Z1509,(R Z5685 u102 102),Z1509,Z1509⟩,⟨(R u103 Z2435 103),(R Z6886 u74 74),(R u103 Z2435 103),(R u103 Z2435 103)⟩⟩,⟨⟨Z310,Z3491,Z7710,Z310⟩,⟨(R u117 Z1058 117),(R Z4954 u102 102),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1773,Z6094,Z1773,Z1773⟩,⟨Z2663,Z7002,Z2663,Z2663⟩⟩,⟨⟨(R u4 Z554 4),Z3750,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1180,(R (R Z5222 u32 32) u96 96),Z1180,Z1180⟩,⟨(R u104 (R Z2082 u102 102) 104),Z6382,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u117 Z2784 117),(R Z7126 u74 74),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z722,(R (R Z4140 u32 32) u96 96),Z722,Z722⟩,⟨Z1363,(R (R Z5515 u32 32) u96 96),Z1363,Z1363⟩,⟨(R Z2266 u60 60),(R Z6706 u64 64),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z2999,Z7257,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3327,Z7501,(R u4 Z158 4)⟩,⟨Z935,Z4558,Z935,Z935⟩,⟨Z1567,Z5772,Z1567,Z1567⟩,⟨(R u46 Z2458 46),Z6906,(R u46 Z2458 46),(R u46 Z2458 46)⟩⟩,⟨⟨(R u68 Z361 68),Z3548,Z7751,(R u68 Z361 68)⟩,⟨Z1102,(R (R Z4989 u32 32) u96 96),Z1102,Z1102⟩,⟨(R u4 Z1833 4),(R Z6162 u74 74),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u124 Z2701 124),(R Z7037 u74 74),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨Z615,Z3801,Z615,Z615⟩,⟨Z1221,Z5322,Z1221,Z1221⟩,⟨Z2136,(R Z6446 u64 64),Z2136,Z2136⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7164 u74 74),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨Z743,Z4312,Z743,Z743⟩,⟨Z1385,(R (R (R Z5591 u32 32) u96 96) u102 102),Z1385,Z1385⟩,⟨Z2295,(R Z6736 u74 74),Z2295,Z2295⟩,⟨(R u121 Z3041 121),(R Z7291 u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u57 (R u53 Z3123 53) 57),Z7403,(R u1 Z12 1)⟩,⟨(R (R Z781 u14 14) u32 32),(R (R Z4432 u32 32) u96 96),(R (R Z781 u14 14) u32 32),(R (R Z781 u14 14) u32 32)⟩,⟨(R u124 Z1430 124),(R (R Z5626 u32 32) u96 96),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u46 Z2356 46),Z6791,(R u46 Z2356 46),(R u46 Z2356 46)⟩⟩,⟨⟨(R u1 Z186 1),Z3390,Z7597,(R u1 Z186 1)⟩,⟨Z970,Z4626,Z970,Z970⟩,⟨(R Z1603 u96 96),(R Z5958 u74 74),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6938,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z431 65),Z3596,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1126,Z5042,Z1126,Z1126⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6246,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2738 117),(R Z7074 u74 74),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z651,Z3873,Z651,Z651⟩,⟨(R u121 Z1280 121),Z5390,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2207,Z6542,Z2207,Z2207⟩,⟨(R u104 Z2905 104),Z7199,(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3232 u64 64),Z7435,(R u65 Z30 65)⟩,⟨(R u65 Z849 65),(R (R Z4449 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1481,(R (R Z5646 u32 32) u96 96),Z1481,Z1481⟩,⟨Z2417,Z6837,Z2417,Z2417⟩⟩,⟨⟨(R Z250 u14 14),Z3446,Z7670,(R Z250 u14 14)⟩,⟨(R u68 Z1010 68),Z4690,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1736,(R Z6030 u74 74),Z1736,Z1736⟩,⟨(R Z2611 u122 122),Z6977,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z531,Z3725,Z531,Z531⟩,⟨Z1163,(R (R Z5123 u32 32) u96 96),Z1163,Z1163⟩,⟨(R u104 (R u103 Z2012 103) 104),Z6337,(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨(R u53 Z2755 53),(R Z7107 u74 74),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z710,Z4091,Z710,Z710⟩,⟨Z1325,(R Z5447 u102 102),Z1325,Z1325⟩,⟨Z2235,(R Z6626 u64 64),Z2235,Z2235⟩,⟨(R u121 Z2940 121),Z7235,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R u124 Z3291 124),Z7466,(R u68 (R u65 Z115 65) 68)⟩,⟨Z899,(R Z4476 u102 102),Z899,Z899⟩,⟨(R u78 Z1532 78),(R Z5691 u102 102),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2439,(R Z6890 u74 74),Z2439,Z2439⟩⟩,⟨⟨Z321,Z3500,Z7730,Z321⟩,⟨(R u117 Z1065 117),(R Z4967 u102 102),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1790 u39 39),(R Z6110 u74 74),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2669,(R Z7008 u64 64),Z2669,Z2669⟩⟩,⟨⟨(R u4 Z561 4),Z3776,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1192,(R (R Z5238 u32 32) u96 96),Z1192,Z1192⟩,⟨(R u57 Z2095 57),(R Z6400 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2806,(R Z7132 u74 74),Z2806,Z2806⟩⟩,⟨⟨Z728,Z4196,Z728,Z728⟩,⟨Z1369,(R (R Z5520 u32 32) u96 96),Z1369,Z1369⟩,⟨(R u124 Z2271 124),(R Z6713 u74 74),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u57 Z3013 57),(R Z7264 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3351,Z7520,(R u68 Z162 68)⟩,⟨Z942,Z4567,Z942,Z942⟩,⟨Z1571,Z5795,Z1571,Z1571⟩,⟨Z2486,Z6910,Z2486,Z2486⟩⟩,⟨⟨(R u68 Z371 68),Z3566,(R Z7767 u64 64),(R u68 Z371 68)⟩,⟨Z1107,(R Z4995 u102 102),Z1107,Z1107⟩,⟨(R u104 (R u68 Z1851 68) 104),Z6170,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u124 Z2706 124),(R Z7042 u74 74),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R Z622 u14 14),Z3823,(R Z622 u14 14),(R Z622 u14 14)⟩,⟨Z1231,(R (R Z5343 u32 32) u96 96),Z1231,Z1231⟩,⟨(R u46 Z2147 46),Z6463,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R (R Z7171 u64 64) u74 74),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨Z747,(R (R Z4320 u32 32) u96 96),Z747,Z747⟩,⟨Z1389,(R (R (R Z5596 u32 32) u96 96) u102 102),Z1389,Z1389⟩,⟨Z2310,(R Z6741 u74 74),Z2310,Z2310⟩,⟨(R u124 Z3086 124),Z7304,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u121 (R u117 Z3149 117) 121),Z7415,(R u1 Z17 1)⟩,⟨(R u78 Z785 78),(R (R Z4436 u32 32) u96 96),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1447,(R (R Z5631 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u46 Z2365 46),(R Z6805 u64 64),(R u46 Z2365 46),(R u46 Z2365 46)⟩⟩,⟨⟨(R u65 Z206 65),Z3417,Z7641,(R u65 Z206 65)⟩,⟨(R u4 Z980 4),Z4642,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u1 Z1677 1),Z5974,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2580,(R Z6945 u64 64),Z2580,Z2580⟩⟩,⟨⟨Z464,Z3632,Z464,Z464⟩,⟨Z1130,(R Z5076 u102 102),Z1130,Z1130⟩,⟨(R u46 Z1929 46),Z6274,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u117 Z2742 117),(R Z7080 u74 74),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u78 Z692 78),Z3877,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1299,Z5424,Z1299,Z1299⟩,⟨Z2216,Z6564,Z2216,Z2216⟩,⟨(R u57 Z2918 57),Z7205,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3237,Z7442,(R u65 Z34 65)⟩,⟨Z864,(R (R Z4454 u32 32) u96 96),Z864,Z864⟩,⟨Z1495,(R Z5663 u102 102),Z1495,Z1495⟩,⟨(R Z2426 u39 39),Z6848,(R Z2426 u39 39),(R Z2426 u39 39)⟩⟩,⟨⟨(R u78 Z268 78),Z3469,(R Z7681 u64 64),(R u78 Z268 78)⟩,⟨(R u68 Z1016 68),Z4708,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1746,Z6046,Z1746,Z1746⟩,⟨Z2635,Z6984,Z2635,Z2635⟩⟩,⟨⟨Z540,Z3730,Z540,Z540⟩,⟨Z1169,(R Z5131 u102 102),Z1169,Z1169⟩,⟨(R u103 Z2029 103),(R Z6348 u64 64),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u53 Z2759 53),(R Z7113 u74 74),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z714,Z4114,Z714,Z714⟩,⟨(R (R Z1339 u74 74) u122 122),Z5476,(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨Z2239,Z6646,Z2239,Z2239⟩,⟨(R u121 Z2944 121),Z7245,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R u124 Z3296 124),Z7480,(R u4 Z144 4)⟩,⟨Z908,(R Z4486 u102 102),Z908,Z908⟩,⟨(R u78 Z1543 78),Z5755,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2443,(R Z6898 u74 74),Z2443,Z2443⟩⟩,⟨⟨Z328,Z3506,Z7734,Z328⟩,⟨Z1076,(R (R (R Z4979 u32 32) u96 96) u102 102),Z1076,Z1076⟩,⟨(R u103 Z1803 103),(R Z6122 u74 74),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2679,(R Z7015 u64 64),Z2679,Z2679⟩⟩,⟨⟨(R u68 Z577 68),Z3784,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1205,(R (R Z5242 u32 32) u96 96),Z1205,Z1205⟩,⟨(R u121 Z2117 121),Z6412,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u53 Z2817 53),(R Z7140 u74 74),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z735,(R (R Z4204 u32 32) u96 96),Z735,Z735⟩,⟨Z1374,Z5549,Z1374,Z1374⟩,⟨(R u124 Z2278 124),Z6722,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7270,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3357,(R Z7538 u64 64),(R u68 Z166 68)⟩,⟨Z948,Z4588,Z948,Z948⟩,⟨Z1591,Z5801,Z1591,Z1591⟩,⟨Z2490,(R Z6916 u64 64),Z2490,Z2490⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z3577,Z7777,(R u104 (R u68 Z378 68) 104)⟩,⟨Z1114,Z5014,Z1114,Z1114⟩,⟨(R u68 Z1859 68),Z6186,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2715,(R Z7050 u74 74),Z2715,Z2715⟩⟩,⟨⟨(R u78 Z628 78),Z3829,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1235,(R (R Z5348 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2156,Z6486,Z2156,Z2156⟩,⟨(R Z2881 u64 64),Z7179,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z751,(R (R Z4370 u32 32) u96 96),Z751,Z751⟩,⟨Z1393,(R (R Z5610 u32 32) u96 96),Z1393,Z1393⟩,⟨Z2336,Z6749,Z2336,Z2336⟩,⟨(R u124 Z3096 124),Z7334,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3205 u110 110) u122 122),Z7423,(R u65 Z22 65)⟩,⟨(R u78 Z799 78),(R (R Z4440 u32 32) u96 96),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1470,(R (R Z5636 u32 32) u96 96),Z1470,Z1470⟩,⟨Z2402,Z6824,Z2402,Z2402⟩⟩,⟨⟨(R u65 Z213 65),Z3424,Z7653,(R u65 Z213 65)⟩,⟨(R u4 Z987 4),Z4650,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u65 Z1700 65),Z5994,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2585,Z6957,Z2585,Z2585⟩⟩,⟨⟨Z512,Z3642,Z512,Z512⟩,⟨Z1137,(R (R Z5102 u32 32) u96 96),Z1137,Z1137⟩,⟨(R Z1947 u40 40),Z6298,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u117 Z2747 117),(R Z7086 u74 74),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z3883,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1303,(R (R Z5435 u32 32) u96 96),Z1303,Z1303⟩,⟨Z2221,Z6582,Z2221,Z2221⟩,⟨(R u57 Z2927 57),Z7218,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3246,(R Z7452 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨Z888,(R (R Z4462 u32 32) u96 96),Z888,Z888⟩,⟨Z1499,(R Z5671 u102 102),Z1499,Z1499⟩,⟨Z2431,Z6867,Z2431,Z2431⟩⟩,⟨⟨(R Z303 u39 39),Z3477,Z7695,(R Z303 u39 39)⟩,⟨(R u53 Z1032 53),(R (R Z4924 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1762,Z6070,Z1762,Z1762⟩,⟨Z2649,Z6992,Z2649,Z2649⟩⟩,⟨⟨Z545,Z3739,Z545,Z545⟩,⟨Z1176,(R (R Z5209 u32 32) u96 96),Z1176,Z1176⟩,⟨(R u104 (R u103 Z2065 103) 104),Z6362,(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨(R u53 Z2763 53),(R Z7119 u74 74),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z718,Z4127,Z718,Z718⟩,⟨Z1347,(R (R Z5511 u32 32) u96 96),Z1347,Z1347⟩,⟨Z2243,Z6682,Z2243,Z2243⟩,⟨(R u57 Z2953 57),Z7250,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z3314 u96 96),(R Z7488 u64 64),(R u4 Z154 4)⟩,⟨Z915,(R Z4508 u102 102),Z915,Z915⟩,⟨Z1553,Z5761,Z1553,Z1553⟩,⟨(R u103 Z2447 103),Z6902,(R u103 Z2447 103),(R u103 Z2447 103)⟩⟩,⟨⟨(R u4 Z340 4),Z3534,(R Z7740 u64 64),(R u4 Z340 4)⟩,⟨Z1093,(R (R Z4984 u32 32) u96 96),Z1093,Z1093⟩,⟨Z1818,(R Z6138 u74 74),Z1818,Z1818⟩,⟨(R u124 Z2694 124),Z7029,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u68 Z590 68),Z3794,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1211,Z5276,Z1211,Z1211⟩,⟨(R u121 Z2125 121),Z6422,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2834 117),(R Z7153 u74 74),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z739,(R (R Z4264 u32 32) u96 96),Z739,Z739⟩,⟨Z1378,Z5586,Z1378,Z1378⟩,⟨(R u124 Z2284 124),(R Z6730 u64 64),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u121 Z3037 121),Z7276,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3375,Z7568,(R u68 Z170 68)⟩,⟨Z956,Z4598,Z956,Z956⟩,⟨Z1595,Z5822,Z1595,Z1595⟩,⟨(R u104 Z2500 104),Z6929,(R u104 Z2500 104),(R u104 Z2500 104)⟩⟩,⟨⟨(R u1 Z392 1),Z3583,(R Z7826 u64 64),(R u1 Z392 1)⟩,⟨Z1118,Z5023,Z1118,Z1118⟩,⟨(R u68 Z1864 68),Z6213,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2726 53),(R Z7059 u74 74),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u78 Z633 78),Z3837,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u121 Z1265 121),(R Z5356 u102 102),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2186 u74 74) u122 122),Z6498,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨Z2894,Z7188,Z2894,Z2894⟩⟩,⟨⟨Z755,Z4414,Z755,Z755⟩,⟨(R Z1415 u32 32),(R (R Z5615 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2345 u110 110),Z6756,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u124 (R Z3100 u122 122) 124),(R Z7352 u64 64),(R u124 (R Z3100 u122 122) 124),(R u124 (R Z3100 u122 122) 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u57 (R u53 Z3110 53) 57),(R Z7369 u64 64),(R u1 Z8 1)⟩,⟨Z767,(R (R Z4429 u32 32) u96 96),Z767,Z767⟩,⟨Z1423,(R (R Z5623 u32 32) u96 96),Z1423,Z1423⟩,⟨(R u46 Z2351 46),Z6782,(R u46 Z2351 46),(R u46 Z2351 46)⟩⟩,⟨⟨Z175,Z3385,(R Z7587 u64 64),Z175⟩,⟨Z967,Z4620,Z967,Z967⟩,⟨(R Z1600 u96 96),Z5903,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6935,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z427 65),Z3593,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1123,Z5035,Z1123,Z1123⟩,⟨(R u53 Z1888 53),Z6234,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2735 53),(R Z7070 u74 74),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z639,Z3861,Z639,Z639⟩,⟨(R u121 Z1276 121),Z5382,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2196,(R Z6530 u64 64),Z2196,Z2196⟩,⟨(R u104 Z2902 104),Z7194,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3229,Z7431,(R u65 Z27 65)⟩,⟨(R u65 Z840 65),(R (R Z4445 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1475,(R (R Z5642 u32 32) u96 96),Z1475,Z1475⟩,⟨Z2411,Z6831,Z2411,Z2411⟩⟩,⟨⟨Z228,Z3441,Z7664,Z228⟩,⟨(R u68 Z1004 68),Z4672,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1724,Z6022,Z1724,Z1724⟩,⟨(R Z2607 u122 122),Z6972,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z523,Z3675,Z523,Z523⟩,⟨Z1160,(R (R Z5120 u32 32) u96 96),Z1160,Z1160⟩,⟨(R u104 (R u103 Z2009 103) 104),Z6318,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u117 Z2752 117),(R Z7098 u74 74),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z707,(R (R Z4072 u32 32) u96 96),Z707,Z707⟩,⟨Z1315,(R (R Z5441 u32 32) u96 96),Z1315,Z1315⟩,⟨Z2230,Z6610,Z2230,Z2230⟩,⟨(R u121 Z2937 121),Z7230,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3260,(R Z7460 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨Z894,(R (R Z4467 u32 32) u96 96),Z894,Z894⟩,⟨Z1518,(R Z5686 u102 102),Z1518,Z1518⟩,⟨(R u103 Z2436 103),(R Z6887 u74 74),(R u103 Z2436 103),(R u103 Z2436 103)⟩⟩,⟨⟨Z315,Z3493,(R Z7711 u64 64),Z315⟩,⟨(R u117 Z1059 117),Z4959,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1787 u39 39),(R Z6098 u64 64),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2665,Z7004,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z555 4),Z3756,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1181,Z5228,Z1181,Z1181⟩,⟨Z2083,Z6390,Z2083,Z2083⟩,⟨(R u117 Z2786 117),(R (R Z7127 u64 64) u74 74),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z723,(R Z4142 u102 102),Z723,Z723⟩,⟨Z1364,(R (R Z5516 u32 32) u96 96),Z1364,Z1364⟩,⟨(R Z2267 u60 60),(R Z6708 u64 64),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u57 Z3010 57),Z7260,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3331,Z7510,(R u68 Z159 68)⟩,⟨Z938,Z4560,Z938,Z938⟩,⟨Z1568,Z5777,Z1568,Z1568⟩,⟨Z2461,Z6907,Z2461,Z2461⟩⟩,⟨⟨(R u68 Z365 68),Z3550,(R Z7753 u64 64),(R u68 Z365 68)⟩,⟨Z1103,(R (R Z4990 u32 32) u96 96),Z1103,Z1103⟩,⟨(R u4 Z1834 4),(R Z6164 u74 74),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u124 Z2703 124),(R Z7038 u74 74),(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨Z619,Z3803,Z619,Z619⟩,⟨Z1224,(R (R Z5327 u32 32) u96 96),Z1224,Z1224⟩,⟨(R u46 Z2137 46),(R Z6448 u64 64),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u117 Z2845 117),(R Z7165 u74 74),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z744,(R (R Z4317 u32 32) u96 96),Z744,Z744⟩,⟨Z1386,(R (R (R Z5592 u32 32) u96 96) u102 102),Z1386,Z1386⟩,⟨(R u46 Z2299 46),(R Z6737 u74 74),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u124 Z3083 124),(R Z7292 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u121 (R u117 Z3136 117) 121),Z7406,(R u1 Z13 1)⟩,⟨(R (R Z782 u14 14) u32 32),(R (R Z4433 u32 32) u96 96),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R u124 Z1435 124),(R (R Z5627 u32 32) u96 96),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u46 Z2359 46),(R Z6792 u64 64),(R u46 Z2359 46),(R u46 Z2359 46)⟩⟩,⟨⟨(R u1 Z192 1),Z3412,Z7603,(R u1 Z192 1)⟩,⟨(R u4 Z973 4),Z4628,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1604 u96 96),Z5962,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6941,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z436 u74 74),Z3601,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1127,Z5053,Z1127,Z1127⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6258,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2739 117),(R Z7075 u74 74),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z680 78),Z3874,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1282,Z5396,Z1282,Z1282⟩,⟨Z2210,Z6544,Z2210,Z2210⟩,⟨Z2907,Z7200,Z2907,Z2907⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3233 u64 64),Z7436,(R u65 Z31 65)⟩,⟨(R u65 Z851 65),(R (R Z4450 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1485,(R (R Z5648 u32 32) u96 96),Z1485,Z1485⟩,⟨Z2420,(R Z6838 u64 64),Z2420,Z2420⟩⟩,⟨⟨(R Z254 u14 14),Z3447,Z7671,(R Z254 u14 14)⟩,⟨(R u68 Z1012 68),Z4692,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1738,Z6034,Z1738,Z1738⟩,⟨Z2613,Z6979,Z2613,Z2613⟩⟩,⟨⟨Z532,Z3726,Z532,Z532⟩,⟨Z1164,(R (R Z5125 u32 32) u96 96),Z1164,Z1164⟩,⟨(R u104 (R u103 Z2013 103) 104),Z6338,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u53 Z2756 53),(R Z7109 u74 74),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z711,Z4092,Z711,Z711⟩,⟨(R Z1336 u122 122),(R Z5449 u102 102),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2236,(R Z6628 u64 64),Z2236,Z2236⟩,⟨(R u121 Z2941 121),Z7236,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3292,Z7469,(R u68 (R u65 Z116 65) 68)⟩,⟨Z901,(R Z4478 u102 102),Z901,Z901⟩,⟨Z1533,(R Z5692 u102 102),Z1533,Z1533⟩,⟨Z2440,(R Z6892 u74 74),Z2440,Z2440⟩⟩,⟨⟨(R u103 Z322 103),Z3501,(R Z7731 u64 64),(R u103 Z322 103)⟩,⟨(R u117 Z1067 117),Z4972,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z1796 103),(R Z6112 u74 74),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2670,Z7009,Z2670,Z2670⟩⟩,⟨⟨(R u4 Z563 4),Z3778,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1195,(R (R Z5239 u32 32) u96 96),Z1195,Z1195⟩,⟨(R u57 Z2102 57),Z6402,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2807 53),(R Z7135 u74 74),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z732,(R (R Z4201 u32 32) u96 96),Z732,Z732⟩,⟨Z1370,(R Z5522 u102 102),Z1370,Z1370⟩,⟨Z2273,Z6714,Z2273,Z2273⟩,⟨(R u57 Z3014 57),Z7265,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3352,(R Z7521 u64 64),(R u68 Z163 68)⟩,⟨Z944,Z4568,Z944,Z944⟩,⟨Z1572,Z5796,Z1572,Z1572⟩,⟨Z2487,Z6912,Z2487,Z2487⟩⟩,⟨⟨(R u68 Z372 68),Z3568,(R Z7768 u64 64),(R u68 Z372 68)⟩,⟨Z1108,(R Z5000 u102 102),Z1108,Z1108⟩,⟨(R u68 Z1853 68),Z6174,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u124 Z2707 124),(R Z7044 u74 74),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R Z623 u14 14),Z3826,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R Z1232 u96 96),(R (R Z5344 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u46 Z2149 46),Z6466,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z2859,(R (R Z7172 u64 64) u74 74),Z2859,Z2859⟩⟩,⟨⟨Z748,Z4346,Z748,Z748⟩,⟨Z1390,(R (R (R Z5597 u32 32) u96 96) u102 102),Z1390,Z1390⟩,⟨Z2321,(R Z6743 u74 74),Z2321,Z2321⟩,⟨(R u124 Z3087 124),Z7305,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u46 Z3177 46),Z7420,(R u1 Z18 1)⟩,⟨(R u78 Z786 78),(R (R Z4437 u32 32) u96 96),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1450,(R (R Z5632 u32 32) u96 96),Z1450,Z1450⟩,⟨(R u46 (R Z2370 u14 14) 46),Z6810,(R u46 (R Z2370 u14 14) 46),(R u46 (R Z2370 u14 14) 46)⟩⟩,⟨⟨(R u65 Z207 65),Z3418,(R Z7642 u64 64),(R u65 Z207 65)⟩,⟨(R u4 Z982 4),Z4644,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u65 Z1689 65),Z5978,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2581,Z6947,Z2581,Z2581⟩⟩,⟨⟨(R Z465 u14 14),Z3633,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1132,Z5078,Z1132,Z1132⟩,⟨Z1931,Z6282,Z1931,Z1931⟩,⟨(R u117 Z2743 117),(R (R Z7081 u64 64) u74 74),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u78 (R Z699 u74 74) 78),Z3880,(R u78 (R Z699 u74 74) 78),(R u78 (R Z699 u74 74) 78)⟩,⟨Z1300,(R (R (R Z5431 u32 32) u96 96) u102 102),Z1300,Z1300⟩,⟨Z2217,(R Z6566 u64 64),Z2217,Z2217⟩,⟨(R u57 Z2920 57),Z7208,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3243,(R Z7443 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z882,(R (R Z4455 u32 32) u96 96),Z882,Z882⟩,⟨Z1496,(R Z5664 u102 102),Z1496,Z1496⟩,⟨Z2428,Z6851,Z2428,Z2428⟩⟩,⟨⟨(R Z277 u102 102),Z3470,Z7685,(R Z277 u102 102)⟩,⟨Z1018,Z4718,Z1018,Z1018⟩,⟨Z1752,Z6050,Z1752,Z1752⟩,⟨Z2639,Z6989,Z2639,Z2639⟩⟩,⟨⟨Z541,Z3732,Z541,Z541⟩,⟨Z1172,Z5179,Z1172,Z1172⟩,⟨(R u104 (R u103 Z2061 103) 104),Z6350,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R u53 Z2760 53),(R Z7115 u74 74),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z715,Z4118,Z715,Z715⟩,⟨(R (R Z1340 u74 74) u122 122),Z5493,(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨Z2240,(R Z6650 u64 64),Z2240,Z2240⟩,⟨(R (R u121 Z2945 121) u122 122),Z7246,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R u124 Z3301 124),(R Z7482 u64 64),(R u4 Z146 4)⟩,⟨Z911,(R Z4488 u102 102),Z911,Z911⟩,⟨(R u78 Z1545 78),Z5756,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u103 Z2444 103),(R Z6899 u74 74),(R u103 Z2444 103),(R u103 Z2444 103)⟩⟩,⟨⟨Z334,Z3527,Z7736,Z334⟩,⟨Z1087,(R (R Z4981 u32 32) u96 96),Z1087,Z1087⟩,⟨Z1805,(R Z6126 u74 74),Z1805,Z1805⟩,⟨(R Z2691 u60 60),Z7020,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u68 Z580 68),Z3786,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1207 u32 32),(R (R Z5243 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2119 121),Z6414,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u53 Z2819 53),(R Z7142 u74 74),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z736,Z4220,Z736,Z736⟩,⟨Z1375,Z5571,Z1375,Z1375⟩,⟨(R u124 Z2280 124),Z6723,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7271 u64 64),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3359,(R Z7545 u64 64),(R u68 Z167 68)⟩,⟨Z950,Z4590,Z950,Z950⟩,⟨Z1592,Z5802,Z1592,Z1592⟩,⟨(R u104 Z2497 104),Z6917,(R u104 Z2497 104),(R u104 Z2497 104)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z3579,Z7788,(R u104 (R u68 Z379 68) 104)⟩,⟨Z1115,Z5019,Z1115,Z1115⟩,⟨(R u68 Z1860 68),Z6194,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2721 53),(R Z7051 u74 74),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u78 Z629 78),Z3830,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u57 Z1239 57),(R (R Z5350 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2164,(R Z6490 u64 64),Z2164,Z2164⟩,⟨(R (R Z2883 u40 40) u64 64),Z7180,(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨Z752,(R (R Z4372 u32 32) u96 96),Z752,Z752⟩,⟨Z1394,(R (R Z5611 u32 32) u96 96),Z1394,Z1394⟩,⟨Z2339,Z6752,Z2339,Z2339⟩,⟨(R u124 Z3097 124),Z7340,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3206 u122 122),Z7425,(R u65 Z23 65)⟩,⟨(R Z809 u96 96),(R (R Z4441 u32 32) u96 96),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1471,(R (R Z5637 u32 32) u96 96),Z1471,Z1471⟩,⟨Z2404,Z6826,Z2404,Z2404⟩⟩,⟨⟨(R u65 Z214 65),Z3425,Z7657,(R u65 Z214 65)⟩,⟨(R u4 Z989 4),Z4652,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u65 Z1703 65),Z5998,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2598,Z6961,Z2598,Z2598⟩⟩,⟨⟨Z514,Z3644,Z514,Z514⟩,⟨Z1146,(R (R (R Z5115 u32 32) u96 96) u102 102),Z1146,Z1146⟩,⟨(R u104 (R u103 Z2004 103) 104),Z6302,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R u117 Z2748 117),(R Z7090 u74 74),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u110 110),Z3884,(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R u78 (R Z703 u74 74) 78) u110 110)⟩,⟨Z1305,(R (R Z5436 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2222,Z6590,Z2222,Z2222⟩,⟨(R u57 Z2928 57),Z7220,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3247,Z7453,(R u68 (R u65 Z62 65) 68)⟩,⟨Z889,(R (R Z4463 u32 32) u96 96),Z889,Z889⟩,⟨Z1500,(R Z5675 u102 102),Z1500,Z1500⟩,⟨(R u103 Z2432 103),(R Z6868 u64 64),(R u103 Z2432 103),(R u103 Z2432 103)⟩⟩,⟨⟨(R Z304 u39 39),Z3486,(R Z7696 u64 64),(R Z304 u39 39)⟩,⟨(R u53 Z1038 53),(R Z4925 u102 102),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1763 u102 102),Z6074,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2659,Z6998,Z2659,Z2659⟩⟩,⟨⟨Z546,Z3741,Z546,Z546⟩,⟨Z1177,(R Z5210 u102 102),Z1177,Z1177⟩,⟨(R u104 (R u103 Z2066 103) 104),Z6366,(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨(R u117 Z2780 117),(R Z7120 u74 74),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z719,Z4128,Z719,Z719⟩,⟨Z1349,(R (R Z5512 u32 32) u96 96),Z1349,Z1349⟩,⟨Z2247,(R Z6686 u64 64),Z2247,Z2247⟩,⟨(R u57 Z2954 57),Z7252,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3317,Z7491,(R u4 Z155 4)⟩,⟨Z916,(R Z4510 u102 102),Z916,Z916⟩,⟨Z1564,Z5762,Z1564,Z1564⟩,⟨Z2450,Z6903,Z2450,Z2450⟩⟩,⟨⟨(R u4 Z345 4),Z3540,Z7743,(R u4 Z345 4)⟩,⟨Z1097,(R (R Z4985 u32 32) u96 96),Z1097,Z1097⟩,⟨(R u4 Z1822 4),(R Z6142 u74 74),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u124 Z2697 124),Z7034,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u68 Z592 68),Z3795,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1212,Z5297,Z1212,Z1212⟩,⟨(R u121 Z2126 121),Z6430,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7155 u74 74),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨Z740,(R Z4266 u102 102),Z740,Z740⟩,⟨Z1379,(R (R (R Z5588 u32 32) u96 96) u102 102),Z1379,Z1379⟩,⟨(R u124 Z2285 124),(R Z6731 u74 74),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u121 Z3038 121),Z7284,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3376,Z7576,(R u68 Z171 68)⟩,⟨Z958,Z4600,Z958,Z958⟩,⟨Z1596,Z5823,Z1596,Z1596⟩,⟨(R Z2503 u110 110),Z6930,(R Z2503 u110 110),(R Z2503 u110 110)⟩⟩,⟨⟨(R u1 Z395 1),Z3585,(R Z7831 u64 64),(R u1 Z395 1)⟩,⟨Z1119,Z5028,Z1119,Z1119⟩,⟨Z1871,Z6214,Z1871,Z1871⟩,⟨(R u53 Z2728 53),(R Z7065 u74 74),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u78 Z634 78),Z3839,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u121 Z1268 121),(R Z5357 u102 102),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2187 u74 74) u110 110) u122 122),Z6502,(R (R (R Z2187 u74 74) u110 110) u122 122),(R (R (R Z2187 u74 74) u110 110) u122 122)⟩,⟨(R u104 Z2897 104),Z7190,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z756,(R (R (R Z4421 u32 32) u96 96) u102 102),Z756,Z756⟩,⟨(R Z1418 u60 60),(R (R Z5616 u32 32) u96 96),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R Z2346 u110 110),Z6761,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u124 (R Z3101 u122 122) 124),Z7353,(R u124 (R Z3101 u122 122) 124),(R u124 (R Z3101 u122 122) 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u57 (R u53 Z3116 53) 57),Z7399,(R u1 Z9 1)⟩,⟨(R (R Z779 u14 14) u32 32),(R (R Z4430 u32 32) u96 96),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u124 Z1424 124),(R (R Z5624 u32 32) u96 96),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u46 Z2353 46),Z6785,(R u46 Z2353 46),(R u46 Z2353 46)⟩⟩,⟨⟨(R u1 Z176 1),Z3386,Z7588,(R u1 Z176 1)⟩,⟨Z968,Z4622,Z968,Z968⟩,⟨(R Z1601 u96 96),Z5947,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6936,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z428 65),Z3594,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1124,Z5040,Z1124,Z1124⟩,⟨(R u53 Z1891 53),Z6238,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2736 53),(R Z7071 u74 74),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z640,Z3866,Z640,Z640⟩,⟨(R u121 Z1277 121),Z5383,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2198,(R Z6532 u64 64),Z2198,Z2198⟩,⟨Z2903,Z7195,Z2903,Z2903⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3230,Z7432,(R u65 Z28 65)⟩,⟨(R u65 Z843 65),(R (R Z4446 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1476,(R (R Z5643 u32 32) u96 96),Z1476,Z1476⟩,⟨Z2413,Z6834,Z2413,Z2413⟩⟩,⟨⟨Z244,Z3443,Z7665,Z244⟩,⟨(R u68 Z1006 68),Z4674,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1729,(R Z6026 u64 64),Z1729,Z1729⟩,⟨(R Z2608 u122 122),Z6973,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨Z526,Z3719,Z526,Z526⟩,⟨Z1161,(R (R Z5121 u32 32) u96 96),Z1161,Z1161⟩,⟨(R u104 (R u103 Z2010 103) 104),Z6322,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨Z2753,(R Z7102 u74 74),Z2753,Z2753⟩⟩,⟨⟨Z708,Z4088,Z708,Z708⟩,⟨Z1316,(R (R Z5442 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2233,Z6618,Z2233,Z2233⟩,⟨(R u121 Z2938 121),Z7231,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3261,Z7461,(R u4 (R u1 Z91 1) 4)⟩,⟨Z895,(R (R Z4468 u32 32) u96 96),Z895,Z895⟩,⟨(R (R Z1526 u14 14) u32 32),(R Z5687 u102 102),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2437,(R Z6888 u74 74),Z2437,Z2437⟩⟩,⟨⟨(R u103 Z316 103),Z3495,Z7725,(R u103 Z316 103)⟩,⟨(R u117 Z1062 117),Z4960,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1788 u39 39),(R Z6100 u64 64),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2666,Z7006,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z557 4),Z3763,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1182,(R (R (R Z5235 u32 32) u96 96) u102 102),Z1182,Z1182⟩,⟨(R u57 Z2086 57),Z6394,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2788 117),(R Z7128 u74 74),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z724,Z4154,Z724,Z724⟩,⟨Z1367,(R (R Z5517 u32 32) u96 96),Z1367,Z1367⟩,⟨(R Z2268 u60 60),(R Z6710 u64 64),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u57 Z3011 57),Z7262,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3337,(R Z7511 u64 64),(R u68 Z160 68)⟩,⟨Z940,Z4562,Z940,Z940⟩,⟨Z1569,Z5785,Z1569,Z1569⟩,⟨(R u46 Z2467 46),Z6908,(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨(R u68 Z366 68),Z3551,Z7760,(R u68 Z366 68)⟩,⟨Z1104,(R Z4992 u102 102),Z1104,Z1104⟩,⟨(R u4 Z1838 4),(R (R Z6166 u64 64) u74 74),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2704,(R Z7039 u74 74),Z2704,Z2704⟩⟩,⟨⟨(R Z620 u14 14),Z3806,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1229 u96 96),(R (R (R Z5340 u32 32) u96 96) u102 102),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u46 Z2143 46),Z6450,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R (R Z7166 u64 64) u74 74),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨Z745,(R (R Z4318 u32 32) u96 96),Z745,Z745⟩,⟨Z1387,(R (R (R Z5593 u32 32) u96 96) u102 102),Z1387,Z1387⟩,⟨(R u46 Z2304 46),(R Z6739 u74 74),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R u124 Z3084 124),Z7295,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u121 (R u117 Z3142 117) 121),Z7409,(R u1 Z14 1)⟩,⟨(R Z783 u32 32),(R (R Z4434 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u124 Z1436 124),(R (R Z5628 u32 32) u96 96),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u46 Z2360 46),Z6798,(R u46 Z2360 46),(R u46 Z2360 46)⟩⟩,⟨⟨(R u1 Z193 1),Z3413,Z7635,(R u1 Z193 1)⟩,⟨(R u4 Z976 4),Z4630,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1659,Z5966,Z1659,Z1659⟩,⟨Z2560,Z6943,Z2560,Z2560⟩⟩,⟨⟨(R Z461 u14 14),Z3613,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1128,(R (R Z5060 u32 32) u96 96),Z1128,Z1128⟩,⟨(R u117 Z1914 117),Z6262,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2740 117),(R Z7077 u74 74),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z681 78),Z3875,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1288,Z5402,Z1288,Z1288⟩,⟨Z2212,Z6550,Z2212,Z2212⟩,⟨(R u57 Z2914 57),(R Z7201 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3234 u64 64),Z7439,(R u65 Z32 65)⟩,⟨(R u65 Z854 65),(R (R Z4452 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1487,(R (R Z5649 u32 32) u96 96),Z1487,Z1487⟩,⟨(R Z2423 u39 39),Z6839,(R Z2423 u39 39),(R Z2423 u39 39)⟩⟩,⟨⟨(R u78 Z256 78),Z3462,(R Z7672 u64 64),(R u78 Z256 78)⟩,⟨(R u68 Z1013 68),Z4694,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1740,Z6038,Z1740,Z1740⟩,⟨Z2623,Z6980,Z2623,Z2623⟩⟩,⟨⟨Z535,Z3727,Z535,Z535⟩,⟨Z1165,(R (R Z5126 u32 32) u96 96),Z1165,Z1165⟩,⟨(R u103 Z2018 103),Z6342,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2757 53),(R Z7110 u74 74),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z712,Z4094,Z712,Z712⟩,⟨(R (R Z1337 u74 74) u122 122),Z5464,(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨Z2237,Z6634,Z2237,Z2237⟩,⟨(R u121 Z2942 121),(R Z7237 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3293,Z7472,(R u68 (R u65 Z117 65) 68)⟩,⟨Z903,(R Z4480 u102 102),Z903,Z903⟩,⟨(R u78 Z1534 78),Z5753,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u103 Z2441 103),(R Z6893 u74 74),(R u103 Z2441 103),(R u103 Z2441 103)⟩⟩,⟨⟨(R u103 Z323 103),Z3503,(R Z7732 u64 64),(R u103 Z323 103)⟩,⟨(R u117 Z1069 117),Z4975,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1799,(R Z6114 u74 74),Z1799,Z1799⟩,⟨Z2673,Z7013,Z2673,Z2673⟩⟩,⟨⟨(R u4 Z564 4),Z3780,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1198,(R (R Z5240 u32 32) u96 96),Z1198,Z1198⟩,⟨(R u121 Z2112 121),Z6406,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u53 Z2808 53),(R (R Z7136 u64 64) u74 74),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z733,(R (R Z4202 u32 32) u96 96),Z733,Z733⟩,⟨Z1372,Z5542,Z1372,Z1372⟩,⟨(R u124 Z2274 124),Z6716,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u57 Z3015 57),Z7267,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3353,Z7522,(R u68 Z164 68)⟩,⟨Z945,Z4584,Z945,Z945⟩,⟨Z1573,Z5798,Z1573,Z1573⟩,⟨(R u104 Z2488 104),Z6914,(R u104 Z2488 104),(R u104 Z2488 104)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z3574,Z7771,(R u104 (R u68 Z373 68) 104)⟩,⟨Z1110,Z5012,Z1110,Z1110⟩,⟨(R u68 Z1854 68),Z6178,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u124 Z2709 124),(R Z7046 u74 74),(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u78 Z626 78),Z3827,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R Z1233 u96 96),(R (R Z5345 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2151,Z6474,Z2151,Z2151⟩,⟨Z2866,Z7173,Z2866,Z2866⟩⟩,⟨⟨Z749,Z4362,Z749,Z749⟩,⟨Z1391,(R (R Z5608 u32 32) u96 96),Z1391,Z1391⟩,⟨Z2332,(R Z6746 u74 74),Z2332,Z2332⟩,⟨(R u124 Z3088 124),(R Z7306 u64 64),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3180 u64 64),Z7421,(R u65 Z20 65)⟩,⟨(R u78 Z788 78),(R (R Z4438 u32 32) u96 96),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1459,(R (R Z5633 u32 32) u96 96),Z1459,Z1459⟩,⟨(R u46 (R Z2371 u14 14) 46),Z6821,(R u46 (R Z2371 u14 14) 46),(R u46 (R Z2371 u14 14) 46)⟩⟩,⟨⟨(R u65 Z208 65),Z3420,Z7643,(R u65 Z208 65)⟩,⟨(R u4 Z984 4),Z4646,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u65 Z1692 65),Z5982,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2582,Z6949,Z2582,Z2582⟩⟩,⟨⟨(R Z466 u14 14),Z3637,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1134,Z5080,Z1134,Z1134⟩,⟨(R u46 Z1933 46),Z6286,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u117 Z2744 117),(R Z7083 u74 74),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),Z3881,(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨Z1301,(R (R Z5433 u32 32) u96 96),Z1301,Z1301⟩,⟨Z2219,(R Z6568 u64 64),Z2219,Z2219⟩,⟨(R u57 Z2921 57),Z7212,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3244,Z7448,(R u4 (R u1 Z37 1) 4)⟩,⟨Z885,(R (R Z4456 u32 32) u96 96),Z885,Z885⟩,⟨Z1497,(R Z5666 u102 102),Z1497,Z1497⟩,⟨(R u103 Z2429 103),Z6861,(R u103 Z2429 103),(R u103 Z2429 103)⟩⟩,⟨⟨Z281,Z3471,(R Z7686 u64 64),Z281⟩,⟨Z1023,Z4730,Z1023,Z1023⟩,⟨(R Z1760 u102 102),Z6054,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2646,Z6990,Z2646,Z2646⟩⟩,⟨⟨Z543,Z3735,Z543,Z543⟩,⟨Z1174,(R (R Z5195 u32 32) u96 96),Z1174,Z1174⟩,⟨(R u104 (R u103 Z2062 103) 104),Z6354,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R u53 Z2761 53),(R Z7116 u74 74),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z716,Z4120,Z716,Z716⟩,⟨Z1341,Z5494,Z1341,Z1341⟩,⟨Z2241,(R Z6652 u64 64),Z2241,Z2241⟩,⟨(R u57 Z2951 57),(R Z7247 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R u124 Z3302 124),Z7486,(R u4 Z152 4)⟩,⟨Z913,(R Z4490 u102 102),Z913,Z913⟩,⟨(R u78 Z1546 78),Z5757,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u103 Z2445 103),(R (R Z6900 u64 64) u74 74),(R u103 Z2445 103),(R u103 Z2445 103)⟩⟩,⟨⟨(R u4 Z335 4),Z3530,Z7738,(R u4 Z335 4)⟩,⟨Z1088,(R (R Z4982 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u103 Z1808 103),(R Z6130 u74 74),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2692 u60 60),(R Z7021 u64 64),(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u68 Z581 68),Z3787,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1208 u32 32),(R (R Z5245 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2121 121),Z6416,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2821 53),(R Z7143 u74 74),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z737,Z4250,Z737,Z737⟩,⟨Z1376,Z5572,Z1376,Z1376⟩,⟨Z2281,Z6724,Z2281,Z2281⟩,⟨(R u124 (R u121 Z3029 121) 124),Z7273,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3372,(R Z7551 u64 64),(R u68 Z168 68)⟩,⟨Z952,Z4592,Z952,Z952⟩,⟨Z1593,Z5817,Z1593,Z1593⟩,⟨(R u104 Z2498 104),Z6920,(R u104 Z2498 104),(R u104 Z2498 104)⟩⟩,⟨⟨Z387,Z3581,(R Z7795 u64 64),Z387⟩,⟨Z1116,Z5021,Z1116,Z1116⟩,⟨(R u104 (R u68 Z1862 68) 104),Z6202,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u53 Z2722 53),(R (R Z7052 u64 64) u74 74),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u78 Z631 78),Z3833,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u57 Z1242 57),(R (R Z5351 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z6492 u64 64),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u104 Z2891 104),Z7185,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z753,(R Z4374 u102 102),Z753,Z753⟩,⟨Z1396,(R (R Z5612 u32 32) u96 96),Z1396,Z1396⟩,⟨(R Z2342 u110 110),Z6753,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u124 Z3098 124),(R Z7342 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3207 u110 110) u122 122),Z7426,(R u65 Z24 65)⟩,⟨Z811,(R (R Z4442 u32 32) u96 96),Z811,Z811⟩,⟨Z1472,(R (R Z5638 u32 32) u96 96),Z1472,Z1472⟩,⟨Z2405,Z6827,Z2405,Z2405⟩⟩,⟨⟨(R u65 Z218 65),Z3427,Z7658,(R u65 Z218 65)⟩,⟨(R u4 Z990 4),Z4666,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1706,Z6002,Z1706,Z1706⟩,⟨Z2599,Z6964,Z2599,Z2599⟩⟩,⟨⟨Z515,Z3647,Z515,Z515⟩,⟨Z1151,(R (R Z5117 u32 32) u96 96),Z1151,Z1151⟩,⟨(R u104 (R u103 Z2005 103) 104),Z6306,(R u104 (R u103 Z2005 103) 104),(R u104 (R u103 Z2005 103) 104)⟩,⟨(R u117 Z2749 117),(R Z7093 u74 74),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),Z3885,(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨Z1310,(R (R Z5437 u32 32) u96 96),Z1310,Z1310⟩,⟨Z2224,Z6594,Z2224,Z2224⟩,⟨(R u57 Z2929 57),Z7227,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3257,Z7456,(R u68 (R u65 Z64 65) 68)⟩,⟨Z890,(R (R Z4464 u32 32) u96 96),Z890,Z890⟩,⟨Z1505,(R Z5680 u102 102),Z1505,Z1505⟩,⟨Z2433,(R Z6884 u74 74),Z2433,Z2433⟩⟩,⟨⟨(R Z306 u39 39),Z3488,Z7703,(R Z306 u39 39)⟩,⟨(R u117 Z1053 117),(R (R Z4939 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1764 u102 102),Z6082,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2660,(R Z7000 u64 64),Z2660,Z2660⟩⟩,⟨⟨(R u4 Z548 4),Z3743,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1178,Z5215,Z1178,Z1178⟩,⟨(R u104 Z2073 104),Z6370,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u117 Z2781 117),(R Z7123 u74 74),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z720,(R (R Z4137 u32 32) u96 96),Z720,Z720⟩,⟨Z1355,(R (R Z5513 u32 32) u96 96),Z1355,Z1355⟩,⟨Z2253,(R Z6688 u64 64),Z2253,Z2253⟩,⟨(R u57 Z2955 57),Z7254,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3319,Z7492,(R u4 Z156 4)⟩,⟨Z917,Z4554,Z917,Z917⟩,⟨Z1565,Z5766,Z1565,Z1565⟩,⟨Z2454,Z6904,Z2454,Z2454⟩⟩,⟨⟨(R u4 Z346 4),Z3546,(R Z7747 u64 64),(R u4 Z346 4)⟩,⟨Z1098,(R (R Z4986 u32 32) u96 96),Z1098,Z1098⟩,⟨(R u4 Z1827 4),(R Z6150 u74 74),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2699,(R Z7035 u64 64),Z2699,Z2699⟩⟩,⟨⟨(R Z595 u74 74),Z3799,(R Z595 u74 74),(R Z595 u74 74)⟩,⟨Z1215,(R (R Z5314 u32 32) u96 96),Z1215,Z1215⟩,⟨(R u121 Z2128 121),Z6438,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2836 117),(R Z7156 u74 74),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z741,Z4278,Z741,Z741⟩,⟨Z1381,(R (R (R Z5589 u32 32) u96 96) u102 102),Z1381,Z1381⟩,⟨(R u124 Z2287 124),(R Z6733 u74 74),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u121 Z3039 121),(R Z7286 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3378,(R Z7577 u64 64),(R u68 Z172 68)⟩,⟨Z961,Z4602,Z961,Z961⟩,⟨Z1597,Z5838,Z1597,Z1597⟩,⟨Z2507,(R Z6931 u64 64),Z2507,Z2507⟩⟩,⟨⟨(R u1 Z396 1),Z3586,(R Z7847 u64 64),(R u1 Z396 1)⟩,⟨Z1120,Z5029,Z1120,Z1120⟩,⟨(R u53 Z1877 53),Z6222,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2729 53),(R Z7066 u74 74),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z635 78),Z3840,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u121 Z1270 121),(R Z5361 u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2188 u74 74) u110 110) u122 122),Z6506,(R (R (R Z2188 u74 74) u110 110) u122 122),(R (R (R Z2188 u74 74) u110 110) u122 122)⟩,⟨Z2898,Z7191,Z2898,Z2898⟩⟩,⟨⟨Z757,(R (R (R Z4422 u32 32) u96 96) u102 102),Z757,Z757⟩,⟨(R (R Z1419 u32 32) u60 60),(R (R Z5617 u32 32) u96 96),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2347,Z6762,Z2347,Z2347⟩,⟨(R u124 (R Z3102 u122 122) 124),(R Z7361 u64 64),(R u124 (R Z3102 u122 122) 124),(R u124 (R Z3102 u122 122) 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u57 (R u53 Z3122 53) 57),Z7400,(R u1 Z11 1)⟩,⟨(R Z780 u14 14),(R (R Z4431 u32 32) u96 96),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u124 Z1429 124),(R (R Z5625 u32 32) u96 96),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u46 Z2354 46),Z6788,(R u46 Z2354 46),(R u46 Z2354 46)⟩⟩,⟨⟨(R u1 Z180 1),Z3388,(R Z7596 u64 64),(R u1 Z180 1)⟩,⟨Z969,Z4624,Z969,Z969⟩,⟨(R Z1602 u96 96),Z5954,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6937,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z430 65),Z3595,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1125,Z5041,Z1125,Z1125⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6242,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2737 117),(R Z7073 u74 74),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z641,Z3868,Z641,Z641⟩,⟨(R u121 Z1279 121),Z5389,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2200,Z6538,Z2200,Z2200⟩,⟨(R u104 Z2904 104),Z7197,(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3231,(R Z7433 u64 64),(R u65 Z29 65)⟩,⟨(R u65 Z845 65),(R (R Z4448 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1479,(R (R Z5645 u32 32) u96 96),Z1479,Z1479⟩,⟨Z2414,Z6836,Z2414,Z2414⟩⟩,⟨⟨(R Z249 u14 14),Z3445,(R Z7666 u64 64),(R Z249 u14 14)⟩,⟨(R u68 Z1008 68),Z4676,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1734,(R Z6028 u64 64),Z1734,Z1734⟩,⟨(R Z2610 u122 122),Z6975,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨Z529,Z3722,Z529,Z529⟩,⟨Z1162,(R (R Z5122 u32 32) u96 96),Z1162,Z1162⟩,⟨(R u104 (R u103 Z2011 103) 104),Z6330,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨(R u53 Z2754 53),(R Z7105 u74 74),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z709,Z4089,Z709,Z709⟩,⟨Z1319,(R Z5446 u102 102),Z1319,Z1319⟩,⟨Z2234,Z6622,Z2234,Z2234⟩,⟨(R u121 Z2939 121),Z7233,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3263,Z7465,(R u4 (R u1 Z92 1) 4)⟩,⟨Z897,(R Z4474 u102 102),Z897,Z897⟩,⟨Z1531,(R Z5689 u102 102),Z1531,Z1531⟩,⟨(R u103 Z2438 103),(R Z6889 u74 74),(R u103 Z2438 103),(R u103 Z2438 103)⟩⟩,⟨⟨(R u103 Z317 103),Z3498,(R Z7726 u64 64),(R u103 Z317 103)⟩,⟨(R u117 Z1064 117),(R (R Z4966 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1789,(R Z6102 u74 74),Z1789,Z1789⟩,⟨Z2667,Z7007,Z2667,Z2667⟩⟩,⟨⟨(R u4 Z560 4),Z3775,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1186,(R (R Z5237 u32 32) u96 96),Z1186,Z1186⟩,⟨(R u57 Z2089 57),(R Z6398 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2805 u102 102),(R Z7129 u74 74),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z725,Z4186,Z725,Z725⟩,⟨Z1368,(R (R Z5519 u32 32) u96 96),Z1368,Z1368⟩,⟨Z2269,(R Z6712 u64 64),Z2269,Z2269⟩,⟨(R u57 Z3012 57),Z7263,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3341,Z7512,(R u68 Z161 68)⟩,⟨Z941,Z4564,Z941,Z941⟩,⟨Z1570,Z5789,Z1570,Z1570⟩,⟨(R u104 Z2485 104),Z6909,(R u104 Z2485 104),(R u104 Z2485 104)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z3563,(R Z7762 u64 64),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1105,(R Z4994 u102 102),Z1105,Z1105⟩,⟨(R u68 Z1848 68),(R (R Z6168 u64 64) u74 74),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2705,(R Z7041 u74 74),Z2705,Z2705⟩⟩,⟨⟨(R Z621 u14 14),Z3809,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1230 u96 96),(R (R Z5342 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2145,Z6462,Z2145,Z2145⟩,⟨(R u117 Z2847 117),(R Z7170 u74 74),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z746,(R (R Z4319 u32 32) u96 96),Z746,Z746⟩,⟨Z1388,(R (R (R Z5594 u32 32) u96 96) u102 102),Z1388,Z1388⟩,⟨Z2306,(R Z6740 u74 74),Z2306,Z2306⟩,⟨(R u124 Z3085 124),Z7298,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u121 (R u117 Z3148 117) 121),(R Z7410 u64 64),(R u1 Z15 1)⟩,⟨(R (R Z784 u14 14) u32 32),(R (R Z4435 u32 32) u96 96),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R Z1441 u96 96),(R (R Z5630 u32 32) u96 96),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u46 Z2362 46),Z6804,(R u46 Z2362 46),(R u46 Z2362 46)⟩⟩,⟨⟨(R u65 Z202 65),Z3415,Z7640,(R u65 Z202 65)⟩,⟨(R u4 Z978 4),Z4634,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u1 Z1663 1),Z5970,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,Z6944,Z2576,Z2576⟩⟩,⟨⟨(R Z462 u14 14),Z3620,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1129,(R (R Z5075 u32 32) u96 96),Z1129,Z1129⟩,⟨(R u117 Z1917 117),Z6266,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2741 117),(R Z7079 u74 74),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z686 78),Z3876,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1293,(R (R Z5418 u32 32) u96 96),Z1293,Z1293⟩,⟨Z2215,Z6562,Z2215,Z2215⟩,⟨(R u57 Z2917 57),Z7202,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3235 u64 64),Z7441,(R u65 Z33 65)⟩,⟨Z859,(R (R Z4453 u32 32) u96 96),Z859,Z859⟩,⟨Z1490,(R (R Z5652 u32 32) u96 96),Z1490,Z1490⟩,⟨(R Z2425 u39 39),(R Z6847 u64 64),(R Z2425 u39 39),(R Z2425 u39 39)⟩⟩,⟨⟨(R u78 Z262 78),Z3467,Z7679,(R u78 Z262 78)⟩,⟨(R u68 Z1015 68),Z4704,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1741,Z6042,Z1741,Z1741⟩,⟨Z2634,(R Z6981 u64 64),Z2634,Z2634⟩⟩,⟨⟨Z538,Z3729,Z538,Z538⟩,⟨Z1166,(R Z5130 u102 102),Z1166,Z1166⟩,⟨(R u103 Z2021 103),(R Z6346 u64 64),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2758 53),(R Z7111 u74 74),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z713,Z4096,Z713,Z713⟩,⟨(R (R Z1338 u74 74) u122 122),Z5472,(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨Z2238,Z6642,Z2238,Z2238⟩,⟨(R u121 Z2943 121),Z7240,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R u124 Z3295 124),(R Z7473 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z905,(R Z4482 u102 102),Z905,Z905⟩,⟨(R u78 Z1536 78),Z5754,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u103 Z2442 103),(R Z6896 u74 74),(R u103 Z2442 103),(R u103 Z2442 103)⟩⟩,⟨⟨(R u103 Z327 103),Z3505,Z7733,(R u103 Z327 103)⟩,⟨Z1070,Z4977,Z1070,Z1070⟩,⟨(R u103 Z1802 103),(R Z6118 u74 74),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2678,Z7014,Z2678,Z2678⟩⟩,⟨⟨(R u4 Z566 4),Z3783,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1203 u32 32),(R (R Z5241 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2115 121),Z6410,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u53 Z2810 53),(R Z7137 u74 74),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z734,(R (R Z4203 u32 32) u96 96),Z734,Z734⟩,⟨Z1373,Z5544,Z1373,Z1373⟩,⟨(R u124 Z2276 124),Z6719,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7269,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3355,(R Z7530 u64 64),(R u68 Z165 68)⟩,⟨Z947,Z4586,Z947,Z947⟩,⟨Z1590,Z5800,Z1590,Z1590⟩,⟨(R u104 Z2489 104),Z6915,(R u104 Z2489 104),(R u104 Z2489 104)⟩⟩,⟨⟨(R u68 Z377 68),Z3575,Z7773,(R u68 Z377 68)⟩,⟨Z1113,Z5013,Z1113,Z1113⟩,⟨(R u104 (R u68 Z1857 68) 104),Z6182,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u124 Z2710 124),(R Z7048 u74 74),(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u78 Z627 78),Z3828,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R Z1234 u96 96),(R (R Z5346 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u46 Z2154 46),Z6482,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R (R Z2880 u40 40) u64 64),Z7176,(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨Z750,(R (R Z4369 u32 32) u96 96),Z750,Z750⟩,⟨Z1392,(R (R Z5609 u32 32) u96 96),Z1392,Z1392⟩,⟨Z2334,(R (R Z6747 u64 64) u74 74),Z2334,Z2334⟩,⟨(R u124 Z3095 124),Z7330,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3199,(R Z7422 u64 64),(R u65 Z21 65)⟩,⟨(R u78 Z797 78),(R (R Z4439 u32 32) u96 96),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1469,(R (R Z5634 u32 32) u96 96),Z1469,Z1469⟩,⟨Z2401,Z6822,Z2401,Z2401⟩⟩,⟨⟨(R u65 Z212 65),Z3422,(R Z7651 u64 64),(R u65 Z212 65)⟩,⟨(R u4 Z986 4),Z4648,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u65 Z1694 65),Z5986,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2583,Z6952,Z2583,Z2583⟩⟩,⟨⟨Z493,Z3641,Z493,Z493⟩,⟨Z1135,(R (R Z5089 u32 32) u96 96),Z1135,Z1135⟩,⟨(R u46 Z1942 46),Z6294,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2745 117),(R Z7084 u74 74),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u110 110),Z3882,(R (R u78 (R Z701 u74 74) 78) u110 110),(R (R u78 (R Z701 u74 74) 78) u110 110)⟩,⟨Z1302,(R (R Z5434 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2220,Z6570,Z2220,Z2220⟩,⟨(R u57 Z2922 57),Z7213,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3245,Z7450,(R u4 (R u1 Z38 1) 4)⟩,⟨Z887,(R (R Z4461 u32 32) u96 96),Z887,Z887⟩,⟨Z1498,(R Z5670 u102 102),Z1498,Z1498⟩,⟨Z2430,(R Z6862 u64 64),Z2430,Z2430⟩⟩,⟨⟨Z302,Z3472,(R Z7687 u64 64),Z302⟩,⟨(R u53 Z1027 53),(R (R Z4908 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1761 u102 102),Z6058,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2648,(R Z6991 u64 64),Z2648,Z2648⟩⟩,⟨⟨Z544,Z3737,Z544,Z544⟩,⟨Z1175,(R Z5196 u102 102),Z1175,Z1175⟩,⟨(R u104 (R u103 Z2064 103) 104),Z6358,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨(R u53 Z2762 53),(R (R Z7117 u64 64) u74 74),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z717,Z4126,Z717,Z717⟩,⟨Z1346,(R (R (R Z5509 u32 32) u96 96) u102 102),Z1346,Z1346⟩,⟨Z2242,Z6678,Z2242,Z2242⟩,⟨(R u57 Z2952 57),Z7248,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R u124 Z3307 124),(R Z7487 u64 64),(R u4 Z153 4)⟩,⟨Z914,(R Z4506 u102 102),Z914,Z914⟩,⟨(R Z1548 u96 96),Z5759,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2446,Z6901,Z2446,Z2446⟩⟩,⟨⟨(R u4 Z339 4),Z3531,Z7739,(R u4 Z339 4)⟩,⟨Z1090,(R (R Z4983 u32 32) u96 96),Z1090,Z1090⟩,⟨Z1815,(R Z6134 u74 74),Z1815,Z1815⟩,⟨Z2693,Z7028,Z2693,Z2693⟩⟩,⟨⟨(R u68 Z589 68),Z3789,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1209,(R (R Z5246 u32 32) u96 96),Z1209,Z1209⟩,⟨(R u121 Z2123 121),Z6418,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2833 117),(R (R Z7144 u64 64) u74 74),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z738,(R (R Z4262 u32 32) u96 96),Z738,Z738⟩,⟨Z1377,Z5583,Z1377,Z1377⟩,⟨(R u124 Z2282 124),Z6728,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R u121 Z3036 121),Z7275,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3373,Z7567,(R u68 Z169 68)⟩,⟨Z954,Z4594,Z954,Z954⟩,⟨Z1594,Z5821,Z1594,Z1594⟩,⟨Z2499,Z6923,Z2499,Z2499⟩⟩,⟨⟨(R u1 Z389 1),Z3582,(R Z7816 u64 64),(R u1 Z389 1)⟩,⟨Z1117,Z5022,Z1117,Z1117⟩,⟨(R u104 (R u68 Z1863 68) 104),Z6206,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u53 Z2725 53),(R Z7053 u74 74),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z632 78),Z3835,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u57 Z1248 57),(R Z5355 u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2185 u74 74) u110 110) u122 122),Z6494,(R (R (R Z2185 u74 74) u110 110) u122 122),(R (R (R Z2185 u74 74) u110 110) u122 122)⟩,⟨(R u104 Z2893 104),(R Z7187 u64 64),(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨Z754,Z4386,Z754,Z754⟩,⟨Z1397,(R (R Z5613 u32 32) u96 96),Z1397,Z1397⟩,⟨(R Z2344 u110 110),Z6755,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u124 (R Z3099 u122 122) 124),Z7351,(R u124 (R Z3099 u122 122) 124),(R u124 (R Z3099 u122 122) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3209 u110 110) u122 122),Z7427,(R u65 Z25 65)⟩,⟨(R u1 Z814 1),(R (R Z4443 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1473,(R (R Z5639 u32 32) u96 96),Z1473,Z1473⟩,⟨Z2407,(R Z6828 u64 64),Z2407,Z2407⟩⟩,⟨⟨(R u65 Z219 65),Z3428,(R Z7659 u64 64),(R u65 Z219 65)⟩,⟨(R u68 Z999 68),Z4668,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1712,Z6010,Z1712,Z1712⟩,⟨Z2602,(R Z6970 u64 64),Z2602,Z2602⟩⟩,⟨⟨Z517,Z3649,Z517,Z517⟩,⟨Z1156,(R (R Z5118 u32 32) u96 96),Z1156,Z1156⟩,⟨(R u104 (R u103 Z2007 103) 104),Z6310,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R u117 Z2750 117),(R (R Z7094 u64 64) u74 74),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z705,Z3886,Z705,Z705⟩,⟨Z1313,(R (R Z5438 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2225,(R Z6600 u64 64),Z2225,Z2225⟩,⟨(R u121 Z2935 121),Z7228,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3258,Z7458,(R u68 (R u65 Z65 65) 68)⟩,⟨Z891,(R (R Z4465 u32 32) u96 96),Z891,Z891⟩,⟨Z1507,(R Z5681 u102 102),Z1507,Z1507⟩,⟨Z2434,(R Z6885 u74 74),Z2434,Z2434⟩⟩,⟨⟨(R Z307 u39 39),Z3489,(R Z7704 u64 64),(R Z307 u39 39)⟩,⟨(R u117 Z1056 117),(R (R Z4953 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1765,Z6090,Z1765,Z1765⟩,⟨Z2661,Z7001,Z2661,Z2661⟩⟩,⟨⟨(R u4 Z551 4),Z3749,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1179,Z5217,Z1179,Z1179⟩,⟨(R u104 Z2076 104),Z6374,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u117 Z2783 117),(R Z7125 u74 74),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z721,(R (R Z4138 u32 32) u96 96),Z721,Z721⟩,⟨Z1358,(R (R Z5514 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2264,Z6702,Z2264,Z2264⟩,⟨(R u57 Z2956 57),(R Z7256 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3323,(R Z7500 u64 64),(R u4 Z157 4)⟩,⟨Z928,Z4556,Z928,Z928⟩,⟨Z1566,Z5769,Z1566,Z1566⟩,⟨(R u46 Z2455 46),Z6905,(R u46 Z2455 46),(R u46 Z2455 46)⟩⟩,⟨⟨(R u4 Z351 4),Z3547,Z7749,(R u4 Z351 4)⟩,⟨Z1101,(R (R Z4987 u32 32) u96 96),Z1101,Z1101⟩,⟨(R u4 Z1828 4),(R Z6158 u74 74),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u124 Z2700 124),(R Z7036 u64 64),(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨Z599,Z3800,Z599,Z599⟩,⟨Z1218,(R Z5315 u102 102),Z1218,Z1218⟩,⟨Z2131,Z6442,Z2131,Z2131⟩,⟨(R u117 Z2843 117),(R (R Z7157 u64 64) u74 74),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z742,Z4310,Z742,Z742⟩,⟨Z1384,(R (R (R Z5590 u32 32) u96 96) u102 102),Z1384,Z1384⟩,⟨Z2290,(R Z6734 u74 74),Z2290,Z2290⟩,⟨(R u121 Z3040 121),Z7290,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3382,Z7579,(R u68 Z173 68)⟩,⟨Z964,Z4614,Z964,Z964⟩,⟨Z1598,Z5839,Z1598,Z1598⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6932,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u1 Z398 1),Z3589,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1121,Z5030,Z1121,Z1121⟩,⟨(R u53 Z1879 53),Z6226,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2731 53),(R (R Z7067 u64 64) u74 74),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z637,Z3841,Z637,Z637⟩,⟨(R u121 Z1271 121),Z5373,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2189,Z6526,Z2189,Z2189⟩,⟨(R u104 Z2899 104),Z7192,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z758,(R (R (R Z4423 u32 32) u96 96) u102 102),Z758,Z758⟩,⟨(R (R Z1420 u32 32) u60 60),(R (R Z5618 u32 32) u96 96),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R u46 Z2349 46),Z6767,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u124 (R Z3104 u122 122) 124),Z7367,(R u124 (R Z3104 u122 122) 124),(R u124 (R Z3104 u122 122) 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37103 ok37103)
