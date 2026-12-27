import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1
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
private def s9039 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 1040481) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959808043) (lf 95666438111278) (lf 3959808043) (lf 3959808043)) (node (lf 69823216705583) (lf 918834387863830582) (lf 69823216705583) (lf 69823216705583)) (lf 827491)) (node (node (lf 1384581) (lf 3522871) (lf 1384581) (lf 1384581)) (node (lf 11879686313) (lf 119855693889626) (lf 11879686313) (lf 11879686313)) (node (lf 5302231115) (lf 8043708269816829296716) (lf 5302231115) (lf 5302231115)) (lf 811051)) (node (node (lf 11879456909) (lf 3539291) (lf 11879456909) (lf 11879456909)) (node (lf 12416630936) (lf 139646433460229) (lf 12416630936) (lf 12416630936)) (node (lf 120960776175764) (lf 1144031961552978006) (lf 120960776175764) (lf 120960776175764)) (lf 8523735087)) (node (node (lf 15100813465) (lf 3441021) (lf 15100813465) (lf 15100813465)) (node (lf 4094074925) (lf 963865986091106350) (lf 4094074925) (lf 4094074925)) (node (lf 68725718605853) (lf 6936696424625011425292) (lf 68725718605853) (lf 68725718605853)) (lf 8523800663))) (node (node (node (lf 1597603) (lf 991329) (lf 1597603) (lf 1597603)) (node (lf 12550791339) (lf 8926494772) (lf 12550791339) (lf 12550791339)) (node (lf 140200551866551) (lf 100063880609846) (lf 140200551866551) (lf 140200551866551)) (lf 108203214782563847118798918)) (node (node (lf 7379454317793767374980) (lf 3473723) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3959857203) (lf 123154228772960) (lf 3959857203) (lf 3959857203)) (node (lf 14698520779) (lf 1144026463994871884) (lf 14698520779) (lf 14698520779)) (lf 1958091)) (node (node (lf 12550627475) (lf 3457383) (lf 12550627475) (lf 12550627475)) (node (lf 94905178115550791936065562) (lf 123151745187868) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66526426882121) (lf 119855089909850) (lf 66526426882121) (lf 66526426882121)) (lf 1958095)) (node (node (lf 55528894341157) (lf 3383707) (lf 55528894341157) (lf 55528894341157)) (node (lf 33538661785629) (lf 1144009971320422446) (lf 33538661785629) (lf 33538661785629)) (node (lf 15101305037) (lf 7010609512704666730528) (lf 15101305037) (lf 15101305037)) (lf 8121032793))) (node (node (node (lf 1351813) (lf 3547567) (lf 1351813) (lf 1351813)) (node (lf 90673421238059478307651620) (lf 1144014369836744758) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 17114325167) (lf 963872582892437562) (lf 17114325167) (lf 17114325167)) (lf 130857454854310)) (node (node (lf 42333143965709) (lf 3547567) (lf 42333143965709) (lf 42333143965709)) (node (lf 11363464596172608782356) (lf 8926494820) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 8707854109071898083468) (lf 1008919574550937678) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7315693645)) (node (node (lf 51131384569883) (lf 3506539) (lf 51131384569883) (lf 51131384569883)) (node (lf 855787295844155546) (lf 8322482204) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12765696388745191374922) (lf 123153624793184) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 17114718383)) (node (node (lf 6715398561535624495238) (lf 3539327) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1548460) (lf 1144027563506122804) (lf 1548460) (lf 1548460)) (node (lf 1843415) (lf 8560118003799113007142) (lf 1843415) (lf 1843415)) (lf 1007707))) (node (node (node (lf 1630343) (lf 3375405) (lf 1630343) (lf 1630343)) (node (lf 8781505959233624260750) (lf 112159112527948) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1597507) (lf 1008908579434659898) (lf 1597507) (lf 1597507)) (lf 128108541313192)) (node (node (lf 918828891447050372) (lf 3391835) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 66524279136309) (lf 1144040758115811430) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101206735) (lf 981902374833176662) (lf 15101206735) (lf 15101206735)) (lf 1941677)) (node (node (lf 1564833) (lf 3449251) (lf 1564833) (lf 1564833)) (node (lf 4094124061) (lf 963864886579478572) (lf 4094124061) (lf 4094124061)) (node (lf 1810525) (lf 139646433460324) (lf 1810525) (lf 1810525)) (lf 974931)) (node (node (lf 15637815465) (lf 94566926450732) (lf 15637815465) (lf 15637815465)) (node (lf 8523341883) (lf 123153624596532) (lf 8523341883) (lf 8523341883)) (lf 2089175) (lf 17114710206)))) (node (node (node (node (lf 1138821) (lf 8389599329) (lf 1138821) (lf 1138821)) (node (lf 3154468875) (lf 100064484048948) (lf 3154468875) (lf 3154468875)) (node (lf 69823216672815) (lf 927841587118587958) (lf 69823216672815) (lf 69823216672815)) (lf 843875)) (node (node (lf 1646725) (lf 3359035) (lf 1646725) (lf 1646725)) (node (lf 11879686289) (lf 119855828107354) (lf 11879686289) (lf 11879686289)) (node (lf 6107537483) (lf 927853681746493516) (lf 6107537483) (lf 6107537483)) (lf 109412288176133264657432618)) (node (node (lf 29139004465171) (lf 3514795) (lf 29139004465171) (lf 29139004465171)) (node (lf 12416516248) (lf 139646903238780) (lf 12416516248) (lf 12416516248)) (node (lf 12618104419557713788998) (lf 1144031961553010774) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 7449731119)) (node (node (lf 15100813457) (lf 3473789) (lf 15100813457) (lf 15100813457)) (node (lf 4094074909) (lf 981880384600621102) (lf 4094074909) (lf 4094074909)) (node (lf 68725718491165) (lf 8117306059743079727116) (lf 68725718491165) (lf 68725718491165)) (lf 7986798679))) (node (node (node (lf 7158066364012550996100) (lf 3195139) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550758563) (lf 139646903238708) (lf 12550758563) (lf 12550758563)) (node (lf 12819325103) (lf 1144014369366966326) (lf 12819325103) (lf 12819325103)) (lf 108203214782563847118798886)) (node (node (lf 9597722763) (lf 3506491) (lf 9597722763) (lf 9597722763)) (node (lf 3557187603) (lf 123154228805728) (lf 3557187603) (lf 3557187603)) (node (lf 13758980235) (lf 963883578277150798) (lf 13758980235) (lf 13758980235)) (lf 1663147)) (node (node (lf 12550627467) (lf 3539303) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124557991190806554) (lf 1144016568389681180) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66526426882073) (lf 1144034160576233562) (lf 66526426882073) (lf 66526426882073)) (lf 1958063)) (node (node (lf 92370051022980) (lf 3408255) (lf 92370051022980) (lf 92370051022980)) (node (lf 68723570810925) (lf 1144009971320455214) (lf 68723570810925) (lf 68723570810925)) (node (lf 17114603739) (lf 6789149506826970382372) (lf 17114603739) (lf 17114603739)) (lf 13872496543862660726840))) (node (node (node (lf 1613957) (lf 3383707) (lf 1613957) (lf 1613957)) (node (lf 8707655931444491223180) (lf 102263507845178) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 516153) (lf 9371909862027747311674) (lf 516153) (lf 516153)) (lf 1908841)) (node (node (lf 42334217805837) (lf 3457359) (lf 42334217805837) (lf 42334217805837)) (node (lf 93696104730989123407855654) (lf 139646903238756) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12322920481182758551566) (lf 113258020143182) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 7315693613)) (node (node (lf 85837127663781805736280076) (lf 3482023) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 104466155389082) (lf 139646433427484) (lf 104466155389082) (lf 104466155389082)) (node (lf 12765696388745191374874) (lf 1144037459111116896) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 130857723298000)) (node (node (lf 8486285992611741450374) (lf 8926461980) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1564735) (lf 117656066375732) (lf 1564735) (lf 1564735)) (node (lf 1843407) (lf 7010609525898806263864) (lf 1843407) (lf 1843407)) (lf 1007675))) (node (node (node (lf 79791760605869320014184452) (lf 3457325) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1450033) (lf 1144026464464650316) (lf 1450033) (lf 1450033)) (node (lf 13624729795) (lf 1144016568390025274) (lf 13624729795) (lf 13624729795)) (lf 893003)) (node (node (lf 1171471) (lf 3440987) (lf 1171471) (lf 1171471)) (node (lf 8120639543) (lf 8926494840) (lf 8120639543) (lf 8120639543)) (node (lf 14027432137) (lf 1008923972329013334) (lf 14027432137) (lf 14027432137)) (lf 7449927759)) (node (node (lf 1269911) (lf 3219847) (lf 1269911) (lf 1269911)) (node (lf 8389107771) (lf 1144008871808827436) (lf 8389107771) (lf 8389107771)) (node (lf 68725987057755) (lf 126452159676518) (lf 68725987057755) (lf 68725987057755)) (lf 679987)) (node (node (lf 3154485291) (lf 94566926483500) (lf 3154485291) (lf 3154485291)) (node (lf 4228309039) (lf 139646433263668) (lf 4228309039) (lf 4228309039)) (lf 2089167) (lf 8523849849)))) (node (node (node (node (lf 1335429) (lf 1024121) (lf 1335429) (lf 1335429)) (node (lf 11745468587) (lf 123154228576308) (lf 11745468587) (lf 11745468587)) (node (lf 105015911309487) (lf 963870384137617462) (lf 105015911309487) (lf 105015911309487)) (lf 57731139018789)) (node (node (lf 1253521) (lf 3391803) (lf 1253521) (lf 1253521)) (node (lf 797232803100295312) (lf 119855693922394) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6107553867) (lf 963882478765523020) (lf 6107553867) (lf 6107553867)) (lf 1941707)) (node (node (lf 1269787) (lf 3457381) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665770) (lf 139646433460231) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14430036119) (lf 1008926171352268890) (lf 14430036119) (lf 14430036119)) (lf 1958119)) (node (node (lf 11208532131) (lf 3506557) (lf 11208532131) (lf 11208532131)) (node (lf 8389107765) (lf 1008901982364893230) (lf 8389107765) (lf 8389107765)) (node (lf 15101305051) (lf 7010609501709550452748) (lf 15101305051) (lf 15101305051)) (lf 7986798647))) (node (node (node (lf 1155205) (lf 3416479) (lf 1155205) (lf 1155205)) (node (lf 12550758539) (lf 100064484589622) (lf 12550758539) (lf 12550758539)) (node (lf 17114325179) (lf 927843785873408058) (lf 17114325179) (lf 17114325179)) (lf 108203214782563297027211302)) (node (node (lf 10403029131) (lf 3522875) (lf 10403029131) (lf 10403029131)) (node (lf 29140480991253) (lf 1144037459580928096) (lf 29140480991253) (lf 29140480991253)) (node (lf 8043708269824413548682) (lf 981897976786665550) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 130857723052202)) (node (node (lf 51129505521691) (lf 3359083) (lf 51129505521691) (lf 51129505521691)) (node (lf 104466222637226) (lf 123153356161052) (lf 104466222637226) (lf 104466222637226)) (node (lf 15101272217) (lf 1144034160576266330) (lf 15101272217) (lf 15101272217)) (lf 17114718439)) (node (node (lf 56628540203047) (lf 3441023) (lf 56628540203047) (lf 56628540203047)) (node (lf 68723570810909) (lf 100063880069172) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843419) (lf 6789194542823244169252) (lf 1843419) (lf 1843419)) (lf 1024123))) (node (node (node (lf 1171591) (lf 3211529) (lf 1171591) (lf 1171591)) (node (lf 8781505959783715651750) (lf 102263507877946) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 516129) (lf 981886981401952314) (lf 516129) (lf 516129)) (lf 66527500755045)) (node (node (lf 774698310208405636) (lf 3424599) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 104465954168982) (lf 126452763656294) (lf 104465954168982) (lf 104465954168982)) (node (lf 13893198023) (lf 1144027563506466894) (lf 13893198023) (lf 13893198023)) (lf 8389500973)) (node (node (lf 85837127663780156267462668) (lf 3424627) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094124085) (lf 139646433460252) (lf 4094124085) (lf 4094124085)) (node (lf 12765696388745191309338) (lf 1144037459111149664) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 130857723297968)) (node (node (lf 11342766245) (lf 9060679708) (lf 11342766245) (lf 11342766245)) (node (lf 4228341815) (lf 119855089664052) (lf 4228341815) (lf 4228341815)) (lf 2089185) (lf 14020088513050138345532))) (node (node (node (lf 1187973) (lf 3424565) (lf 1187973) (lf 1187973)) (node (lf 3288719405) (lf 113258624155726) (lf 3288719405) (lf 3288719405)) (node (lf 56630687948871) (lf 102262903865402) (lf 56630687948871) (lf 56630687948871)) (lf 909387)) (node (node (lf 11745222795) (lf 3473755) (lf 11745222795) (lf 11745222795)) (node (lf 8120639541) (lf 9060712568) (lf 8120639541) (lf 8120639541)) (node (lf 15101206733) (lf 1008923972597448790) (lf 15101206733) (lf 15101206733)) (lf 7449927727)) (node (node (lf 1269903) (lf 3375485) (lf 1269903) (lf 1269903)) (node (lf 33539064504349) (lf 837765196256067630) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725718605901) (lf 1144040757646032998) (lf 68725718605901) (lf 68725718605901)) (lf 13651140118577370775602)) (node (node (lf 3959791659) (lf 1144008872278605868) (lf 3959791659) (lf 3959791659)) (node (lf 8523341879) (lf 8322482228) (lf 8523341879) (lf 8523341879)) (lf 1843297) (lf 1040509)))) (node (node (node (node (lf 1138823) (lf 1024097) (lf 1138823) (lf 1138823)) (node (lf 12550774955) (lf 8926462004) (lf 12550774955) (lf 12550774955)) (node (lf 12819325111) (lf 1008906380411404342) (lf 12819325111) (lf 12819325111)) (lf 13134568226422340206628)) (node (node (lf 1384601) (lf 3440955) (lf 1384601) (lf 1384601)) (node (lf 3691421747) (lf 1144034161046044762) (lf 3691421747) (lf 3691421747)) (node (lf 13758980291) (lf 112158508515404) (lf 13758980291) (lf 13758980291)) (lf 1941675)) (node (node (lf 50031738724379) (lf 3424615) (lf 50031738724379) (lf 50031738724379)) (node (lf 94905178124558541550600218) (lf 139647037456508) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1777753) (lf 1008926171620704346) (lf 1777753) (lf 1777753)) (lf 2089199)) (node (node (lf 55528894308389) (lf 3539325) (lf 55528894308389) (lf 55528894308389)) (node (lf 8389107741) (lf 95665834098734) (lf 8389107741) (lf 8389107741)) (node (lf 14832853197) (lf 6936804522011184791584) (lf 14832853197) (lf 14832853197)) (lf 7986667575))) (node (node (node (lf 1220741) (lf 3514795) (lf 1220741) (lf 1220741)) (node (lf 1417261) (lf 100064484622390) (lf 1417261) (lf 1417261)) (node (lf 17114325175) (lf 9371873833230728282170) (lf 17114325175) (lf 17114325175)) (lf 130857454854342)) (node (node (lf 11476770955) (lf 3522881) (lf 11476770955) (lf 11476770955)) (node (lf 11363464596172608782372) (lf 8926462052) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 8707854107422429315212) (lf 1008919574282502222) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8389501029)) (node (node (lf 51129237069837) (lf 3457387) (lf 51129237069837) (lf 51129237069837)) (node (lf 104466222637210) (lf 123153624596508) (lf 104466222637210) (lf 104466222637210)) (node (lf 1794139) (lf 123153356193888) (lf 1794139) (lf 1794139)) (lf 16040911023)) (node (node (lf 127005875364007) (lf 3506559) (lf 127005875364007) (lf 127005875364007)) (node (lf 1548474) (lf 113258019799092) (lf 1548474) (lf 1548474)) (node (lf 17114603735) (lf 7231952430489609371686) (lf 17114603735) (lf 17114603735)) (lf 1040507))) (node (node (node (lf 1368199) (lf 3522845) (lf 1368199) (lf 1368199)) (node (lf 8781505959783715651726) (lf 112159112495180) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 11806195463340117327904) (lf 9371927876426256826426) (lf 11806195463340117327904) (lf 11806195463340117327904)) (lf 15638257865)) (node (node (lf 918813498284261508) (lf 3359067) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3825655861) (lf 126452763689062) (lf 3825655861) (lf 3825655861)) (node (lf 1712209) (lf 1144027563506499662) (lf 1712209) (lf 1712209)) (lf 1941709)) (node (node (lf 1319067) (lf 3424633) (lf 1319067) (lf 1319067)) (node (lf 4094124077) (lf 927836089560449068) (lf 4094124077) (lf 4094124077)) (node (lf 12765696388194831515674) (lf 139646433427556) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 130857723101360)) (node (node (lf 15637749925) (lf 139646903238684) (lf 15637749925) (lf 15637749925)) (node (lf 4228341807) (lf 123153356161076) (lf 4228341807) (lf 4228341807)) (lf 2089179) (lf 14093884496544902529086))) (node (node (node (lf 1253509) (lf 3473719) (lf 1253509) (lf 1253509)) (node (lf 11879702701) (lf 117656670666838) (lf 11879702701) (lf 11879702701)) (node (lf 7896134315035445444742) (lf 1144016568390221882) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 909355)) (node (node (lf 9731956877) (lf 3490139) (lf 9731956877) (lf 9731956877)) (node (lf 12416630952) (lf 139646903238776) (lf 12416630952) (lf 12416630952)) (node (lf 6107619411) (lf 117656066654294) (lf 6107619411) (lf 6107619411)) (lf 8523735119)) (node (node (lf 6509830173) (lf 3416479) (lf 6509830173) (lf 6509830173)) (node (lf 68723570860061) (lf 927837189072076846) (lf 68723570860061) (lf 68723570860061)) (node (lf 51133398229021) (lf 139646433460344) (lf 51133398229021) (lf 51133398229021)) (lf 8121147479)) (node (node (lf 3154468899) (lf 95666438078510) (lf 3154468899) (lf 3154468899)) (node (lf 8523341871) (lf 139646433460276) (lf 8523341871) (lf 8523341871)) (lf 1013430876934635680) (lf 1040505)))))
set_option maxRecDepth 524288 in
private def p9039 : Prog := (q (q (ReplayFast.packedGroup 6 0xa2c144820702ea0a12002c133034e008400f80c3001e08140068011056a0014013807304fe0abc0c2803f05190046013827f01ca071c0028021004608fc0c782af00e20044131825d031608bc03b80b104f20a4c0dc819b021200640a280b4801b009c010801f0186003c102827f01ca0abc006801100b2097411780b1048a0a4a006c027040a09fc0728021004600740cc82790022003401b8175055100460d781c9040e0564154811f02d60a5c0d182a0801b06e4013827f001a004412e8267045e08440588293010e024c04d811701e60732007c2b1057602f404c80270502071c010801f0186007413d81b900d20a540f980b1010208a400782090556060c09c8299053a06c406a400f8576008400f80c3004e0a0403482950162089c05481f30326003c047829e801f07d405e800f0026077c04881eb027e08240a382a5055605940a0408f82de08241554069804e0a040028021048a01c4147818503aa0ada00ec0270022023c04e8069003a0db200bc1b3002d02660c082b080df04040408188806f017c1394027826600dc0e582b305160b0c0378027053602640ae82a6804f0564013811f054e056c156406f806e0afc1598191036a098c0ee81a1032603ac0378291014e02e4057402782ce04bc0134099806e0b0c0c8809902ca0a2c0348277001a00440b1803306c5026601b82ad04060afa048c181033d016602c8287016e0a3202cc0bb017a0a0a00bc181042608640484015802e00540d581a90131012602480e0808301640fc4035806a0c8c0b08320806b057c0b1832c800701040018034832306f413e4129840a0b4a075c2b9032a0afa01dc1cb0075023607582010322081c1af404b811a012c07a40cf8252033a0d3c2bf040a0b0a099c1ff03fa0aea01dc1b9013e025c0eb803b026504be0d581a7025d06760f0819c825704fc095413583c604d20d1c1b102ba0722090c181036204840d14135837604d20ecc34f06a206bc17b82cd03b20d140b0822104ba08940758179067607440bd832e83b305dc0754187838203fc0c340cb83b6076408081ed0195036e06d82cb01ce0c7a11bc19501a108d6086824281af06040d980d68463072c115c09f026d073e0db81ce842f05840e840eb83220d440fe8352815f06d40758069015e098208dc11b0259074609f821c826f06dc09b4191841206420d0c1b3042d04de09e81d6819308ec120819f049a068406440db81b2036c16a40ab8372072c055409583a204da042c0850396027c04a419d849a09c4115820f027e061c0ce8156815f07bc057412f802600340974137837e061a099c137026507de019836483ab04340e641d1841a08720e7c1cb046d06460ff820506a900be0e5802e8313011c10a417f81ce039416441298252034a06ac1c301a904a604380f081ab04840fb40c78356024a052c04701ee0204063403981aa00e2013c1b7025100960138025014904ae0928156820f041c17e80b70611041e05d8106820b04140bf4107817a0bb207ac10701a50386044812a80ef038404e807b012100e605b80f506e500be04281b9035900b601c802f005901ae03b806a81a306ec068403f838e043c0fc403783a204440fc402b859e08141664007805600fc01b40038006001c01440b181aa03dc06040ab813e0752021c043015602c2045c08b0199060e0db813d03a503460c18188805b00b4068406f839e01bc0c8422d8382061a10fc1bf03c2061a10bc069026106d60da821682a7011c0a940b3843e02ca10bc0eb0391035e0e1821680fb035c03e80c6844303b40e44143828608d411d417f811203320b4c16902fd08760928150843706bc0e440cb8102032a10bc07b03ed08560f9824e82a707cc0a9418983c60622060c1f30181031e0f980c6841708c410b41f784a6091a0fac25904ad07be12c821c8003096c00041a384a2068a00dc21500350006105800080eb04040e081ef008e020403a41ed845a08c4138818683cb09ac12f823902ad032e0f980ca819307cc06441c983da07d20c3c1ef03ed055e0f8815682a307c40a841318302061a08fc1b70261025e04280968033006408f4071802e01c2039c01700e500e60068038806f003401b406b802201aa0dec1b9039102460d980690121015e02b817e8317094c10d4131801a004c09e8130830b03ec05380b7030206f40f2806d030a02cc0c98221031608c412540c181020302122c109048508ce129823283930034008809f010a024a09cc1c90272074a00ec01d00420292121c1c703f10616008801306d60dc40c2836e847f07140c841dd84a609120cfc25904aa07720a9c1e1027e054c11f8243045609bc063819f03ed025e04f81cb012d093e0638157045a08c412041cd839a07e211ac25904690936118822c843f087c124c253049104d60c18134831304740c44247849e068a11bc0890359089613482368447041c0674213842609340d1420f841e08fa095c10b01a5049e12f8238801704ac093800a841b083411c418d84da09641234135823a063203ac22503ed0196008807500ca01aa08fc1350236047a0cdc087035904a609481ac806b003401a415583da088c1158213041e097411f8155033607d2117c26904450836106826a844b03140634211842208ba062c26b04be0892060c0a9018902fe0608027017d) (ReplayFast.packedGroup 5 0x48411b8091010601fc1ae81c5006a066c0c9812d03d604c408c81490296019c056800100360152001c0230116008c037801300720124047806d01fe03c40af814f027e02040398125043e09ac0938157009a01140278051044602a40058029001e071400681370306009403c801900060d82036c081010e01b40af814f010201cc054800b00520074007c1ff001d00a60ff835a803b071400681370142007400c802880db04940f0813f01ea011403b404983c201bc09f80230102025407f808e804701bc0fe806d02c2008c178821701ce083c132821b05f5008e0248161042e083c13280ed004501be01c806f02da02c41a6406f815e00e2023c23101e2001200bc09d002e0d6201ac1c5035a046c0c7403185e603a416c401b8062006a009c03902e600e40ba803902da004c037803506860cdc1a6831f0132011c09f80db06be077c04d82fe806b028c058808b016a011c0e580d901f2054c0ce807d006a08ac16b406f82da01bc0fe80b280df02bc0fe806d02c2037c0248217041e0994011c21b040a0d5a009c0710026028c18f401380e200e40b6801305d60d0c19b834d0132090412680db0149004e011804700ea0cac170812500260364037407583c201d405ac099041e09bc07c821e80eb0b7c06c807480470ce40f08022816307fc1a44029829a00a2038c03902da02c403880b3862e0c4c18780db02c20744107826504360c6a038c0b300e205840f0813f03f60c3416e80ff012902ce0fd8314816307f4057804702c2037c0aa8205014a0ba2057c1fd02da08141a540a983fe0c22051c1ff0639023e0ff82e6811707fc19f408183fe0cca038c1fb062101b610283408093081419a402385ea0b8c06e8022807300540154027814e012200ac08d046a023404780bf004e0c1c03882f9063203bc01c811102f605dc00a4037827e077c08e821d006e08f412481e901a101260f3806d01f602cc09a4015867a0c641a382e50662011c09f812501010016024810b039e022c00a8004809b05440268156813702a40f980c88133011c0954093811203c4066408f807e0232040c08101ee0852011c1010046030203bc1e5030d01ce0ff832680d301a4168407182fe0b3c07182f880d307fc16a401d8142028c00e4023818a008a031c0cf01dd018608480b480b306940634041838e010201bc13f02860742014c13d02d1009e10281d88047040411640218246057c0a8401f81fa087a00cc06100c60072005c10300310016002800a803b0014014401980da04d40c6821e802707040654011822a044c1b3400f854609d40b082bc801b06dc0e2813b032e074a002c133000a)) (q (ReplayFast.packedGroup 4 0x5402f80e30012018c005c01106d10026002803f017d001e0208005800205f40464001807205cc01c81750001000e19f82fd06660b9c1ad8309020e009a000c013007201bc0118001000a0d0c085804705fe038c09f80890652057c01082410416000c16d80f101a600cc016804506ca04540294005804601bc0098001021600e4003800b00620b640788105000a00b4182800d0649001e0858089029e04fc00b815f001e049400380f101a6041400280450602055c106801e800f08c4055809f012e00bc01e8007025a0164004806a802f042c0078125037e074411e82330076024a007c10b05de038c00580f105ae0414002802d06060c8c006c0fd03ed002e1188003810a027c04b802f000e019402c4001804601bc0f880130072000c1a182ff066e0bac09281c3000205640af832901c6002c16d807b002d002e09e8343024a0bac1638087003a0d740f1811d06be02f400580f5004e0c2a005c13f008a015c0ab81470285000619b812503e2074411e800105b6035c1ac400180020cdc163801d06be00dc1ae4001866e074411d813f05fe07c41af81df00020c2c053809106b1000605e808701c60cdc0e88241041608f412481dd041e08ec09f81f1029e012c07a804506b207bc02181df065206e404381f5066e070c16282c10362) (ReplayFast.packedGroup 2 0x400181750056081c10482d0800701a409481ff03fa0b42000c00102e200040bc808c8003000410380030002082417e4003800e00140ba801500be05ec071800f001a017402d8009039a002c07780f100c2082410380970005003e086810f01de02fc1b38207020d0036003800502ea)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9039 : (runProg 5 (evenMask 217) (s9039,get4 s9039 0) p9039).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h96 h106 h111 h120 h122
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s9039 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R u64 (R u32 Z3274 32) 64),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 Z1038 53),(R Z4246 u126 126),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1568,(R Z5452 u126 126),Z1568,Z1568⟩,(R u57 (R u53 Z2512 53) 57)⟩,⟨⟨(R u68 Z166 68),Z3579,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u120 Z1221 120),(R Z4638 u124 124),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u53 Z1874 53),Z5655,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2732 53)⟩,⟨⟨(R u68 Z372 68),Z3741,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),(R Z4729 u126 126),(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,⟨(R u106 (R Z2184 u105 105) 106),(R Z5815 u124 124),(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,(R u53 Z2821 53)⟩,⟨⟨(R u79 Z791 79),Z3876,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u32 Z1511 32),(R Z5283 u126 126),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2358,Z6783,Z2358,Z2358⟩,(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u64 (R u32 Z3283 32) 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1064 117),(R (R Z4306 u90 90) u126 126),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1592,(R (R Z5506 u124 124) u126 126),Z1592,Z1592⟩,Z2634⟩,⟨⟨(R u68 Z174 68),Z3594,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u57 Z1242 57),(R Z4662 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u117 Z1905 117),(R Z5707 u126 126),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 Z2744 117)⟩,⟨⟨(R u79 Z637 79),Z3789,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1472,(R (R Z4792 u78 78) u90 90),Z1472,Z1472⟩,⟨Z2250,(R (R Z5835 u124 124) u126 126),Z2250,Z2250⟩,(R u120 (R u117 Z2835 117) 120)⟩,⟨⟨Z882,Z3881,Z882,Z882⟩,⟨Z1517,(R Z5311 u124 124),Z1517,Z1517⟩,⟨(R u106 Z2385 106),Z7444,(R u106 Z2385 106),(R u106 Z2385 106)⟩,(R u64 Z3069 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3339,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1098,Z4366,Z1098,Z1098⟩,⟨(R u79 Z1599 79),(R Z5556 u124 124),(R u79 Z1599 79),(R u79 Z1599 79)⟩,(R (R Z2661 u113 113) u123 123)⟩,⟨⟨Z243,Z3620,Z243,Z243⟩,⟨(R Z1311 u58 58),(R (R Z4686 u114 114) u126 126),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z1976,(R Z5736 u126 126),Z1976,Z1976⟩,(R u53 Z2759 53)⟩,⟨⟨Z662,Z3808,Z662,Z662⟩,⟨(R Z1497 u125 125),(R (R (R Z4901 u78 78) u124 124) u126 126),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2316 u47 47),(R (R Z5850 u124 124) u126 126),(R Z2316 u47 47),(R Z2316 u47 47)⟩,(R u117 Z2847 117)⟩,⟨⟨Z964,Z3886,Z964,Z964⟩,⟨(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126),(R Z5372 u90 90),(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126),(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126)⟩,⟨(R u111 (R u79 Z2434 79) 111),Z7586,(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3527,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1181,(R Z4506 u126 126),Z1181,Z1181⟩,⟨Z1659,(R Z5570 u126 126),Z1659,Z1659⟩,(R (R Z2716 u114 114) u124 124)⟩,⟨⟨(R Z279 u78 78),Z3735,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1398,Z4706,Z1398,Z1398⟩,⟨(R u120 Z2064 120),(R Z5794 u126 126),(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R u120 (R u117 Z2783 117) 120)⟩,⟨⟨(R u111 (R u79 Z741 79) 111),Z3861,(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨(R u32 Z1503 32),(R Z5163 u126 126),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2348,(R (R Z5862 u114 114) u126 126),Z2348,Z2348⟩,(R u57 Z2921 57)⟩,⟨⟨(R u68 Z1015 68),(R Z4178 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u32 Z1557 32),(R (R Z5401 u90 90) u126 126),(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u111 (R u79 Z2446 79) 111),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 Z3276 64),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1039 53),(R Z4254 u90 90),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1571,(R Z5462 u126 126),Z1571,Z1571⟩,(R u57 (R u53 Z2518 53) 57)⟩,⟨⟨(R u68 Z167 68),Z3589,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u120 Z1224 120),(R Z4640 u124 124),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u53 Z1879 53),(R Z5661 u126 126),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u53 Z2736 53)⟩,⟨⟨Z446,Z3763,Z446,Z446⟩,⟨(R (R (R Z1446 u90 90) u96 96) u124 124),(R Z4730 u126 126),(R (R (R Z1446 u90 90) u96 96) u124 124),(R (R (R Z1446 u90 90) u96 96) u124 124)⟩,⟨(R Z2210 u47 47),(R Z5816 u126 126),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u53 Z2822 53)⟩,⟨⟨(R u79 Z793 79),Z3877,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u32 Z1512 32),(R Z5290 u126 126),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2368,Z6802,Z2368,Z2368⟩,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3319,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1067 117),(R Z4310 u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u79 Z1593 79),(R Z5508 u126 126),(R u79 Z1593 79),(R u79 Z1593 79)⟩,Z2635⟩,⟨⟨(R u65 Z202 65),Z3595,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 Z1245 57),(R Z4666 u126 126),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u117 Z1907 117),(R Z5723 u126 126),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2751 117)⟩,⟨⟨(R u79 Z639 79),Z3792,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1473,(R Z4825 u78 78),Z1473,Z1473⟩,⟨Z2252,(R Z5836 u124 124),Z2252,Z2252⟩,(R u120 (R u117 Z2836 117) 120)⟩,⟨⟨(R (R Z914 u90 90) u114 114),Z3882,(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z1518,(R Z5312 u126 126),Z1518,Z1518⟩,⟨(R u111 Z2430 111),Z7490,(R u111 Z2430 111),(R u111 Z2430 111)⟩,(R Z3076 u58 58)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3341,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1125,(R Z4410 u124 124),Z1125,Z1125⟩,⟨(R u64 (R u32 Z1613 32) 64),Z5558,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,Z2666⟩,⟨⟨Z248,Z3684,Z248,Z248⟩,⟨Z1363,(R Z4690 u114 114),Z1363,Z1363⟩,⟨(R Z2001 u47 47),(R (R Z5750 u124 124) u126 126),(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u53 Z2760 53)⟩,⟨⟨Z676,Z3830,Z676,Z676⟩,⟨(R (R Z1499 u89 89) u125 125),(R (R Z4902 u78 78) u124 124),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R Z2318 u47 47),(R Z5851 u124 124),(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z966,(R (R Z4038 u78 78) u124 124),Z966,Z966⟩,⟨Z1553,(R (R Z5388 u90 90) u126 126),Z1553,Z1553⟩,⟨(R u111 (R u79 Z2436 79) 111),Z7688,(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3531,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1182,Z4510,Z1182,Z1182⟩,⟨(R u65 Z1698 65),(R Z5576 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2724 53)⟩,⟨⟨Z281,Z3737,Z281,Z281⟩,⟨(R u32 Z1401 32),(R (R Z4722 u124 124) u126 126),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u120 Z2068 120),(R Z5799 u124 124),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u53 Z2818 53)⟩,⟨⟨(R u111 (R u79 Z744 79) 111),Z3868,(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨(R u32 Z1504 32),(R Z5192 u126 126),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2351,(R (R Z5866 u124 124) u126 126),Z2351,Z2351⟩,(R u57 Z2928 57)⟩,⟨⟨(R u53 Z1027 53),(R Z4182 u126 126),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u32 Z1558 32),(R (R Z5407 u90 90) u114 114),(R u32 Z1558 32),(R u32 Z1558 32)⟩,(R u111 (R u79 Z2447 79) 111),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 (R u32 Z3277 32) 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1053 117),(R Z4286 u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1590,(R Z5479 u126 126),Z1590,Z1590⟩,Z2576⟩,⟨⟨(R u68 Z168 68),Z3591,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1229 u96 96),(R Z4642 u126 126),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u53 Z1885 53),(R Z5678 u126 126),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u117 Z2740 117)⟩,⟨⟨Z599,Z3780,Z599,Z599⟩,⟨Z1469,(R Z4731 u126 126),Z1469,Z1469⟩,⟨(R u111 Z2233 111),(R Z5820 u124 124),(R u111 Z2233 111),(R u111 Z2233 111)⟩,(R u120 (R u117 Z2833 117) 120)⟩,⟨⟨(R u65 Z840 65),Z3878,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1513 32),(R Z5296 u126 126),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u106 Z2375 106),Z6839,(R u106 Z2375 106),(R u106 Z2375 106)⟩,(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3331,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1069 117),(R Z4358 u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u79 Z1595 79),(R Z5539 u124 124),(R u79 Z1595 79),(R u79 Z1595 79)⟩,Z2639⟩,⟨⟨(R u65 Z206 65),Z3596,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1296,Z4670,Z1296,Z1296⟩,⟨Z1919,(R Z5730 u126 126),Z1919,Z1919⟩,(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨Z656,Z3801,Z656,Z656⟩,⟨(R (R Z1495 u89 89) u125 125),(R (R Z4886 u78 78) u124 124),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨(R u106 Z2281 106),(R Z5837 u126 126),(R u106 Z2281 106),(R u106 Z2281 106)⟩,(R u117 Z2843 117)⟩,⟨⟨Z935,Z3883,Z935,Z935⟩,⟨Z1519,(R (R Z5325 u90 90) u126 126),Z1519,Z1519⟩,⟨(R u111 (R u79 Z2431 79) 111),Z7501,(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3352,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1177,(R Z4414 u126 126),Z1177,Z1177⟩,⟨(R u64 (R u32 Z1616 32) 64),(R Z5563 u124 124),(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,Z2668⟩,⟨⟨(R Z275 u78 78),Z3719,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R (R Z1390 u89 89) u123 123),(R Z4698 u124 124),(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩,⟨(R u111 Z2014 111),(R Z5751 u124 124),(R u111 Z2014 111),(R u111 Z2014 111)⟩,(R u53 Z2762 53)⟩,⟨⟨Z677,Z3837,Z677,Z677⟩,⟨(R u32 Z1501 32),(R (R Z4903 u78 78) u126 126),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2319 u47 47),(R Z5852 u126 126),(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u68 Z999 68),(R (R Z4040 u78 78) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u32 Z1554 32),(R (R Z5395 u90 90) u126 126),(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R u111 (R u79 Z2437 79) 111),(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3566,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u32 Z1184 32),(R Z4546 u126 126),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1782,(R (R Z5584 u124 124) u126 126),Z1782,Z1782⟩,(R u53 Z2728 53)⟩,⟨⟨(R u79 Z321 79),Z3738,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u32 Z1407 32),(R (R Z4724 u124 124) u126 126),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u120 Z2070 120),(R Z5800 u126 126),(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u53 Z2819 53)⟩,⟨⟨(R u111 (R u79 Z746 79) 111),Z3873,(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨Z1506,(R Z5232 u124 124),Z1506,Z1506⟩,⟨Z2356,(R Z5868 u126 126),Z2356,Z2356⟩,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u53 Z1032 53),Z4186,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u32 Z1560 32),(R (R (R Z5415 u90 90) u124 124) u126 126),(R u32 Z1560 32),(R u32 Z1560 32)⟩,Z2454,(R u64 (R u32 Z3268 32) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 (R u32 Z3280 32) 64),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1058 117),(R (R Z4302 u90 90) u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u79 Z1591 79),(R Z5492 u126 126),(R u79 Z1591 79),(R u79 Z1591 79)⟩,(R Z2582 u58 58)⟩,⟨⟨(R u68 Z171 68),Z3593,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u57 Z1239 57),Z4646,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u117 Z1903 117),(R (R Z5705 u124 124) u126 126),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2741 117)⟩,⟨⟨Z609,Z3787,Z609,Z609⟩,⟨Z1471,(R Z4732 u126 126),Z1471,Z1471⟩,⟨Z2242,(R Z5821 u126 126),Z2242,Z2242⟩,(R u120 (R u117 Z2834 117) 120)⟩,⟨⟨Z879,Z3879,Z879,Z879⟩,⟨(R u32 Z1516 32),(R (R Z5310 u124 124) u126 126),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u106 Z2379 106),Z7434,(R u106 Z2379 106),(R u106 Z2379 106)⟩,(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3337,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1076,(R Z4362 u126 126),Z1076,Z1076⟩,⟨(R u79 Z1598 79),Z5541,(R u79 Z1598 79),(R u79 Z1598 79)⟩,(R (R Z2660 u113 113) u123 123)⟩,⟨⟨(R u65 Z207 65),Z3619,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1310 u58 58),(R (R Z4682 u114 114) u124 124),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z1975,(R Z5735 u124 124),Z1975,Z1975⟩,(R u53 Z2758 53)⟩,⟨⟨Z661,Z3806,Z661,Z661⟩,⟨(R (R Z1496 u89 89) u125 125),(R (R Z4887 u78 78) u126 126),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨Z2295,(R (R Z5840 u114 114) u124 124),Z2295,Z2295⟩,(R u117 Z2845 117)⟩,⟨⟨Z961,Z3885,Z961,Z961⟩,⟨(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126),(R (R Z5371 u90 90) u126 126),(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126),(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126)⟩,⟨(R u111 Z2433 111),Z7580,(R u111 Z2433 111),(R u111 Z2433 111)⟩,(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3458,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1179,(R Z4502 u124 124),Z1179,Z1179⟩,⟨(R u32 Z1627 32),Z5565,(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u120 Z2698 120)⟩,⟨⟨(R Z276 u78 78),Z3733,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u32 Z1395 32),(R Z4702 u126 126),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2030,(R Z5752 u126 126),Z2030,Z2030⟩,(R u120 (R u117 Z2782 117) 120)⟩,⟨⟨(R u111 (R u79 Z735 79) 111),Z3860,(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨(R u32 Z1502 32),(R Z5146 u126 126),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R Z2321 u47 47),(R (R Z5861 u114 114) u124 124),(R Z2321 u47 47),(R Z2321 u47 47)⟩,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u68 Z1012 68),(R Z4046 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u32 Z1555 32),(R (R Z5400 u90 90) u124 124),(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R u111 (R u79 Z2443 79) 111),(R Z3237 u47 47)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3577,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u120 Z1212 120),(R Z4614 u126 126),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z1813,(R Z5586 u126 126),Z1813,Z1813⟩,(R u53 Z2729 53)⟩,⟨⟨(R u68 Z361 68),Z3739,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R (R Z1442 u90 90) u96 96) u124 124),(R Z4726 u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124)⟩,⟨(R u57 Z2095 57),(R (R Z5814 u124 124) u126 126),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u53 Z2820 53)⟩,⟨⟨(R u32 Z774 32),Z3875,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1510,(R Z5266 u126 126),Z1510,Z1510⟩,⟨Z2357,(R (R Z5872 u124 124) u126 126),Z2357,Z2357⟩,(R u57 Z3002 57)⟩,⟨⟨(R u53 Z1036 53),(R Z4242 u124 124),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u32 Z1562 32),(R (R Z5417 u90 90) u126 126),(R u32 Z1562 32),(R u32 Z1562 32)⟩,(R Z2506 u128 128),(R u64 (R u32 Z3271 32) 64)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9039 ok9039)
