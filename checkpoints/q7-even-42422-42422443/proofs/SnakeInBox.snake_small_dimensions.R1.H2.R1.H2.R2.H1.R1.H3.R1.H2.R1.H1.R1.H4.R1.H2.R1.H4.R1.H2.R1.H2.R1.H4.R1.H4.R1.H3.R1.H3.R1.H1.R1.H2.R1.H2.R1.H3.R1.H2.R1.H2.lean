import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s39325 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457327) (lf 8117459212916736180292) (lf 155653)) (node (lf 88859811084653856798556166) (lf 1117004866834595916) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5570601027) (lf 927837187461464110) (lf 5570601027) (lf 5570601027)) (node (lf 131407277777095) (lf 8117315066942334484492) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1646737) (lf 3359079) (lf 1646737) (lf 1646737)) (node (lf 103915728511117) (lf 837765192095219740) (lf 103915728511117) (lf 103915728511117)) (node (lf 51132458639373) (lf 1080990361923141732) (lf 51132458639373) (lf 51132458639373)) (node (lf 925805) (lf 6789077440436839301140) (lf 925805) (lf 925805))) (node (node (lf 10805715085) (lf 117656804573212) (lf 10805715085) (lf 10805715085)) (node (lf 3959857203) (lf 136350985551916) (lf 3959857203) (lf 3959857203)) (node (lf 14832672917) (lf 15234940950) (lf 14832672917) (lf 14832672917)) (node (lf 2007157) (lf 90170288537626) (lf 2007157) (lf 2007157))) (node (node (lf 12550627475) (lf 810743599364210734) (lf 12550627475) (lf 12550627475)) (node (lf 34638710399003) (lf 139652339056726) (lf 34638710399003) (lf 34638710399003)) (node (lf 122060556288154) (lf 1022439173821022268) (lf 122060556288154) (lf 122060556288154)) (node (lf 140203773386943) (lf 7010555472807673069606) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1204359) (lf 3227961) (lf 1204359) (lf 1204359)) (node (lf 7046766629) (lf 1144031962022789206) (lf 7046766629) (lf 7046766629)) (node (lf 47834057990211) (lf 8855274923874838855732) (lf 47834057990211) (lf 47834057990211)) (node (lf 57731273498665) (lf 8117459182130410602508) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 11476787339) (lf 3482023) (lf 11476787339) (lf 11476787339)) (node (lf 34637904994319) (lf 1116991671687872540) (lf 34637904994319) (lf 34637904994319)) (node (lf 1695823) (lf 1022421578413490188) (lf 1695823) (lf 1695823)) (node (lf 7584211023) (lf 7231871355800711905300) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403111059) (lf 11677319175) (lf 10403111059) (lf 10403111059)) (node (lf 93091568025196665124454420) (lf 112162266251316) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232641470535) (lf 1022418281220735008) (lf 52232641470535) (lf 52232641470535)) (node (lf 8523800663) (lf 6789140497428692369440) (lf 8523800663) (lf 8523800663))) (node (node (lf 33537319477261) (lf 837768495663366196) (lf 33537319477261) (lf 33537319477261)) (node (lf 855787295844155546) (lf 6641611587432091074604) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 69825498701903) (lf 15235481688) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260681) (lf 104464745218086) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1220741) (lf 3342661) (lf 1220741) (lf 1220741)) (node (lf 3959791659) (lf 1144040758250029158) (lf 3959791659) (lf 3959791659)) (node (lf 4899528773) (lf 1144016568389681206) (lf 4899528773) (lf 4899528773)) (node (lf 136905372803273) (lf 8117288046444081840142) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 112711552835723) (lf 3391869) (lf 112711552835723) (lf 112711552835723)) (node (lf 105015105872015) (lf 1117004865827602460) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609439662223) (lf 1022425976594284558) (lf 122609439662223) (lf 122609439662223)) (node (lf 17114718383) (lf 127553281785876) (lf 17114718383) (lf 17114718383))) (node (node (lf 10256632912558071889926) (lf 14362402902) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9002857885867424645268) (lf 16107044918) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 999917878962077846) (lf 1022439172210409508) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 13872496543863466164280) (lf 8560136014899087638560) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1297089471455625232) (lf 113258623778870) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 103916399665325) (lf 9150422824656682041388) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332690018337) (lf 7231790286609372577804) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195157) (lf 118759067680816) (lf 3195157) (lf 3195157)))) (node (node (node (lf 335889) (lf 3227993) (lf 335889) (lf 335889)) (node (lf 33538393350157) (lf 16643981340) (lf 33538393350157) (lf 33538393350157)) (node (lf 1663051) (lf 1144016568390025274) (lf 1663051) (lf 1663051)) (node (lf 811051) (lf 8117396132835138928654) (lf 811051) (lf 811051))) (node (node (lf 783705509597364358) (lf 1105948) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11879702701) (lf 1117019159478976540) (lf 11879702701) (lf 11879702701)) (node (lf 16175079625) (lf 1022438071625023508) (lf 16175079625) (lf 16175079625)) (node (lf 974965) (lf 91269531746326) (lf 974965) (lf 974965))) (node (node (lf 3825475609) (lf 17046683655) (lf 3825475609) (lf 3825475609)) (node (lf 66524279136297) (lf 126457528238156) (lf 66524279136297) (lf 66524279136297)) (node (lf 136904298930391) (lf 1022439173015715888) (lf 136904298930391) (lf 136904298930391)) (node (lf 7852499005) (lf 8560081973902582349860) (lf 7852499005) (lf 7852499005))) (node (node (lf 88253503491431971867082756) (lf 102263507681338) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819341473) (lf 9150395804158429397038) (lf 12819341473) (lf 12819341473)) (node (lf 827491) (lf 8117261023746805940236) (lf 827491) (lf 827491)) (node (lf 3211553) (lf 8191237177614407335996) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 286727) (lf 3244337) (lf 118760544075846) (lf 286727)) (node (lf 783718705347707014) (lf 113258623959118) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13624729795) (lf 8486511175887282241582) (lf 13624729795) (lf 13624729795)) (node (lf 128108608413863) (lf 8117360102938608271372) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7379454317793767374980) (lf 3539303) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 130304812884133) (lf 1008901980485435420) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939107644646129676) (lf 9372026979807314968678) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315693645) (lf 6936669407425293664276) (lf 7315693645) (lf 7315693645))) (node (node (lf 1319057) (lf 6711115783) (lf 1319057) (lf 1319057)) (node (lf 12148170915) (lf 102266258800686) (lf 12148170915) (lf 12148170915)) (node (lf 120960776175764) (lf 1022413882771505178) (lf 120960776175764) (lf 120960776175764)) (node (lf 958565) (lf 96767358402586) (lf 958565) (lf 958565))) (node (node (lf 18143888236557) (lf 837765197128482862) (lf 18143888236557) (lf 18143888236557)) (node (lf 11584825526706189451290) (lf 136354475212896) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6510321741) (lf 1044959920871243838) (lf 6510321741) (lf 6510321741)) (node (lf 140203706269886) (lf 6936804525309719674918) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 1335435) (lf 3391803) (lf 1335435) (lf 1335435)) (node (lf 11342766245) (lf 1035951068658057312) (lf 11342766245) (lf 11342766245)) (node (lf 127007486189767) (lf 1035926877187637300) (lf 127007486189767) (lf 127007486189767)) (node (lf 66528037642341) (lf 120955675049996) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7453250302387237781643) (lf 3473779) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943849737030778894) (lf 123151745204252) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12322920480632667160590) (lf 1022439170599796748) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7449927727) (lf 7010591491709087449108) (lf 7449927727) (lf 7449927727))) (node (node (lf 1220629) (lf 1089590) (lf 1220629) (lf 1220629)) (node (lf 103915996995733) (lf 12080414772) (lf 103915996995733) (lf 103915996995733)) (node (lf 103367511432038939215151174) (lf 1022435873407041568) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986667575) (lf 8117315077937450762272) (lf 7986667575) (lf 7986667575))) (node (node (lf 51129237020685) (lf 98964972798004) (lf 51129237020685) (lf 51129237020685)) (node (lf 33539064504365) (lf 9150368781461153497132) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101321423) (lf 1044959923018727518) (lf 15101321423) (lf 15101321423)) (node (lf 3178765) (lf 127554489745446) (lf 3178765) (lf 3178765)))) (node (node (node (lf 122887) (lf 3293511) (lf 122887) (lf 122887)) (node (lf 12550774955) (lf 11543085084) (lf 12550774955) (lf 12550774955)) (node (lf 7047028805) (lf 1144031961552699446) (lf 7047028805) (lf 7047028805)) (node (lf 1080992019110232232) (lf 8560027918612425900046) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 7527046280383705464964) (lf 3506557) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959783715651726) (lf 1035945568885194780) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16174932173) (lf 1044959917650018318) (lf 16174932173) (lf 16174932173)) (node (lf 1657386792662171752) (lf 6125039690877872898070) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 83573018345606) (lf 15033491552) (lf 83573018345606) (lf 83573018345606)) (node (lf 65425170178103) (lf 113262180548666) (lf 65425170178103) (lf 65425170178103)) (node (lf 1777753) (lf 1022420480646676518) (lf 1777753) (lf 1777753)) (node (lf 136905775456441) (lf 118757993938976) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 123156108083344) (lf 8926298166) (lf 123156108083344) (lf 123156108083344)) (node (lf 34638576148527) (lf 1144008871808630828) (lf 34638576148527) (lf 34638576148527)) (node (lf 1585320401457315872) (lf 5682272791614206427148) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3326229) (lf 7010609525898806263864) (lf 3326229) (lf 3326229)))) (node (node (node (lf 79791760605869320014184452) (lf 3162463) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90673421238059478307651596) (lf 94561624227868) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758980291) (lf 8486511192379956658252) (lf 13758980291) (lf 13758980291)) (node (lf 1941731) (lf 8560136005003482988558) (lf 1941731) (lf 1941731))) (node (node (lf 927837190347636870) (lf 95666437472284) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 11879702673) (lf 1144050653250650140) (lf 11879702673) (lf 11879702673)) (node (lf 1080977173958426768) (lf 1022401787874983958) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 974947) (lf 7010609507207108591638) (lf 974947) (lf 974947))) (node (node (lf 10805780631) (lf 810742499852582956) (lf 10805780631) (lf 10805780631)) (node (lf 94300641405253634983526424) (lf 117661569302606) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 16711950553) (lf 846777891659677752) (lf 16711950553) (lf 16711950553)) (node (lf 208914994659388) (lf 8117396144929766834212) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 99517145063587) (lf 1144016568860000314) (lf 99517145063587) (lf 99517145063587)) (node (lf 12685090993) (lf 1116988373153005614) (lf 12685090993) (lf 12685090993)) (node (lf 1892579) (lf 6936696424625011425292) (lf 1892579) (lf 1892579)) (node (lf 3195173) (lf 8117540273311982485564) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 286739) (lf 3473717) (lf 120960775323736) (lf 286739)) (node (lf 1035923583015338118) (lf 1008923973201428566) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 11953940559313576148996) (lf 1144009971320258606) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870068535266394310) (lf 101164465455116) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1812062219) (lf 3457387) (lf 1812062219) (lf 1812062219)) (node (lf 8707709976289488486564) (lf 1116988373152940060) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15906480325) (lf 1022399588180606988) (lf 15906480325) (lf 15906480325)) (node (lf 7315497005) (lf 6789122476433113088020) (lf 7315497005) (lf 7315497005))) (node (node (lf 1812111379) (lf 131950321729564) (lf 1812111379) (lf 1812111379)) (node (lf 837768498751226002) (lf 123156980039726) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1761367) (lf 1022425977399590938) (lf 1761367) (lf 1761367)) (node (lf 16712114357) (lf 103364428267546) (lf 16712114357) (lf 16712114357))) (node (node (lf 33537051025429) (lf 95666437914670) (lf 33537051025429) (lf 33537051025429)) (node (lf 105016045559963) (lf 16643981412) (lf 105016045559963) (lf 105016045559963)) (node (lf 1567305453124812828) (lf 1022435875957178438) (lf 1567305453124812828) (lf 1567305453124812828)) (node (lf 3416479) (lf 101166210285606) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597603) (lf 3162431) (lf 1597603) (lf 1597603)) (node (lf 11879653541) (lf 131950321729636) (lf 11879653541) (lf 11879653541)) (node (lf 127008023044291) (lf 8855473082258443518004) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500738601) (lf 8559955861018387841038) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 24740957921293) (lf 3408249) (lf 24740957921293) (lf 24740957921293)) (node (lf 105015240155303) (lf 102261292744732) (lf 105015240155303) (lf 105015240155303)) (node (lf 13893197967) (lf 1022398488803180558) (lf 13893197967) (lf 13893197967)) (node (lf 16175194343) (lf 103364025614356) (lf 16175194343) (lf 16175194343))) (node (node (lf 10182836929063844724740) (lf 12483354682) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101716973625493) (lf 139650057355316) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415303) (lf 15235022880) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114783975) (lf 7969786161343779700768) (lf 17114783975) (lf 17114783975))) (node (node (lf 85837127663780156267462668) (lf 1116991672560844852) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094124077) (lf 7896017206044386557996) (lf 4094124077) (lf 4094124077)) (node (lf 14967038159) (lf 5903597691702104670220) (lf 14967038159) (lf 14967038159)) (node (lf 3293453) (lf 101166881374256) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1171591) (lf 3408207) (lf 1171591) (lf 1171591)) (node (lf 11745452171) (lf 12482723868) (lf 11745452171) (lf 11745452171)) (node (lf 14564270279) (lf 1144040757645852726) (lf 14564270279) (lf 14564270279)) (node (lf 909421) (lf 8560036925811680657422) (lf 909421) (lf 909421))) (node (node (lf 43433863553039) (lf 3408255) (lf 43433863553039) (lf 43433863553039)) (node (lf 62125695688749) (lf 1080987063388209180) (lf 62125695688749) (lf 62125695688749)) (node (lf 16175079631) (lf 1022405086275698708) (lf 16175079631) (lf 16175079631)) (node (lf 16175194345) (lf 8117288050842128351254) (lf 16175194345) (lf 16175194345))) (node (node (lf 1253401) (lf 15436128358) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407855654) (lf 126456320278586) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691900403601495359512) (lf 1022438072832983078) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 136905641107641) (lf 127554087092256) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 11476967587) (lf 139646432886789) (lf 11476967587) (lf 11476967587)) (node (lf 1432179320012849198) (lf 810743594062610478) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 15101321433) (lf 7010438364923710062604) (lf 15101321433) (lf 15101321433)) (node (lf 3277079) (lf 103366441533496) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1384583) (lf 3473761) (lf 1384583) (lf 1384583)) (node (lf 103915728511147) (lf 1008900880973791260) (lf 103915728511147) (lf 103915728511147)) (node (lf 1695947) (lf 9371981929517390020684) (lf 1695947) (lf 1695947)) (node (lf 1958091) (lf 104463134605326) (lf 1958091) (lf 1958091))) (node (node (lf 3288473615) (lf 8925921308) (lf 3288473615) (lf 3288473615)) (node (lf 11879686289) (lf 102266124582956) (lf 11879686289) (lf 11879686289)) (node (lf 5839151171) (lf 1022420479572934678) (lf 5839151171) (lf 5839151171)) (node (lf 13651122103079349665842) (lf 108861718052886) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 12416393365) (lf 927836090164428844) (lf 12416393365) (lf 12416393365)) (node (lf 12416622745) (lf 131955220676686) (lf 12416622745) (lf 12416622745)) (node (lf 136904298930329) (lf 1022438074040942648) (lf 136904298930329) (lf 136904298930329)) (node (lf 69826438225983) (lf 8191201135623248773156) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 774711505958748292) (lf 1008918475643289676) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 855787295642878112) (lf 8264979110216524578862) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 107598678076773038304280644) (lf 6125057699778824273932) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162407) (lf 8560289152679581302844) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 127558113624156) (lf 1204357)) (node (lf 3825541159) (lf 1035945571099918422) (lf 3825541159) (lf 3825541159)) (node (lf 1630279) (lf 837768490630168628) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 8560136003903971360780) (lf 1908841) (lf 1908841))) (node (node (lf 10403029131) (lf 3375473) (lf 10403029131) (lf 10403029131)) (node (lf 8707709976289488437388) (lf 1008905279020367900) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15906480269) (lf 1022408384273760268) (lf 15906480269) (lf 15906480269)) (node (lf 131957301805228) (lf 6125057704176870785044) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 5570224147) (lf 139646903238684) (lf 5570224147) (lf 5570224147)) (node (lf 31339638464533) (lf 136351119769646) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232775721031) (lf 15234973722) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147495) (lf 122056126218266) (lf 8121147495) (lf 8121147495))) (node (node (lf 51131384569883) (lf 1116988374025961518) (lf 51131384569883) (lf 51131384569883)) (node (lf 105015911276699) (lf 139653412798566) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101305037) (lf 15235334214) (lf 15101305037) (lf 15101305037)) (node (lf 3383707) (lf 8191201136722760400934) (lf 3383707) (lf 3383707)))) (node (node (node (lf 172037) (lf 3178821) (lf 172037) (lf 172037)) (node (lf 15637815465) (lf 139647037456484) (lf 15637815465) (lf 15637815465)) (node (lf 8486466154191170060422) (lf 9372026952319524274228) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404873) (lf 82472901722126) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 80999653353768227677749252) (lf 3506553) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131404458762415) (lf 963882476215304220) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040845519) (lf 1022407284896333838) (lf 16040845519) (lf 16040845519)) (node (lf 17114718439) (lf 108861583835156) (lf 17114718439) (lf 17114718439))) (node (node (lf 12147925139) (lf 13825531982) (lf 12147925139) (lf 12147925139)) (node (lf 9002857885867424759972) (lf 14362001462) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976533143) (lf 1022420480512458788) (lf 122609976533143) (lf 122609976533143)) (node (lf 2039929) (lf 7969822190140798730272) (lf 2039929) (lf 2039929))) (node (node (lf 1297054836503805968) (lf 1144013270459334708) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 4094074909) (lf 1144008871808253996) (lf 4094074909) (lf 4094074909)) (node (lf 1144037465621446862) (lf 5903624713299868942348) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3260687) (lf 8117423173124600873008) (lf 3260687) (lf 3260687)))) (node (node (node (lf 139271) (lf 3195219) (lf 139271) (lf 139271)) (node (lf 1417261) (lf 15033171996) (lf 1417261) (lf 1417261)) (node (lf 15638012101) (lf 918836585276473402) (lf 15638012101) (lf 15638012101)) (node (lf 909411) (lf 8560081961807954444302) (lf 909411) (lf 909411))) (node (node (lf 9961593105863934074886) (lf 3539327) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 11216124826914795126800) (lf 131948912345116) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16174915785) (lf 1022418280415428628) (lf 16174915785) (lf 16174915785)) (node (lf 132507057856689) (lf 6936714444521079078934) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5972893719) (lf 16644087928) (lf 5972893719) (lf 5972893719)) (node (lf 1515577) (lf 113263388508236) (lf 1515577) (lf 1515577)) (node (lf 14564384969) (lf 1022418282294476848) (lf 14564384969) (lf 14564384969)) (node (lf 1121531563521802424) (lf 8560036937906308562980) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 8338730055520019054755) (lf 918836587491065914) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 140200551866543) (lf 7896017207143898185774) (lf 140200551866543) (lf 140200551866543)) (node (lf 123709890961569) (lf 5903651734897633214476) (lf 123709890961569) (lf 123709890961569)) (node (lf 3244315) (lf 120958627840056) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1384581) (lf 3391845) (lf 1384581) (lf 1384581)) (node (lf 103915460059277) (lf 1116987273641295900) (lf 103915460059277) (lf 103915460059277)) (node (lf 1679437) (lf 9150666042126304673878) (lf 1679437) (lf 1679437)) (node (lf 1663147) (lf 120955809267726) (lf 1663147) (lf 1663147))) (node (node (lf 9731956877) (lf 112159112134684) (lf 9731956877) (lf 9731956877)) (node (lf 16174686353) (lf 123156845821996) (lf 16174686353) (lf 16174686353)) (node (lf 14832836757) (lf 990874388038123542) (lf 14832836757) (lf 14832836757)) (node (lf 2023651) (lf 127553416003606) (lf 2023651) (lf 2023651))) (node (node (lf 14564139161) (lf 1080958477495304236) (lf 14564139161) (lf 14564139161)) (node (lf 16711622825) (lf 14362116182) (lf 16711622825) (lf 16711622825)) (node (lf 14832722075) (lf 1022425979681292348) (lf 14832722075) (lf 14832722075)) (node (lf 1720444884026638398) (lf 120957285662756) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1368103) (lf 1035940073407561804) (lf 1368103) (lf 1368103)) (node (lf 104465954111648) (lf 8265060175009817395246) (lf 104465954111648) (lf 104465954111648)) (node (lf 57731273252903) (lf 7969732107153134878732) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457325) (lf 118760007204926) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 548869) (lf 3522863) (lf 120959433146436) (lf 548869)) (node (lf 127004935774371) (lf 1144026464464650316) (lf 127004935774371) (lf 127004935774371)) (node (lf 5033746499) (lf 8486430111093989425198) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777063) (lf 8560036924712169029644) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1384601) (lf 3408231) (lf 1384601) (lf 1384601)) (node (lf 130304812916909) (lf 918829986595848220) (lf 130304812916909) (lf 130304812916909)) (node (lf 59929625468941) (lf 1144040757645852772) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584194637) (lf 82473304375316) (lf 7584194637) (lf 7584194637))) (node (node (lf 11879456909) (lf 123154228576284) (lf 11879456909) (lf 11879456909)) (node (lf 3557187603) (lf 139649520484396) (lf 3557187603) (lf 3557187603)) (node (lf 16443482261) (lf 1022405086678351898) (lf 16443482261) (lf 16443482261)) (node (lf 991349) (lf 7010510430214329516058) (lf 991349) (lf 991349))) (node (node (lf 12550627467) (lf 810743599498428462) (lf 12550627467) (lf 12550627467)) (node (lf 11584834534455804051498) (lf 15033204832) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 14765605018) (lf 1044959920737026108) (lf 14765605018) (lf 14765605018)) (node (lf 140204243271902) (lf 8117360117232259432486) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 1335431) (lf 3277113) (lf 1335431) (lf 1335431)) (node (lf 3825606697) (lf 1144031962157006934) (lf 3825606697) (lf 3825606697)) (node (lf 56630687948871) (lf 9371783757939645825076) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642343) (lf 108861046964236) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13624270987) (lf 3359091) (lf 13624270987) (lf 13624270987)) (node (lf 34637770743823) (lf 1144013269854748700) (lf 34637770743823) (lf 34637770743823)) (node (lf 43435743043599) (lf 1022425976460066828) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584210991) (lf 91269397528596) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013723795) (lf 11678048302) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740197) (lf 113261777895476) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232641470487) (lf 1022420480244023328) (lf 52232641470487) (lf 52232641470487)) (node (lf 8523800631) (lf 90170691190816) (lf 8523800631) (lf 8523800631))) (node (node (lf 51129505521677) (lf 918833288956182580) (lf 51129505521677) (lf 51129505521677)) (node (lf 846779546229620890) (lf 7527055302971760164908) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 69825364418639) (lf 1022439175968505948) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293449) (lf 108862791794726) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1351813) (lf 3162439) (lf 1351813) (lf 1351813)) (node (lf 3959808043) (lf 1144046255673950320) (lf 3959808043) (lf 3959808043)) (node (lf 5973286983) (lf 1144026463994478646) (lf 5973286983) (lf 5973286983)) (node (lf 136905372803241) (lf 87970459942926) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 112711552868493) (lf 3416479) (lf 112711552868493) (lf 112711552868493)) (node (lf 7010555477762724118670) (lf 1144026463994478620) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8781650092016033906830) (lf 1022435872199081998) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040714415) (lf 6125012669280108625942) (lf 16040714415) (lf 16040714415))) (node (node (lf 10256777027746147745798) (lf 15033171973) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 31339772796967) (lf 16643981366) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568621101206) (lf 1044959919126413348) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 13872496543863466033208) (lf 103364830920736) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10625756950164750401552) (lf 117656670355510) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12685058221) (lf 9371783753541599313964) (lf 12685058221) (lf 12685058221)) (node (lf 53332555800609) (lf 8117234002149041668108) (lf 53332555800609) (lf 53332555800609)) (node (lf 3227925) (lf 120958090969136) (lf 3227925) (lf 3227925)))) (node (node (node (lf 598033) (lf 3277145) (lf 598033) (lf 598033)) (node (lf 33538124849165) (lf 17046683676) (lf 33538124849165) (lf 33538124849165)) (node (lf 5302231115) (lf 9372026955618059157562) (lf 5302231115) (lf 5302231115)) (node (lf 614443) (lf 8560117990604973473806) (lf 614443) (lf 614443))) (node (node (lf 927820697673220230) (lf 94566925828124) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 97318524526737) (lf 1144040757645852700) (lf 97318524526737) (lf 97318524526737)) (node (lf 16175079569) (lf 1022439171136667668) (lf 16175079569) (lf 16175079569)) (node (lf 958563) (lf 96767089967126) (lf 958563) (lf 958563))) (node (node (lf 5972959257) (lf 17046757502) (lf 5972959257) (lf 5972959257)) (node (lf 66524279136281) (lf 131955086458956) (lf 66524279136281) (lf 66524279136281)) (node (lf 136903762043081) (lf 1044959919931719728) (lf 136903762043081) (lf 136903762043081)) (node (lf 7315628093) (lf 96768029491236) (lf 7315628093) (lf 7315628093))) (node (node (lf 88255274378863047984037892) (lf 1035930177802911802) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819308721) (lf 9371756733043346669614) (lf 12819308721) (lf 12819308721)) (node (lf 843875) (lf 8559982881516640485388) (lf 843875) (lf 843875)) (node (lf 3244321) (lf 107764756545596) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 155659) (lf 3309873) (lf 120959567364166) (lf 155659)) (node (lf 8486285992611741450374) (lf 113258758176846) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1017924579749298371) (lf 9150593962542034059310) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 135805726941383) (lf 96766418878476) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1138699) (lf 3211625) (lf 1138699) (lf 1138699)) (node (lf 130303739076749) (lf 95664222879772) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980237) (lf 9372063008604333998182) (lf 13758980237) (lf 13758980237)) (node (lf 7315693613) (lf 8117261028144852451348) (lf 7315693613) (lf 7315693613))) (node (node (lf 1450129) (lf 9060515868) (lf 1450129) (lf 1450129)) (node (lf 12148170899) (lf 112161863598126) (lf 12148170899) (lf 12148170899)) (node (lf 134155184308372) (lf 1022418280818081818) (lf 134155184308372) (lf 134155184308372)) (node (lf 958517) (lf 6936804518712649908250) (lf 958517) (lf 958517))) (node (node (lf 33537319477275) (lf 918829990421299246) (lf 33537319477275) (lf 33537319477275)) (node (lf 11584834533905444192282) (lf 139653010145376) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 53332555702301) (lf 12751495230) (lf 53332555702301) (lf 53332555702301)) (node (lf 1148553160883421374) (lf 7010591501604692099110) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1597579) (lf 3440955) (lf 1597579) (lf 1597579)) (node (lf 11879653543) (lf 1080987064797626464) (lf 11879653543) (lf 11879653543)) (node (lf 127008023060679) (lf 1080962874132430900) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454227529) (lf 122055186694156) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1155085) (lf 3539315) (lf 1155085) (lf 1155085)) (node (lf 97318524510375) (lf 126450682740764) (lf 97318524510375) (lf 97318524510375)) (node (lf 12322920488879339945998) (lf 1044959917515800588) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8523735119) (lf 101165002326036) (lf 8523735119) (lf 8523735119))) (node (node (lf 29139004465171) (lf 442375) (lf 29139004465171) (lf 29139004465171)) (node (lf 99517816152213) (lf 126455917625396) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110881991) (lf 1022438072430329888) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114800375) (lf 91270202834976) (lf 17114800375) (lf 17114800375))) (node (node (lf 51131384569877) (lf 98962757812231) (lf 51131384569877) (lf 51131384569877)) (node (lf 33539064504349) (lf 9371729710346070769708) (lf 33539064504349) (lf 33539064504349)) (node (lf 17114603743) (lf 15235530846) (lf 17114603743) (lf 17114603743)) (node (lf 3195149) (lf 6936804530807277813808) (lf 3195149) (lf 3195149)))) (node (node (node (lf 188423) (lf 3342663) (lf 188423) (lf 188423)) (node (lf 11611234443) (lf 11677319196) (lf 11611234443) (lf 11611234443)) (node (lf 7047159881) (lf 1144037459110920246) (lf 7047159881) (lf 7047159881)) (node (lf 1117020816129196200) (lf 90169483231246) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 918828891447050372) (lf 3539325) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781505959783715618958) (lf 1144031961552699420) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13893214353) (lf 15234875406) (lf 13893214353) (lf 13893214353)) (node (lf 13577312605488510992432) (lf 6789122477532624715798) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 963853893275631750) (lf 1089636) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 31339772698647) (lf 117660227125306) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348809) (lf 1022421580158320678) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905775325369) (lf 8560280130087163756576) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1335331) (lf 126452763508790) (lf 1335331) (lf 1335331)) (node (lf 69823216705591) (lf 9371981911925203976236) (lf 69823216705591) (lf 69823216705591)) (node (lf 1585320401323098144) (lf 6051207673089068548108) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3162391) (lf 7231970454783723536440) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1106053) (lf 3318163) (lf 1106053) (lf 1106053)) (node (lf 90673421238057828838834188) (lf 837764092583575580) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1679563) (lf 8855446073854818779212) (lf 1679563) (lf 1679563)) (node (lf 1941707) (lf 103363622961166) (lf 1941707) (lf 1941707))) (node (node (lf 1187857) (lf 95666571690012) (lf 1187857) (lf 1187857)) (node (lf 16174686383) (lf 95669054717996) (lf 16174686383) (lf 16174686383)) (node (lf 1080987069697327248) (lf 1022405086409916438) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 974899) (lf 8117414151631694954518) (lf 974899) (lf 974899))) (node (node (lf 12416393367) (lf 94566925910060) (lf 12416393367) (lf 12416393367)) (node (lf 11511308765289750265880) (lf 123159127523406) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 15101272217) (lf 1022420481854636088) (lf 15101272217) (lf 15101272217)) (node (lf 208914457788476) (lf 8560118002699601379364) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 99517413499043) (lf 1144016568994218042) (lf 99517413499043) (lf 99517413499043)) (node (lf 12685090977) (lf 1144009971319881774) (lf 12685090977) (lf 12685090977)) (node (lf 1859779) (lf 8117288045344570212364) (lf 1859779) (lf 1859779)) (node (lf 3227941) (lf 118759872987196) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548883) (lf 3522869) (lf 122060286967896) (lf 548883)) (node (lf 1384489) (lf 1008923973335646294) (lf 1384489) (lf 1384489)) (node (lf 13758931139) (lf 9371981913024715604014) (lf 13758931139) (lf 13758931139)) (node (lf 9076870068535266394278) (lf 7010609501709550452748) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5033385995) (lf 3506539) (lf 5033385995) (lf 5033385995)) (node (lf 8707655931444491223180) (lf 1144009971319816220) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13758931085) (lf 1022401787203895308) (lf 13758931085) (lf 13758931085)) (node (lf 16175177933) (lf 6936696429023057936404) (lf 16175177933) (lf 16175177933))) (node (node (lf 5570207763) (lf 131948911755271) (lf 5570207763) (lf 5570207763)) (node (lf 1482805) (lf 11677761582) (lf 1482805) (lf 1482805)) (node (lf 52232775721043) (lf 1022435873004388378) (lf 52232775721043) (lf 52232775721043)) (node (lf 2007221) (lf 104463939911706) (lf 2007221) (lf 2007221))) (node (node (lf 51129237069845) (lf 95666572132398) (lf 51129237069845) (lf 51129237069845)) (node (lf 103916399648939) (lf 17046683748) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843421) (lf 1022438074980466758) (lf 1843421) (lf 1843421)) (node (lf 3482023) (lf 7010609516003201613862) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7158066364012550996100) (lf 3244351) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416524453) (lf 136348368306276) (lf 12416524453) (lf 12416524453)) (node (lf 127008023109831) (lf 9150620987438333214772) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642281) (lf 81373390077966) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 42333143965709) (lf 3424633) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318524477583) (lf 1080966172666970140) (lf 97318524477583) (lf 97318524477583)) (node (lf 14966972615) (lf 1022399588314824718) (lf 14966972615) (lf 14966972615)) (node (lf 17114734831) (lf 104463537258516) (lf 17114734831) (lf 17114734831))) (node (node (lf 10182836931263069331460) (lf 13691297868) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 134702591025317) (lf 12482723894) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441649815) (lf 1022408385884373028) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783959) (lf 8117360113933724549152) (lf 17114783959) (lf 17114783959))) (node (node (lf 1318945) (lf 1116991671687872519) (lf 1318945) (lf 1318945)) (node (lf 4094124061) (lf 8264952087519248678956) (lf 4094124061) (lf 4094124061)) (node (lf 17114587351) (lf 6493893502061884063756) (lf 17114587351) (lf 17114587351)) (node (lf 3162383) (lf 8117414165925346115632) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1237127) (lf 3440975) (lf 1237127) (lf 1237127)) (node (lf 12550758563) (lf 13690830876) (lf 12550758563) (lf 12550758563)) (node (lf 15638012103) (lf 1144046255204073526) (lf 15638012103) (lf 15638012103)) (node (lf 893027) (lf 91268994875406) (lf 893027) (lf 893027))) (node (node (lf 9961448974183116652550) (lf 3441023) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 62125695672361) (lf 1117015860944044060) (lf 62125695672361) (lf 62125695672361)) (node (lf 15101190289) (lf 1022407285298987028) (lf 15101190289) (lf 15101190289)) (node (lf 132507192074417) (lf 87970996813846) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1677910037) (lf 15436144742) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730989123407855638) (lf 131953878499386) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103972048137830297584074776) (lf 1022439172344627238) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 136904835801273) (lf 6936723459416915230756) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12013838499) (lf 139646903238710) (lf 12013838499) (lf 12013838499)) (node (lf 12819325103) (lf 6862999539014284247086) (lf 12819325103) (lf 12819325103)) (node (lf 123710025179297) (lf 7969669056758351577100) (lf 123710025179297) (lf 123710025179297)) (node (lf 3293463) (lf 104465953177656) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1646727) (lf 3490145) (lf 1646727) (lf 1646727)) (node (lf 97318390292621) (lf 94564711235612) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893197963) (lf 9372062994310682837068) (lf 13893197963) (lf 13893197963)) (node (lf 1958059) (lf 107761669537806) (lf 1958059) (lf 1958059))) (node (node (lf 2214731789) (lf 9060139036) (lf 2214731789) (lf 2214731789)) (node (lf 16174686381) (lf 112161729380396) (lf 16174686381) (lf 16174686381)) (node (lf 1522263958621798418) (lf 1022421579084578838) (lf 1522263958621798418) (lf 1522263958621798418)) (node (lf 2023669) (lf 118757322850326) (lf 2023669) (lf 2023669))) (node (node (lf 14563877013) (lf 963864887183458348) (lf 14563877013) (lf 14563877013)) (node (lf 16711622837) (lf 136353267253326) (lf 16711622837) (lf 16711622837)) (node (lf 9150593986187843141784) (lf 1022439173552586808) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1720444884563640414) (lf 103365099356196) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 810740302977712260) (lf 1008918475777507404) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 104466222612656) (lf 837765194913890350) (lf 104466222612656) (lf 104466222612656)) (node (lf 107598678076773038304280612) (lf 6789140486433576091660) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227943) (lf 122058407919676) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335429) (lf 3473719) (lf 127558247841886) (lf 1335429)) (node (lf 7046766631) (lf 1080981567239487574) (lf 7046766631) (lf 7046766631)) (node (lf 47834058006599) (lf 1035926877187260468) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129454243941) (lf 103363488743436) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11476770955) (lf 3408241) (lf 11476770955) (lf 11476770955)) (node (lf 1433647) (lf 98962757812252) (lf 1433647) (lf 1433647)) (node (lf 121509793800333) (lf 1022413881831981068) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 6789140490831622602772) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 11543814188) (lf 10134659219) (lf 10134659219)) (node (lf 33538661720085) (lf 139649654702126) (lf 33538661720085) (lf 33538661720085)) (node (lf 65427317923927) (lf 1022407286104293408) (lf 65427317923927) (lf 65427317923927)) (node (lf 8121147479) (lf 127553684439066) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143888187405) (lf 1144009971790233646) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911211163) (lf 136355548954736) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826911) (lf 1022438076188426328) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 103365233573926) (lf 3178761) (lf 3178761)))) (node (node (node (lf 303109) (lf 3195205) (lf 303109) (lf 303109)) (node (lf 15637881001) (lf 1080990363332509798) (lf 15637881001) (lf 15637881001)) (node (lf 8486466157489772093574) (lf 918836583665713206) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 132506789404841) (lf 84671925010446) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 81000833945388945089052676) (lf 3187075) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131403519221903) (lf 112156897542172) (lf 131403519221903) (lf 131403519221903)) (node (lf 14966972559) (lf 1022408384407977998) (lf 14966972559) (lf 14966972559)) (node (lf 16040911055) (lf 118757188632596) (lf 16040911055) (lf 16040911055))) (node (node (lf 12147957909) (lf 14362001413) (lf 12147957909) (lf 12147957909)) (node (lf 9002857885867424759956) (lf 15033172022) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804653068439) (lf 1022421580024102948) (lf 135804653068439) (lf 135804653068439)) (node (lf 66528305946681) (lf 8117396142730743578656) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10625756950164750401552) (lf 102263507337270) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 4094009373) (lf 7527109346167288709164) (lf 4094009373) (lf 4094009373)) (node (lf 1843297) (lf 6051198665889813790732) (lf 1843297) (lf 1843297)) (node (lf 3293455) (lf 104465416306736) (lf 3293455) (lf 3293455)))) (node (node (node (lf 204807) (lf 3424599) (lf 204807) (lf 204807)) (node (lf 26941055131661) (lf 819228) (lf 26941055131661) (lf 26941055131661)) (node (lf 1777865) (lf 8265069188806141919290) (lf 1777865) (lf 1777865)) (node (lf 909387) (lf 96766553096206) (lf 909387) (lf 909387))) (node (node (lf 96216999387275) (lf 136348368306183) (lf 96216999387275) (lf 96216999387275)) (node (lf 11216124826914795094032) (lf 136347495727132) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16175079629) (lf 1022420479438716948) (lf 16175079629) (lf 16175079629)) (node (lf 16175177905) (lf 90170020102166) (lf 16175177905) (lf 16175177905))) (node (node (lf 2214797333) (lf 16644104312) (lf 2214797333) (lf 2214797333)) (node (lf 31339772813353) (lf 117661435084876) (lf 31339772813353) (lf 31339772813353)) (node (lf 16711885015) (lf 1022420481317765168) (lf 16711885015) (lf 16711885015)) (node (lf 9187586568371679461560) (lf 91270471270436) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1351717) (lf 927843786745823290) (lf 1351717) (lf 1351717)) (node (lf 139650796044462) (lf 8264952088618760306734) (lf 139650796044462) (lf 139650796044462)) (node (lf 15101304993) (lf 6493947545257412608012) (lf 15101304993) (lf 15101304993)) (node (lf 3277083) (lf 122058139484216) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1646725) (lf 3424613) (lf 1646725) (lf 1646725)) (node (lf 103915728511141) (lf 1144008871808172060) (lf 103915728511141) (lf 103915728511141)) (node (lf 51132458688581) (lf 1035951066443448416) (lf 51132458688581) (lf 51132458688581)) (node (lf 1071986468854513834) (lf 122055320911886) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 10805715087) (lf 112159246352412) (lf 10805715087) (lf 10805715087)) (node (lf 8855234388183685070992) (lf 11543543852) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16443449541) (lf 1022438071759241238) (lf 16443449541) (lf 16443449541)) (node (lf 2023603) (lf 6493974574551758274586) (lf 2023603) (lf 2023603))) (node (node (lf 7969822190145161576596) (lf 1116987274514333740) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16711622809) (lf 126458199326806) (lf 16711622809) (lf 16711622809)) (node (lf 14966939803) (lf 1022435875286089788) (lf 14966939803) (lf 14966939803)) (node (lf 14093884494345342271550) (lf 122056797306916) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 56628540153895) (lf 1035940073541779532) (lf 56628540153895) (lf 56628540153895)) (node (lf 103366442483872) (lf 918829988206706734) (lf 103366442483872) (lf 103366442483872)) (node (lf 108203214782563847118798918) (lf 90169349013516) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522861) (lf 120959030493246) (lf 3522861) (lf 3522861)))))) (node (node (node (node (node (lf 90119) (lf 3178801) (lf 122058944790596) (lf 90119)) (node (lf 127005338443943) (lf 963883578881130574) (lf 127005338443943) (lf 127005338443943)) (node (lf 5570617411) (lf 963865984480493614) (lf 5570617411) (lf 5570617411)) (node (lf 135805324288199) (lf 91268860657676) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1646745) (lf 3424615) (lf 1646745) (lf 1646745)) (node (lf 130304007577741) (lf 927837185984806940) (lf 130304007577741) (lf 130304007577741)) (node (lf 12249124504285601153092) (lf 1144046255204073572) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7584194605) (lf 5903651739295679725588) (lf 7584194605) (lf 7584194605))) (node (node (lf 1187981) (lf 123154362794012) (lf 1187981) (lf 1187981)) (node (lf 3959873587) (lf 98967723868206) (lf 3959873587) (lf 3959873587)) (node (lf 16443285653) (lf 1022407285701640218) (lf 16443285653) (lf 16443285653)) (node (lf 8121131109) (lf 91269800181786) (lf 8121131109) (lf 8121131109))) (node (node (lf 102264984453258) (lf 95666437537838) (lf 102264984453258) (lf 102264984453258)) (node (lf 11584834534455804051482) (lf 126458870415456) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14899822746) (lf 12617277500) (lf 14899822746) (lf 14899822746)) (node (lf 140204243271870) (lf 8560081975002093977638) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 1597575) (lf 3309881) (lf 1597575) (lf 1597575)) (node (lf 7046832169) (lf 123154228609120) (lf 7046832169) (lf 7046832169)) (node (lf 98530627489893313900199942) (lf 8486511179185817124916) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243913) (lf 118756651761676) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 11476885643) (lf 3391859) (lf 11476885643) (lf 11476885643)) (node (lf 34637770711055) (lf 102258474139676) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232104501263) (lf 1022435872064864268) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523735143) (lf 96766955749396) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013756563) (lf 12080685108) (lf 12013756563) (lf 12013756563)) (node (lf 101716973740181) (lf 117659824472116) (lf 101716973740181) (lf 101716973740181)) (node (lf 47834326425623) (lf 1022421579755667488) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986798679) (lf 7010510433512864399392) (lf 7986798679) (lf 7986798679))) (node (node (lf 51131384602653) (lf 927840488210939956) (lf 51131384602653) (lf 51131384602653)) (node (lf 855786745484361882) (lf 8264925065921484406828) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1576312652513853518) (lf 1044959922884509788) (lf 1576312652513853518) (lf 1576312652513853518)) (node (lf 3326217) (lf 118758396592166) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1613957) (lf 3211591) (lf 1613957) (lf 1613957)) (node (lf 11745468587) (lf 1144050653720461432) (lf 11745468587) (lf 11745468587)) (node (lf 7047028807) (lf 1144027563506122806) (lf 7047028807) (lf 7047028807)) (node (lf 1117024664621465800) (lf 6125057700878335901710) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 774698310208405636) (lf 3441021) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781505959783715651750) (lf 1008919572671741980) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13893214409) (lf 1022438071222370318) (lf 13893214409) (lf 13893214409)) (node (lf 9372026984762097385646) (lf 7010456384819777716246) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 84023517546404981246148614) (lf 15033475168) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638441930791) (lf 17046683702) (lf 34638441930791) (lf 34638441930791)) (node (lf 1108004270018969750) (lf 15235055652) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 113643491687329514818043960) (lf 104464342564896) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 15100813465) (lf 123154228576310) (lf 15100813465) (lf 15100813465)) (node (lf 103916332548268) (lf 8855446056262632734764) (lf 103916332548268) (lf 103916332548268)) (node (lf 1585320401457348696) (lf 8559955859918876213260) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3277077) (lf 122057602613296) (lf 3277077) (lf 3277077)))) (node (node (node (lf 598041) (lf 3342681) (lf 598041) (lf 598041)) (node (lf 90671650296583557193433100) (lf 783720896249823260) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12175202411205714526218) (lf 9372062984415078187066) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 13355938164704931299370) (lf 101164599672846) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 7600842263877932630150) (lf 94567060045852) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 132503030849709) (lf 1117024657037197340) (lf 132503030849709) (lf 132503030849709)) (node (lf 1080987069697327304) (lf 1044959918052671508) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 958547) (lf 6936804516513626652694) (lf 958547) (lf 958547))) (node (node (lf 5973155865) (lf 783720902088310828) (lf 5973155865) (lf 5973155865)) (node (lf 66524279119913) (lf 136353133035596) (lf 66524279119913) (lf 66524279119913)) (node (lf 136903762043033) (lf 11811971120) (lf 136903762043033) (lf 136903762043033)) (node (lf 208914994790492) (lf 6936804524210208047140) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 88255274414891845003001860) (lf 1080966174076698682) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819308705) (lf 1008901980485500974) (lf 12819308705) (lf 12819308705)) (node (lf 811075) (lf 84671790792716) (lf 811075) (lf 811075)) (node (lf 3277089) (lf 8117459208518689669180) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 286731) (lf 3375413) (lf 122059079008326) (lf 286731)) (node (lf 1035920284480454790) (lf 1080977169192976462) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1613893) (lf 9371954891426951331886) (lf 1613893) (lf 1613893)) (node (lf 131407143297191) (lf 6936804511016068513804) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1006739467) (lf 3359083) (lf 1006739467) (lf 1006739467)) (node (lf 130304812884109) (lf 1035923578652311580) (lf 130304812884109) (lf 130304812884109)) (node (lf 121509793849485) (lf 1022395190134030348) (lf 121509793849485) (lf 121509793849485)) (node (lf 893005) (lf 8559982885914686996500) (lf 893005) (lf 893005))) (node (node (lf 1204243) (lf 126450682527751) (lf 1204243) (lf 1204243)) (node (lf 12550824099) (lf 113261375242286) (lf 12550824099) (lf 12550824099)) (node (lf 134154915709076) (lf 1022420479841370138) (lf 134154915709076) (lf 134154915709076)) (node (lf 7852564533) (lf 101165404979226) (lf 7852564533) (lf 7852564533))) (node (node (lf 51129505521691) (lf 1008901982968873006) (lf 51129505521691) (lf 51129505521691)) (node (lf 105016045559987) (lf 15435874404) (lf 105016045559987) (lf 105016045559987)) (node (lf 6510321693) (lf 15235268670) (lf 6510321693) (lf 6510321693)) (node (lf 3162371) (lf 8117396146029278461990) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335443) (lf 3473723) (lf 1335443) (lf 1335443)) (node (lf 12416524455) (lf 126452763508836) (lf 12416524455) (lf 12416524455)) (node (lf 118211393151171) (lf 1116991671688265780) (lf 118211393151171) (lf 118211393151171)) (node (lf 62129454227497) (lf 127552744914956) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 24740957888523) (lf 3252619) (lf 24740957888523) (lf 24740957888523)) (node (lf 105015240155307) (lf 136347495350300) (lf 105015240155307) (lf 105015240155307)) (node (lf 13893198023) (lf 9396051980) (lf 13893198023) (lf 13893198023)) (node (lf 8523735087) (lf 7010609506107596963860) (lf 8523735087) (lf 8523735087))) (node (node (lf 83417800140907063963435012) (lf 1105974) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103916265447589) (lf 131953475846196) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804653084887) (lf 1022439171941974048) (lf 135804653084887) (lf 135804653084887)) (node (lf 16712130791) (lf 6789194540624220913696) (lf 16712130791) (lf 16712130791))) (node (node (lf 51131384569869) (lf 1035926879268028468) (lf 51131384569869) (lf 51131384569869)) (node (lf 4094124085) (lf 6862999537914772619308) (lf 4094124085) (lf 4094124085)) (node (lf 140202833862871) (lf 15571116136) (lf 140202833862871) (lf 140202833862871)) (node (lf 3244301) (lf 8117396151526836600880) (lf 3244301) (lf 3244301)))) (node (node (node (lf 319495) (lf 3342667) (lf 319495) (lf 319495)) (node (lf 11745452195) (lf 12080021532) (lf 11745452195) (lf 11745452195)) (node (lf 13490512069) (lf 139646433263670) (lf 13490512069) (lf 13490512069)) (node (lf 9150666052579047833768) (lf 6936723447322287325198) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 918828891648401540) (lf 3359103) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8781505959233624260750) (lf 123152013983772) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101190345) (lf 1022399588717477908) (lf 15101190345) (lf 15101190345)) (node (lf 1657386792662171696) (lf 7010483406417541988374) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 117657945956486) (lf 1106020) (lf 117657945956486) (lf 117657945956486)) (node (lf 34638307581975) (lf 123157785346106) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769431) (lf 1022425978204897318) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905641238745) (lf 120957017227296) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 2617548835) (lf 131950321729590) (lf 2617548835) (lf 2617548835)) (node (lf 69823216705583) (lf 9372026947921477763116) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025212121) (lf 6124994649384040972300) (lf 123710025212121) (lf 123710025212121)) (node (lf 3211543) (lf 7305757431078695960632) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1187975) (lf 3375457) (lf 1187975) (lf 1187975)) (node (lf 90673421238059478307602444) (lf 918828887084204060) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13758980235) (lf 1144026463994675276) (lf 13758980235) (lf 13758980235)) (node (lf 1941675) (lf 8117423154432903200782) (lf 1941675) (lf 1941675))) (node (node (lf 1140973581) (lf 98964972404764) (lf 1140973581) (lf 1140973581)) (node (lf 11879686313) (lf 98967589650476) (lf 11879686313) (lf 11879686313)) (node (lf 1080987069697294480) (lf 1022408384944848918) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 811091) (lf 103364159832086) (lf 811091) (lf 811091))) (node (node (lf 14563877015) (lf 837764097616855084) (lf 14563877015) (lf 14563877015)) (node (lf 11511308765289616048152) (lf 13825245262) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 16711885001) (lf 1022421581366280248) (lf 16711885001) (lf 16711885001)) (node (lf 1711431637323710524) (lf 101166076067876) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 99517413531813) (lf 927853682350473292) (lf 99517413531813) (lf 99517413531813)) (node (lf 12685025441) (lf 7527109347266800336942) (lf 12685025441) (lf 12685025441)) (node (lf 1859747) (lf 8560009903114404757516) (lf 1859747) (lf 1859747)) (node (lf 3260709) (lf 8560280145480326545468) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359031) (lf 127557845188696) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 117656670470230) (lf 2751782949) (lf 2751782949)) (node (lf 13758963909) (lf 9372026949020989390894) (lf 13758963909) (lf 13758963909)) (node (lf 8781695141208057757862) (lf 8117414146134136815628) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 80396297311661228071944203) (lf 3539307) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 8707709976289488486540) (lf 98959670804508) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15906611405) (lf 1022405085738827788) (lf 15906611405) (lf 15906611405)) (node (lf 16175177901) (lf 8117288049742616723476) (lf 16175177901) (lf 16175177901))) (node (node (lf 1812127763) (lf 136348368306204) (lf 1812127763) (lf 1812127763)) (node (lf 33538930286629) (lf 126455514972206) (lf 33538930286629) (lf 33538930286629)) (node (lf 48934106587207) (lf 1022438072027676698) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023543) (lf 118757591285786) (lf 2023543) (lf 2023543))) (node (node (lf 33537051025421) (lf 1035923580733145134) (lf 33537051025421) (lf 33537051025421)) (node (lf 103916399648923) (lf 131956831289446) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101305037) (lf 1022439174492110918) (lf 15101305037) (lf 15101305037)) (node (lf 3514795) (lf 7231970444888118886438) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1089541) (lf 3350935) (lf 1089541) (lf 1089541)) (node (lf 15637749925) (lf 136347495727111) (lf 15637749925) (lf 15637749925)) (node (lf 7896134315035445444742) (lf 9371981916323250487348) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108807751456828358694338600) (lf 6051207674188580175886) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 42334217707533) (lf 3449251) (lf 42334217707533) (lf 42334217707533)) (node (lf 131403519221927) (lf 1116994970222805020) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040714439) (lf 1022401787338113038) (lf 16040714439) (lf 16040714439)) (node (lf 16175194319) (lf 7305793440084505690132) (lf 16175194319) (lf 16175194319))) (node (node (lf 99516071190675) (lf 13691314252) (lf 99516071190675) (lf 99516071190675)) (node (lf 103915996881045) (lf 13690830902) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804250415255) (lf 1022413883442593828) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577781975) (lf 96767761055776) (lf 16577781975) (lf 16577781975))) (node (node (lf 53328528777241) (lf 1144013269854748677) (lf 53328528777241) (lf 53328528777241)) (node (lf 33538661785629) (lf 9371756731943835041836) (lf 33538661785629) (lf 33538661785629)) (node (lf 17114587343) (lf 78074720927756) (lf 17114587343) (lf 17114587343)) (node (lf 3211535) (lf 8191201142220318539824) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1368199) (lf 3457359) (lf 1368199) (lf 1368199)) (node (lf 12550758539) (lf 13825064988) (lf 12550758539) (lf 12550758539)) (node (lf 1646789) (lf 1144050653250650166) (lf 1646789) (lf 1646789)) (node (lf 893003) (lf 7969786151448175050766) (lf 893003) (lf 893003))) (node (node (lf 9961593089371192508422) (lf 3473791) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 62125695672337) (lf 1144037459110920220) (lf 62125695672337) (lf 62125695672337)) (node (lf 16174932113) (lf 1022408384810631188) (lf 16174932113) (lf 16174932113)) (node (lf 16175194289) (lf 6125057705276382412822) (lf 16175194289) (lf 16175194289))) (node (node (lf 2214797335) (lf 16107217008) (lf 2214797335) (lf 2214797335)) (node (lf 93696104703966975552176150) (lf 136351925076026) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12691900407449987383320) (lf 1044959919260631078) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1121531563521933528) (lf 7010510435711887654948) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 11476983971) (lf 139646432886791) (lf 11476983971) (lf 11476983971)) (node (lf 17114325179) (lf 7527082325669036064814) (lf 17114325179) (lf 17114325179)) (node (lf 15101321377) (lf 8191029985643268849676) (lf 15101321377) (lf 15101321377)) (node (lf 3326231) (lf 118759604551736) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1187973) (lf 3514795) (lf 1187973) (lf 1187973)) (node (lf 103915460059301) (lf 1035922479140667420) (lf 103915460059301) (lf 103915460059301)) (node (lf 1663171) (lf 1117010363385938006) (lf 1663171) (lf 1663171)) (node (lf 1859787) (lf 108861181181966) (lf 1859787) (lf 1859787))) (node (node (lf 3288473613) (lf 102263507337244) (lf 3288473613) (lf 3288473613)) (node (lf 132503030833297) (lf 113261241024556) (lf 132503030833297) (lf 132503030833297)) (node (lf 14832836805) (lf 1022425977131155478) (lf 14832836805) (lf 14832836805)) (node (lf 2007267) (lf 120956346138646) (lf 2007267) (lf 2007267))) (node (node (lf 12416458905) (lf 94566926286892) (lf 12416458905) (lf 12416458905)) (node (lf 136901614280873) (lf 139651802185806) (lf 136901614280873) (lf 136901614280873)) (node (lf 14967087307) (lf 15235219512) (lf 14967087307) (lf 14967087307)) (node (lf 1720444884563640382) (lf 104464611000356) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 810742502000967812) (lf 112159112331340) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 104466222612640) (lf 9150422825756193669166) (lf 104466222612640) (lf 104466222612640)) (node (lf 107598678076771388835266596) (lf 6936714439023520940044) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260711) (lf 127555966140476) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1597573) (lf 3522871) (lf 1597573) (lf 1597573)) (node (lf 3288670245) (lf 1117010364258517078) (lf 3288670245) (lf 3288670245)) (node (lf 56630151028807) (lf 1144013269854765108) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500755045) (lf 104463000387596) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 13624254603) (lf 3441009) (lf 13624254603) (lf 13624254603)) (node (lf 34637904994343) (lf 1035926877187244060) (lf 34637904994343) (lf 34637904994343)) (node (lf 130306960629901) (lf 1022418279878557708) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584211047) (lf 7010501419716539875348) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403094675) (lf 11543830572) (lf 10403094675) (lf 10403094675)) (node (lf 93091568025198314593337380) (lf 12080037940) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232775720983) (lf 1022408385615937568) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147447) (lf 6125057710773940551712) (lf 8121147447) (lf 8121147447))) (node (node (lf 33537319477269) (lf 1144009971924451374) (lf 33537319477269) (lf 33537319477269)) (node (lf 855787295844221098) (lf 139654083887216) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332690001999) (lf 1022439175700070488) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211529) (lf 7231979452087373643814) (lf 3211529) (lf 3211529)))) (node (node (node (lf 565253) (lf 3260741) (lf 565253) (lf 565253)) (node (lf 1400875) (lf 1117019160351539302) (lf 1400875) (lf 1400875)) (node (lf 8486466157489704943750) (lf 1008908577555300406) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835915977) (lf 6493974567954688507918) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 81000834017446539126980612) (lf 3219847) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015105904807) (lf 1035940071326973980) (lf 105015105904807) (lf 105015105904807)) (node (lf 16040714383) (lf 1022418280012775438) (lf 16040714383) (lf 16040714383)) (node (lf 16040911023) (lf 120956211920916) (lf 16040911023) (lf 16040911023))) (node (node (lf 810731505810817156) (lf 14362386518) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002839869819446395028) (lf 819254) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116066455) (lf 1022435873675477028) (lf 135804116066455) (lf 135804116066455)) (node (lf 66527500640313) (lf 101165807632416) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1297089471455658008) (lf 112159112134710) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 12685107381) (lf 8264979109117012951084) (lf 12685107381) (lf 12685107381)) (node (lf 53332690051161) (lf 6789068428839538032652) (lf 53332690051161) (lf 53332690051161)) (node (lf 3326223) (lf 107763951239216) (lf 3326223) (lf 3326223)))) (node (node (node (lf 598023) (lf 3178841) (lf 598023) (lf 598023)) (node (lf 33538393350181) (lf 15435874332) (lf 33538393350181) (lf 33538393350181)) (node (lf 1908937) (lf 8855446063959214129210) (lf 1908937) (lf 1908937)) (node (lf 909355) (lf 6936804512115580141582) (lf 909355) (lf 909355))) (node (node (lf 113811198713999) (lf 1089564) (lf 113811198713999) (lf 113811198713999)) (node (lf 11216124826914660876304) (lf 139646433263644) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 15101173905) (lf 1022425976996937748) (lf 15101173905) (lf 15101173905)) (node (lf 16175145137) (lf 6936723451720333836310) (lf 16175145137) (lf 16175145137))) (node (node (lf 3825410069) (lf 17046683653) (lf 3825410069) (lf 3825410069)) (node (lf 31339772813337) (lf 123158993305676) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564384921) (lf 1022435874480783408) (lf 14564384921) (lf 14564384921)) (node (lf 1121531562716496056) (lf 6789194542823244169252) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 29140078338083) (lf 963872583764852794) (lf 29140078338083) (lf 29140078338083)) (node (lf 12819341497) (lf 810743597149618222) (lf 12819341497) (lf 12819341497)) (node (lf 15101272225) (lf 6789095450437302304780) (lf 15101272225) (lf 15101272225)) (node (lf 3490077) (lf 127555697705016) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1253521) (lf 3457381) (lf 1253521) (lf 1253521)) (node (lf 97318390243469) (lf 810743593928343580) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 1080987063388242016) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 127552879132686) (lf 1941613) (lf 1941613))) (node (node (lf 11879456911) (lf 113258623778844) (lf 11879456911) (lf 11879456911)) (node (lf 1466419) (lf 126455380754476) (lf 1466419) (lf 1466419)) (node (lf 14564237461) (lf 1022439171270885398) (lf 14564237461) (lf 14564237461)) (node (lf 1859763) (lf 6936696432321592819738) (lf 1859763) (lf 1859763))) (node (node (lf 1269787) (lf 1144008872278605868) (lf 1269787) (lf 1269787)) (node (lf 1116994424494424216) (lf 131955757547606) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 14899970250) (lf 990895278759051324) (lf 14899970250) (lf 14899970250)) (node (lf 140204310388959) (lf 127554355527716) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 56628540203047) (lf 1080976069681348684) (lf 56628540203047) (lf 56628540203047)) (node (lf 1597507) (lf 7896134300734210031662) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798886) (lf 6936723446222775697420) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408175) (lf 122058542137406) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 155655) (lf 3211569) (lf 8191327255104513048646) (lf 155655)) (node (lf 127005338427555) (lf 1008919575154917454) (lf 127005338427555) (lf 127005338427555)) (node (lf 13356277955) (lf 1008901980754280494) (lf 13356277955) (lf 13356277955)) (node (lf 135805324288167) (lf 6936768482219049484300) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1646761) (lf 3457383) (lf 1646761) (lf 1646761)) (node (lf 103915460010125) (lf 963865983540641820) (lf 103915460010125) (lf 103915460010125)) (node (lf 12249124504285601153036) (lf 1144050653250650212) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 893029) (lf 6789095454835348815892) (lf 893029) (lf 893029))) (node (node (lf 11879587985) (lf 8926298140) (lf 11879587985) (lf 11879587985)) (node (lf 12550840499) (lf 11677384750) (lf 12550840499) (lf 12550840499)) (node (lf 134155184308420) (lf 1022408385213284378) (lf 134155184308420) (lf 134155184308420)) (node (lf 8121131061) (lf 6936768489915630878746) (lf 8121131061) (lf 8121131061))) (node (node (lf 18143888236565) (lf 95666571755566) (lf 18143888236565) (lf 18143888236565)) (node (lf 11584834534455803985946) (lf 131956428636256) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1810525) (lf 15235252284) (lf 1810525) (lf 1810525)) (node (lf 140204243140798) (lf 96768163708966) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 1204363) (lf 3359035) (lf 1204363) (lf 1204363)) (node (lf 7046897705) (lf 123154362826848) (lf 7046897705) (lf 7046897705)) (node (lf 98531217821732469624815622) (lf 9371954894725486215220) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500754985) (lf 8560280119092047478796) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 13624369291) (lf 3424627) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943850287122169894) (lf 117653515976732) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12322920488879339946054) (lf 1022438071088152588) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7449927759) (lf 6936804515414115024916) (lf 7449927759) (lf 7449927759))) (node (node (lf 801725406134829203) (lf 12080701492) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 103915996995749) (lf 123157382692916) (lf 103915996995749) (lf 103915996995749)) (node (lf 52232641372183) (lf 1022425977802244128) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798647) (lf 7969741125347505913888) (lf 7986798647) (lf 7986798647))) (node (node (lf 33537050976269) (lf 963869285229969460) (lf 33537050976269) (lf 33537050976269)) (node (lf 1548349) (lf 783720899873718316) (lf 1548349) (lf 1548349)) (node (lf 15101321431) (lf 15235514460) (lf 15101321431) (lf 15101321431)) (node (lf 3490059) (lf 120957419880486) (lf 3490059) (lf 3490059)))) (node (node (node (lf 1105927) (lf 3260743) (lf 1105927) (lf 1105927)) (node (lf 11611234467) (lf 1144050653854679160) (lf 11611234467) (lf 11611234467)) (node (lf 5973286981) (lf 1035945568885194806) (lf 5973286981) (lf 5973286981)) (node (lf 1117024664621465768) (lf 7305649321597894688782) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 918813498284261508) (lf 3473789) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781442908838841073806) (lf 1080977167783411740) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15101190349) (lf 1022439170734014478) (lf 15101190349) (lf 15101190349)) (node (lf 1974385) (lf 84672461881366) (lf 1974385) (lf 1974385))) (node (node (lf 10256777044238889312262) (lf 15033171975) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 34638441930775) (lf 112162668904506) (lf 34638441930775) (lf 34638441930775)) (node (lf 1108007568553853078) (lf 1022413883576811558) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905775456473) (lf 108862389141536) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 15100813457) (lf 123154362794038) (lf 15100813457) (lf 15100813457)) (node (lf 1564735) (lf 9371954890327439704108) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348640) (lf 81373255860236) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3293461) (lf 127555160834096) (lf 3293461) (lf 3293461)))) (node (node (node (lf 598057) (lf 3342685) (lf 598057) (lf 598057)) (node (lf 90673421238059478307651620) (lf 810742494416699420) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893214411) (lf 1008918473428697164) (lf 13893214411) (lf 13893214411)) (node (lf 1958125) (lf 8117414147233648443406) (lf 1958125) (lf 1958125))) (node (node (lf 927837190414786694) (lf 95660598853637) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11879702697) (lf 1144046255204073500) (lf 11879702697) (lf 11879702697)) (node (lf 1008919579920498832) (lf 15234924564) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 958515) (lf 101165136543766) (lf 958515) (lf 958515))) (node (node (lf 10268893333) (lf 783720902222528556) (lf 10268893333) (lf 10268893333)) (node (lf 11511025036863824265240) (lf 139651667968076) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101272265) (lf 15235153968) (lf 15101272265) (lf 15101272265)) (node (lf 208914994790460) (lf 7010591500505180471332) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 95119098552483) (lf 1116994971095728186) (lf 95119098552483) (lf 95119098552483)) (node (lf 12819243169) (lf 95664222945326) (lf 12819243169) (lf 12819243169)) (node (lf 811043) (lf 6493974566855176880140) (lf 811043) (lf 811043)) (node (lf 3178789) (lf 108864268189756) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548875) (lf 3424565) (lf 127556637229126) (lf 548875)) (node (lf 1035923583082487942) (lf 1117005966212005966) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 11953832472922519257092) (lf 1116988373153382446) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 135805189808295) (lf 8117396131735627300876) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1812045835) (lf 3391851) (lf 1812045835) (lf 1812045835)) (node (lf 6936768500368374268044) (lf 1080959575597105180) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14832738501) (lf 1022398488668962828) (lf 14832738501) (lf 14832738501)) (node (lf 892973) (lf 84672327663636) (lf 892973) (lf 892973))) (node (node (lf 1543675923) (lf 126452897726492) (lf 1543675923) (lf 1543675923)) (node (lf 12550824083) (lf 117659421818926) (lf 12550824083) (lf 12550824083)) (node (lf 134155184144532) (lf 1022421579353014298) (lf 134155184144532) (lf 134155184144532)) (node (lf 2040053) (lf 8117414153830718210074) (lf 2040053) (lf 2040053))) (node (node (lf 15944730714125) (lf 1008901983103090734) (lf 15944730714125) (lf 15944730714125)) (node (lf 105016045559979) (lf 16107044964) (lf 105016045559979) (lf 105016045559979)) (node (lf 6241755165) (lf 15235317828) (lf 6241755165) (lf 6241755165)) (node (lf 3195139) (lf 8560118003799113007142) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597587) (lf 3522875) (lf 1597587) (lf 1597587)) (node (lf 15637749927) (lf 126452897726564) (lf 15637749927) (lf 15637749927)) (node (lf 127007486173379) (lf 1144013269855141940) (lf 127007486173379) (lf 127007486173379)) (node (lf 66527500738633) (lf 7305577264003856629774) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 42333143932939) (lf 3375481) (lf 42333143932939) (lf 42333143932939)) (node (lf 97318524510351) (lf 1008908577555300380) (lf 97318524510351) (lf 97318524510351)) (node (lf 14966972619) (lf 15234859020) (lf 14966972619) (lf 14966972619)) (node (lf 7449731119) (lf 8117414150532183326740) (lf 7449731119) (lf 7449731119))) (node (node (lf 10182728842672787832836) (lf 12483338298) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 103916265447573) (lf 136351522422836) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610110881943) (lf 1044959918857977888) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712130775) (lf 6936768493214165762080) (lf 16712130775) (lf 16712130775))) (node (node (lf 85837127663781805736280076) (lf 1080962875541815348) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 33539064438813) (lf 7600869300864496861228) (lf 33539064438813) (lf 33539064438813)) (node (lf 140202833862863) (lf 5534662810227242549260) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260685) (lf 8560118009296671146032) (lf 3260685) (lf 3260685)))) (node (node (node (lf 581639) (lf 3457357) (lf 581639) (lf 581639)) (node (lf 12550791339) (lf 442396) (lf 12550791339) (lf 12550791339)) (node (lf 1646791) (lf 1080990361923141686) (lf 1646791) (lf 1646791)) (node (lf 1117024664621220008) (lf 8117315068041846112270) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 1171471) (lf 3383707) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 1035951066443415580) (lf 1450033) (lf 1450033)) (node (lf 16174932169) (lf 1022401787740766228) (lf 16174932169) (lf 16174932169)) (node (lf 1657386792527921200) (lf 7969714098252183502870) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 117657878806662) (lf 15435874309) (lf 117657878806662) (lf 117657878806662)) (node (lf 65424633159703) (lf 12483067962) (lf 65424633159703) (lf 65424633159703)) (node (lf 12691792317210438467608) (lf 1022435873809694758) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 136905641238713) (lf 122056528871456) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 11208532131) (lf 136348368306230) (lf 11208532131) (lf 11208532131)) (node (lf 69823216672815) (lf 9372062976718496792620) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101321437) (lf 6936651388628737638412) (lf 15101321437) (lf 15101321437)) (node (lf 3227927) (lf 8117414170323392626744) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1253511) (lf 3408225) (lf 1253511) (lf 1253511)) (node (lf 97318390292645) (lf 927836086473162780) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198019) (lf 8855473095452583051340) (lf 13893198019) (lf 13893198019)) (node (lf 1958115) (lf 8560145012202737745934) (lf 1958115) (lf 1958115))) (node (node (lf 2214731791) (lf 98965106622492) (lf 2214731791) (lf 2214731791)) (node (lf 132503030833321) (lf 11543167020) (lf 132503030833321) (lf 132503030833321)) (node (lf 1080987069563076752) (lf 1022418280549646358) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 811059) (lf 104463671476246) (lf 811059) (lf 811059))) (node (node (lf 10805780629) (lf 918828890909671468) (lf 10805780629) (lf 10805780629)) (node (lf 12416622761) (lf 126457662455886) (lf 12416622761) (lf 12416622761)) (node (lf 16711884953) (lf 1022435875017654328) (lf 16711884953) (lf 16711884953)) (node (lf 2089087) (lf 7010609514903689986084) (lf 2089087) (lf 2089087))) (node (node (lf 6641602578041397330052) (lf 963882479369502796) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12416589985) (lf 7896044228741662457902) (lf 12416589985) (lf 12416589985)) (node (lf 57731139018789) (lf 87970325725196) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309861) (lf 120958896275516) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138821) (lf 3408183) (lf 122060555403356) (lf 1138821)) (node (lf 3288670247) (lf 117656804687958) (lf 3288670247) (lf 3288670247)) (node (lf 918844288368394372) (lf 9372062977818008420398) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076870067985174806694) (lf 8191201122429109239820) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9597722763) (lf 3285391) (lf 9597722763) (lf 9597722763)) (node (lf 8707709974640019669132) (lf 918833285130780700) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14832738445) (lf 1022407284762116108) (lf 14832738445) (lf 14832738445)) (node (lf 15906480301) (lf 87970862596116) (lf 15906480301) (lf 15906480301))) (node (node (lf 3422740499) (lf 136348502523932) (lf 3422740499) (lf 3422740499)) (node (lf 33538930286613) (lf 131953073193006) (lf 33538930286613) (lf 33538930286613)) (node (lf 48934106587159) (lf 1044959918455324698) (lf 48934106587159) (lf 48934106587159)) (node (lf 8523817079) (lf 120956614574106) (lf 8523817079) (lf 8523817079))) (node (node (lf 51129237069837) (lf 1080959577006932014) (lf 51129237069837) (lf 51129237069837)) (node (lf 103916399583387) (lf 136354877866086) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810637) (lf 1044959921408114758) (lf 1810637) (lf 1810637)) (node (lf 3547567) (lf 8117414160427787976742) (lf 3547567) (lf 3547567)))) (node (node (node (lf 106501) (lf 3547567) (lf 106501) (lf 106501)) (node (lf 12416589993) (lf 139646903238756) (lf 12416589993) (lf 12416589993)) (node (lf 8486430125394151096454) (lf 9150666023434607001652) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803303) (lf 7305586271203111387150) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 42334217805837) (lf 3473785) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015240155279) (lf 1144016568389681180) (lf 105015240155279) (lf 105015240155279)) (node (lf 13893165199) (lf 1022405085873045518) (lf 13893165199) (lf 13893165199)) (node (lf 16175194287) (lf 8560172037099036901396) (lf 16175194287) (lf 16175194287))) (node (node (lf 10268876947) (lf 13825515598) (lf 10268876947) (lf 10268876947)) (node (lf 6936804533563976614036) (lf 13825065014) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804653068487) (lf 1022418281489170468) (lf 135804653068487) (lf 135804653068487)) (node (lf 1144050661371723990) (lf 6936804522011184791584) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 53328528777233) (lf 1144013270325116980) (lf 53328528777233) (lf 53328528777233)) (node (lf 4094074925) (lf 837764092583657516) (lf 4094074925) (lf 4094074925)) (node (lf 140202699579599) (lf 5682263784414951669772) (lf 140202699579599) (lf 140202699579599)) (node (lf 3244303) (lf 103365904662576) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1630343) (lf 3490127) (lf 1630343) (lf 1630343)) (node (lf 6862972516324592599178) (lf 14362001436) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14564270277) (lf 8265060181606887161914) (lf 14564270277) (lf 14564270277)) (node (lf 892971) (lf 8117360104038119899150) (lf 892971) (lf 892971))) (node (node (lf 81605370723237347941498886) (lf 3506559) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11215841098488869093392) (lf 126450683117596) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 15101173961) (lf 1022413882368851988) (lf 15101173961) (lf 15101173961)) (node (lf 16175177961) (lf 6789140491931134230550) (lf 16175177961) (lf 16175177961))) (node (node (lf 3825410071) (lf 16107233392) (lf 3825410071) (lf 3825410071)) (node (lf 93696104730988573316399126) (lf 139650460008506) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101272279) (lf 15235072038) (lf 15101272279) (lf 15101272279)) (node (lf 1121531563521933496) (lf 7305658340891777351716) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12013854883) (lf 139647037456438) (lf 12013854883) (lf 12013854883)) (node (lf 17114325167) (lf 7600869301964008489006) (lf 17114325167) (lf 17114325167)) (node (lf 15101305049) (lf 82472767504396) (lf 15101305049) (lf 15101305049)) (node (lf 3162395) (lf 8560280143281303289912) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1253509) (lf 3375461) (lf 1253509) (lf 1253509)) (node (lf 95119232770189) (lf 1080958476085461020) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663115) (lf 9150621006130030886998) (lf 1663115) (lf 1663115)) (node (lf 1859755) (lf 118756785979406) (lf 1859755) (lf 1859755))) (node (node (lf 3288604689) (lf 102263641554972) (lf 3288604689) (lf 3288604689)) (node (lf 16174686377) (lf 117659287601196) (lf 16174686377) (lf 16174686377)) (node (lf 16443482329) (lf 1022435872735952918) (lf 16443482329) (lf 16443482329)) (node (lf 2007219) (lf 122055857782806) (lf 2007219) (lf 2007219))) (node (node (lf 14563942553) (lf 1035922481221517356) (lf 14563942553) (lf 14563942553)) (node (lf 136901614280857) (lf 123159664394326) (lf 136901614280857) (lf 136901614280857)) (node (lf 14967087259) (lf 1022421581634715708) (lf 14967087259) (lf 14967087259)) (node (lf 1720444884563509310) (lf 8560280132286187012132) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 810742502202318980) (lf 112159246549068) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 104466222547104) (lf 9371783754641110941742) (lf 104466222547104) (lf 104466222547104)) (node (lf 1892455) (lf 7231862344203410636812) (lf 1892455) (lf 1892455)) (node (lf 3375405) (lf 108864402407486) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1138823) (lf 3211577) (lf 1138823) (lf 1138823)) (node (lf 3825541157) (lf 1117010364392734806) (lf 3825541157) (lf 3825541157)) (node (lf 56630687899719) (lf 8264979113515059462196) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273498697) (lf 7969876222341210996748) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10403045515) (lf 3457393) (lf 10403045515) (lf 10403045515)) (node (lf 26941189316623) (lf 1080962874132037660) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854107422429315212) (lf 1022420478901846028) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523751535) (lf 7010510426915794632724) (lf 8523751535) (lf 8523751535))) (node (node (lf 12013707411) (lf 11678031918) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337364) (lf 102266661453876) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106488855) (lf 1022413883174158368) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800679) (lf 6493992592248802672672) (lf 8523800679) (lf 8523800679))) (node (node (lf 51129505521685) (lf 98964972421172) (lf 51129505521685) (lf 51129505521685)) (node (lf 855787295844221082) (lf 139654620758136) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825498701911) (lf 1044959922616074328) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227913) (lf 8117423167627042734118) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1155205) (lf 3293509) (lf 1155205) (lf 1155205)) (node (lf 3154485291) (lf 1144040758115811430) (lf 3154485291) (lf 3154485291)) (node (lf 1646665) (lf 1116994970222805046) (lf 1646665) (lf 1646665)) (node (lf 136904835915945) (lf 7969714093854136991758) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 81000834017453136398098436) (lf 3375485) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 105015105904783) (lf 1080976068271767580) (lf 105015105904783) (lf 105015105904783)) (node (lf 122609439695047) (lf 1022420479036063758) (lf 122609439695047) (lf 122609439695047)) (node (lf 17114718415) (lf 122055723565076) (lf 17114718415) (lf 17114718415))) (node (node (lf 1237015) (lf 14362001415) (lf 1237015) (lf 1237015)) (node (lf 9002857884217955877012) (lf 15435874358) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568621101254) (lf 1022438072698765348) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 13872496543863466164312) (lf 8117414157129253093408) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1297089471455658000) (lf 112159246352438) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 12685107373) (lf 8855274919476792344620) (lf 12685107373) (lf 12685107373)) (node (lf 53332690051105) (lf 6936642381429482881036) (lf 53332690051105) (lf 53332690051105)) (node (lf 3178773) (lf 108863462883376) (lf 3178773) (lf 3178773)))) (node (node (node (lf 204817) (lf 3211609) (lf 204817) (lf 204817)) (node (lf 26941055082509) (lf 16107044892) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638143177) (lf 9371954898024021098554) (lf 15638143177) (lf 15638143177)) (node (lf 811083) (lf 7305739393590442262542) (lf 811083) (lf 811083))) (node (node (lf 113811198697611) (lf 229383) (lf 113811198697611) (lf 113811198697611)) (node (lf 97318524526761) (lf 1080990361923141660) (lf 97318524526761) (lf 97318524526761)) (node (lf 16174915729) (lf 1022435872601735188) (lf 16174915729) (lf 16174915729)) (node (lf 1085498367919587504) (lf 7305658333195195957270) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5972893717) (lf 17046741118) (lf 5972893717) (lf 5972893717)) (node (lf 66524279136309) (lf 13691027532) (lf 66524279136309) (lf 66524279136309)) (node (lf 123709622509769) (lf 1022438073504071728) (lf 123709622509769) (lf 123709622509769)) (node (lf 1121530463204868280) (lf 8117360116132747804708) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 55528894341157) (lf 1008908580038639674) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819341489) (lf 8486313017503677579310) (lf 12819341489) (lf 12819341489)) (node (lf 1013431976714764448) (lf 6936669403027247153164) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3178785) (lf 104466221613116) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1384593) (lf 3539301) (lf 1384593) (lf 1384593)) (node (lf 130304007577765) (lf 95661135872028) (lf 130304007577765) (lf 130304007577765)) (node (lf 51132458688525) (lf 8855473106447699329120) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584194661) (lf 5903633724897170210836) (lf 7584194661) (lf 7584194661))) (node (node (lf 1187983) (lf 117656670355484) (lf 1187983) (lf 1187983)) (node (lf 3691421747) (lf 131952938975276) (lf 3691421747) (lf 3691421747)) (node (lf 16443449493) (lf 1044959918186889238) (lf 16443449493) (lf 16443449493)) (node (lf 135256306630834) (lf 87971265249306) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 1270030489893355530) (lf 1144008872412823596) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 1531963) (lf 136353804124246) (lf 1531963) (lf 1531963)) (node (lf 14899970202) (lf 1022438074309378108) (lf 14899970202) (lf 14899970202)) (node (lf 140204310257855) (lf 6789194543922755797030) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 88858040197222780681601030) (lf 1117004866700378188) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4765294659) (lf 8265069182209072152622) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563297027211302) (lf 7010510422517748121612) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440943) (lf 127556100358206) (lf 3440943) (lf 3440943)))))))
set_option maxRecDepth 524288 in
private def p39325 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17bc6e044a3847e1a2c0ef84a2a3931ac43094e4580820114286850f0a92161c2e248858d6e0bac36f44a38e3e1aac1e781fd1c8a3d5c25187fc90a7221445a8852a38f0dcc19e51c58ab614fa43ec8a110f9470e2b4850c81ab012406a51c18d4a17ea3cfc8ad0f3e01a23f4c0690fd207828dfc87b116a23128cdc16b0111154e0e0919b0aa546f642e87cb91761f2a452c8c3114a1bc28ddc1bb233346643e751b990be1f0645e87c0a36f201c16e4bbd875a2ef28dacbb5075a2f0a8d9c4470aa946c68ca879c90c3218445691af8fc6070a8d6c2db01a646ae405886b0f7546a60878142a16f06e43d5d0b70f55469e21c84c28ae315c48d2c4e30111468e45a8818a3431c34453c8b5114e1bc28cfc8ad10c146763ef87b391761eca8cdc861233322b43f15197a2ce20b28cac8bd0f55464e1a590baa32305dc0838088a31f0ec41d68968a31b116c3aa518b821202228c4c1b307f5282e2118a0a944b289451380888fd31fa43ce4817a062205a8c3c5550f4301a43d08862a30b0fa436f47eb915a1faa51cca37147202228c1c0ff011146060bc8088a2ff0be417b8088a2fb0b948bdc6b7059145e62038506a2ef0c3c18690f0a2031b0488051758e621ae43c25173879621ca89ed13d0f09216e45a885a90af21d442b5171821602228b7c837105d45b617082c4a2d70b8416451699036459e4508886a2cb161c2be51638b5615f2865c665219620b28b0c3cb2191233646688270eea457e3758382a2bb415c45f515ba1d219ea866c5e32199456638f86a50ee5455e07e80e2a2ab19d42c15153884617ea8a8c6f7061a141c2098032a29f162c870c69121c1453622c8088a29711ac2cb8582a1f345141d18583061a43e23ebc8bb0fad45263f291478f4201a28a2c6790b05450e3f18821915a2082412c86b104945062ab8542a27f0f643c4513d8df60e7289dc69f0ee544e60ba837c9123224433251378d661e0a89ac69508e2443a899c6b7058944c63998782a25f108c80650f3861a0c3c8798584918311ac2be47918f2223023ccc799117e1d9a896c24f07a60e82895c24f0cf544a637b850aa24f093c1ec86c1073a449637d878aa247060c23b8584a24309540c183a2a23f020404281c8a23b1aac3bc511b8d661e2288cc6b5213d21ce39187768f2b1e5443951178242053a88ac69f0e461dca889c68f22061dca888c6ad0e460f3c3ba510f8d6a19ea237c47308de00ca886c7652217200c884c71f0d4a1dd2883c5e30bfd44162f486bb08661cd430b510390061daa880c3d90f0943fe2f485ed041522363cc888d0cc943f63b690fb8cca22fc467888ca1f30c3c87bc47721e543d6053818121e711d401950f188da11a401950ef8b2615fa876c61b0bf943ae86888d2a1d317ac2f68032a1cf1c842d18772a1cb438c463884f9142213a871c68521c3118c05b8486a1bf1b2c86ec8c11186226a86dd01d1131436634b909ea1af1a7c3ba50d583ae0842414c2d10d99200e86188cc8ffb178c332888f0f221ff444188d1055217fc252877a8f27178c414882d0f221e4c3fe888311220aa42ff84a30cc91e5e3cb8802a1a71ffc868c8b51109433e12182a6a043408433250cd884617fa865c8a1112143261828382a18f090c182838aa18b05b40a450c3919e22fa860c8a1100142fe10486bd041942f602a82090d7a41d285dc36b00d2208c3d0c8970f41180e2038436856b015430182b504150d060218229039e07ca19bc3370dee0d02062c03f0502031285cc7c1216f22f43f050b581e606e2859c11f0dfd42c6183839ca15f1adc06680c50d260274128867aa15b113c25a84e8a1571bec29f50a98a5a1bfa853c04102e20222852c1cf03e1428e02b840908ce10d225fc4bf081210d2850c44f096610ea84fc2490cf5422e02a908aa13b01541168088a137047409e509984460d9a84bc185073642562bd867aa12704740b8813ca12341e4063908f848a1a5c846c46b0cf5422e10680310871422622784b309d9421e02b84530111421601f9080a1070a1c83c5081823a0cc409e507fa0f2031c83ec697052141ee1c88184a0f300fc062507787ca0fbc7dd47e9917a1fa2838c05520e141d61148055039e0832839c2b120dd41c6106801b011141be02a822b041d210e45d8842a0db1cac834506b89ae0222834c6c107ae1e12833c37906f60222832c45d0111418e831876d117e1e6441388a30706198437850638ca6195c3788383114e22d441550618b2615a42ef505f8b2641762d4903ca0b71b0c2615059a04a161423a8436a0af233c4135055860a1c8c1c59053a0661dd2275d0430b891396272808109d541462318486a09f19e42c2504d885a00ca825c249077e0e82816c691205940a62f0870d0d1640a2824c307067d411e3e788ad0f6d41161b9833aa0874074436504183da022281fc5b1207b11c42be503b8b62409281cc5870b0540de2358582a05f1c2c34783b70ecd0e1e8178799117e0e1c414879111a21ddc3bc86e1206b19443b34387870a1b9c1c3503391a240c64618828a05f209c46683850dd61dda816c0b704d540ae1808382a053077c2fa4387870e195c3b3502786be1d0a812c4710b09408e356823f0eea199446890219186223a80fc3050711407646788cc8c8f16742318423094d191632280870c8d) (ReplayFast.packedGroup 6 0xb12035c04100d6006c02180790bfe128c3888373238e0cdc17e86fb04120e9c1e1875723e2186444383c724023e0444790bb130a0f2c4cd50bb879a0f244e94f8192d625941e4896c910f010402287fd0d1e223c1208383104e20b446788a1117e221c85d8f81132142ee85d89c9145a278e2f189e2a17701040228f818e121db4750c5870a1d278e35487272411223e347803f008a27844c489bb13c61784384823f03fa1aa439385fd1102220c46788c310ee22fc44791d70be11ff64bb896b12ca25b42f186a90e4e07f412191d4894717fc86984a324021ff44c089a9134226dc34388198e12090c74f47fd894648042ff90d30e161ff434788191322278451b823f1d3f0f3485d48198bfe434c25187fd2402077c40c8e9f1312266c1e58ea09d3f3a7c7c048198bfe434c25187fd130a480440c8f80a3af1db4332858708c211ec24f89d89f03010c400c1df1ee91ff690085ff0ffa26444f08975146e0bcc8e583cd0d5a479430c902b145a20b42f1871f1142221c2fe81fd13911ff638592010bfe00fc035801b008601e43438801041247c43fe89651312266c4ca82f305260f2c352823d11991ff62ff87fd1d3f0f241e789e88ffb01ac03c801b041247c4343870b0bfe00fc02187fc9003261490085ff100220664dd83cd13a52006343870b240217fc01f804310323e0435682f3052608f446685ff1375128e2ff90d300d6006c03c83c71d3e08248f884a3130226a44d089ad0bc21a1c1218305070607f439386a9105a1e4c45088011349128e0358079003617fc8698e9f041247c41e391ef0d1e128c4c889e1145a08fc81585e303fa1c9c354882d0f26228450488019002221c35a82a723fa17f2251c5ff21a63a7c8f7868f05fe1c2c1e38041008a128c4c482410706209c46788bf241d128e2ff90d31d3e47bc0ef85e10036005c347870b00d601e410491f1078e01d401f801d0086011403d823f23ae40ac41388cf10ee1fdc45f91ff0bea09ac3b686710d661ad42c3848101ca10dc24f89f913da128c50151d783be47c402191d713c547be0358079003608248f883c70bfe47bc4c889e112ea28b481582f30bc607f439386a9105a472c4508619110e17f28f7c2ff0e160f1c2ff803f0086011434391f912ca26241798293047a19e44748383104e233c45f876d0b0e163c8f751f98d0e1c2c0358079003608248f883c70bfe00fc02191f90ffb20647c082f3052608f490584db09a21ff48158827119e22fc3b685871f151ff6356872313c627644ed81fd08c61ff2905c6ad0d0e1c2c46689dea41307f42fe49df93c6277c47a858d221947e62ff872b226e16ac343870b078e24bc8158827119e22fc3b6891b0b0e01d401f8043008a01ec17982930cf2127c2da84e6a1a700fc02183a72196463c4d083b712d9432e1798298a1771ab44664f9d82ba42ea7c5c041008a47e274fc5ff1d3d3e06385896512da25d481586870f313a7e4cf83c70e1626ec4e4898520561a1c41388cf117e23c43b6858f241247ca40cca3712fa0bcc8e591e50c32432c51f45ff8bfe1c4418391c68bff01ac03c801b041247c4021803f24062064900920b0bfe3a7c1db8981136e26b41e781fd1eaa098c6ff4e9f8082010c4b2897d12d225dc1e781fd1eaa0c6c74f45ff80d601e400d8209007e010c02285ff12be1c8c7c08981135226b4356823f079e17840fe8f9d1eaa37fc2f7825f0bfa434c1534f8180d601e400d8209008200fc0219211132228b41e781fd1eaa3e4c6ff8e9f04be0c647c083e91f15484634781df05fe1c2c0358079003608240218ea124220c741a28f5aa42301040228813106e232c907c76d0b0e4836387850e8bff010401f804312ca25f44b4897512ee1ab41e787230e161a1c0fe8f551bfe3a7c2ff876d0352238a905c043007e480c4e4899f130a25ac34381df047e0edc9058267130a01ac03c801b0412010c750829d1eb5482e3fd8837119640ba904c4db13793a860218f749033010c01f92031252206448d83b7124920664a58079003601ac021803f240608248f8891b124a077c020803f0086247c4a881fd1ea63a646f883e11e3a066c46e45ff85fe178446388c5114222d444388190bfe17f41a884190c3217bc18c8ea0a40f1c24902c6870ecd47c62f491f0a4070bcc1248292a4031cac75a51ff8bc221dc3fb85f304ce47f630c82cf0dbd3b667b28ed906963d4a408c8110ff322843fc51fb9ee63ac418c8fd0a3f315a428451f7831e340a8fac04100861c4482451f391e216344e2502b848640aa8f8c6370e5a47228f7c49f131547b6138867aa3d70b3c15351e99d2e37bc0c78efea3cf077c7b951e58c6e430e35886de919b1d9c86188cc90ab228442a4efda3c637a40c78efca3c7061c0cd8ddea1971a1c2f0870b007e01144f490cb1336090c180838308c2209c4678877117e17c43b6858708f6127c50147998f32209a865c9e91336090c18083830d52432a8e3c0410086471a8f0c5dd0391477e18886fea3bb090c1e48382a3b7236488451d9807e010c17282450525475e0fe8f5aa3ab17f48cb8382a3a7430441651d183be34e28e7c2151aa946c68d880689d6f01a48d880be9d6b1acc3c24ea1808201147508eb50bf23ada8e6c8cf104e0e0a8e5c03f00861b7c33982929b83010401f80451b8a)) (q (ReplayFast.packedGroup 6 0x3cf2922c79d10160b6a840d0812035490e777851f1ff149060a287cb0f1d159604185650c921d7291fc09f01c548f63958782a47715a43ae523985d20b9c044523788d6165c2be52358d8244c2919c3d70d821e22918c6870be148be2c4922d8d1a1d92915c73320d148a607f80e6a44f1afc898522582120722911c7950b8948862ca857ca43f164c2be50fd84860ecc87e521d83660fe290dc23103ed486611c8648a4170bc41768088a40700bc0a451f98a86478e0908148a3b71e7440582dca383169c2be51ad8d0e44328d4c6870ed9454e2a6873ea2a308e432650cb8e56431e35f8782a15f03f407350a1847e21a2848cfa50bf24022840cfdb0e7a404a83fc407087140868108882a0f71afc2da8782a0b3187439f480d8e4220323fecf810ff9415618791508f271abc3c94eb781e246b24dbc0371d6d233e028920a91870b8c8ed48bd803e26da2b8c4e10ae122ee01f90ae916b00fc84848b3807e41fa456c72522a522a602b90a09147015c82c48a187964152323c6a70c8d227e2f191f8911f067c4474897833a478a44ac04b2351224e2f191c091231a5486548818d2a480a43dc3c9218d21e60b8908090eb026483d45f18bc217c2096c039025917ee2f185fa83c700ec0f141e5807607920f0c03b03c1103e01e840e882300f420840bd806e02f205cc037017102ee01b80ba817f00dc05f4145809605120a1c04b0285051e02581468283012c0a04131807204c2069c04901a5035e02480d681b3012406c4201809a08020ffc04d03fd04ce01c8132825f00e40974427809e109a212c04f084917f62f185fc90d7230c43c47a5919e1e92423c8cf110120f644b883c8feb225c3fa47ed912e1fb23d7c8970f5d1ee644b87b8906f225c42347f3915a1fca3e7c8ad0f9d1f0e45687c2903b20dc40e4813906e204a3fdc8370ff5025643a80948fbb21d43ee486991422242433c8a1113d219645a88b2901f22d44074835916a21ea232c83508c9216641a8866908320d4420484d906a2192425c8351095202e435880a8fdf21ac3f744f3917a13ca00ac8bd002920ee45e883a8f1b22ec3c64831917621a23f8c8bb10611e9e45d87f08de322a437847a591461bc2332c8950cc91e8e449866489e721642794465909a119204ac7a7012901a63d280688f3b1e8c034479b8f3a01a23c7c79b00d100563c78014a42f076c2fa50ed8d3a178c87645f38bc217ca2fac5e10be922ae02888aaa18b014c86251c78e22471a8abc05122ad47262f491c8a2fb09148be52158b6a40f289fc6c1227d435602a90d4856b08ac15a50bd845242f285fc055217d031608180c48c07015c301511780a6445a873c6ab21cd12fe02b84bea14b08a485250938082424a84dc041213542160b8908484130154104420b80aa082a106c0550419084602a82108873015c21c443d80ae10f221bc057086d10d602b84348877015c21d420f80aa083a0f8c04303e1032e01f80ca818f00fc06341d98bda0762205c5eb081504f6020813c81cb014407240e980a203a230bc5e90c2d052e029814a829f014c0a7414d80a60532073c05101cd038602880e081c7014407140c9807e0322066c03f0199052602981488c2b17a430a46138bd2184a308c5e90c2107be02181ee83ef010c0fb41f3808607ca0fac04303e9105e0228416a3df01448f745ff808617fa8ecc69523b143fe02a90fea427098412e8dfaa42311c433d478d8f1a0052907c70f0ead3f767ee834b1df1482e07080a1014619ea904c4390bd61bfa902c6ff024e47f28ffc6770dfd47f633b8675015243a28fcc6a50bf947be07f84b11155476e12280ff020a0b1c83a8292a3af1bd437c87549157028c071481580a20154163480d85fe1c340ef831d1026203441b88cf11b222ac40a877b0de2148c1a951d58d16077c13351c380ae15028d3c5ed0cee07cc14944ab88c612aa885c70f0ade1d62838ce71053e3e8251bcf090312382a4efc72f0e1e156c3ac49b7805611cc8d3475f8e5e150a3aec75d0de61d7a447c18703363782417c16d02d61d62413c70f0dfd17fe038802303e5128e387918c80d701ec03c8043008201d403b806b110a18dc25185ff074e434c400c373066d17fe03d807900ea01dc03588850c6e128c83691d910021c441b991c70df61d642ff882713c227245168a3704820f2c8b0882f106e476a413c68f20da1c24413824112be223c8b08928911f1c243cc48878082011475048278d1e01ec03c807500ee128c83682eb13d2209c8f083f8904f010402283c72386277a2ffc97712da25d44be896b0e1217fa400c07b00f201d403b806b110a18dc251906d110e1a3c40089e1135227245168a3704821c2c1e5910a900301d403c8077110a18dc03d907105d61adc251861920da223c162823d0cf224bc4db8827133e0f2c40048278e12178434781df060217cc8ff887b119e22d441388c523aa0e224dbc7090bc21a3c4e989b703be17cc8ff887b119e22d441388c5203e47563b6817d2071223e384868f110a18dc35b906d078e223c49748018d1e1c24400888f8482223c4db89ad22171a94466488f8482077c18091cd23fd200602188011341221e03d807900ea01dc03588850c6e128c83691d912d225dc4b6897d0e1625ac2ffc3cb221648144ba44a385d61adc12783d320e2) (q (ReplayFast.packedGroup 6 0x3f7453f52178a1e41242069216a7b715242ad8c0517fa4f6634f84eb0ef14f4e2fc9018a08316242e24c058ab61524340869f0b0e1d9437087090eea235c3ca85c50b3e30125f7c55b0a921a0434f90410ed61d94370877511ae1e542e2859f17de0ecc5434bfd8b36167c2d0903d17f94106340869f0b1a16249e9904127af2a041d88a64a0832a0c82083ad15014106540869f229605f41d3856d0ade410411e88a114fd410634b88eb11d229f490582950522030c82053d38ece1b84373877511a240c49e98a80a7ab452c5d153d3870a05f48a58a82a7a3436c36453cf8c8601ac04451e189da18dc21d474d821247823a3c74d0e8e1bfa0f0c31903c14f360b587510e964f2e0a593c982461bfa9e3c09701f241e4063936f01c24f1623386c326191ef642587bca78712dc071537f82da4dfa97bc10f0261127632492f70c9d123624e848d0cf54f06186825307454efe41287c6a77b11041ff812f273a103a100c5f904014eee0b5822d06f94ee62488416a76f03cc01b804b021e1e6c3e093b4817f066c05f46d18dae1b4433d53b5833604ba9d9c111030e04ba430c8610a9d4ec642587d4a75f0ffc20753ad8d721e2a9d5c0830ae54ea608584eea74f01f42b95091a12240529d2c49709dd4e8e08284ec8023050400881fea743114c21d539f8de6142a986c69726194e7642087c8a73705dc2b94c778c3631da9ccc08700fe13b29cbc12121894d963409364a72b11143cf53938cd619e4148539186de0fc29c7c48b093219ea9c6c21f0076012c0ab9146a71715cc387872d0dfd13ee27d86fea7130b3417d46f1a2ce1bc29c3c1250dfd4e16087812ea70704bc9a088948fdf074c0f947b184520822032c06500c6019c0f087ef0f8e1ec49c0c12d001602e29bfc53302954df63a9837ca6f712cc29c84348fcf026406347a78f4e1f9a9bcc08d01aa02ec3dad1950f694dde096934102854dd63998784a6e7023406b47d9822a05fc0a187cf0fb14dc60bf87d70f514dbe04b80f901c54db63ba936ba0660e0a9b4c09b020a031a9b3c23103e54d9686f8764a6c711bc99f536182aa4d5408a87b70f9e050a8a6c04522994d7e8a380690fa2212c0a2801308494d764328740a6b71c4c28653598ca21dd29abd1bf0be14d5604880d4a6a736446a785f91b3d40d638c87030e8222dc45891670f2240d42fd507f889a41fa9a8c1cd03c14d3e13e81f0a69b1c24886534b8ef2410c2e3534987761a3c3b55347820203329a2c16902994d0e09693418f821f3299fc6bb0cf54cf607c80cca6771ab43bd5339901e0c7a99bc221228d0f661ec824f22021bec1d253358e061da2999c39f07421bec3398784a6631ebc3e2532fa28e4cba95fc3d9257d4cbe4318550a65b04840a5532b8ce60e92994c71725fd4c9e38986fea64b1aec39a84330c214c8e22f864ea643077c38685f2a63f0eb4815531d8d5a1de298dc3bf254d4c6638c88a6a62f041c0e4531587660eb454f53138cae1db2988c24505294c3e12282c8a61b091433d530b83be0c72984c72b25114c1e18391ff21614c161ca86fea60711bc33d5301901220841b652ff8eca200c3bb52c18f0e1e2437d92c0a5c71cd437f525b8e161a3c971456393be156c2b1925aa5fb1cac3c352af8d824aba97dc54d0e854be61ea83bd0f1219cc85852f78e5a185a97ac72d0e214b6e1e992daa5e70f4c17083f6a5e31cbc38852758e1649d2977c2ff0e164b82976c72b0e214bae34783bb04cd1c4638883730eb14ba63399296a5cf059c0a452e5a1d6278a8b4c72703fa278c8b48350a5c70edc3b652e18bc61c9c45352df860e0e7a2b1c07b0ac5428635790a0a5bb09541d052db849e4a5a96cc3b90e161da296bc6530ec94b560a7911702460e7a969c7a5117d45268a481b8a5a3101c28652cf8e0648ba822c71120894b3633c8294a5970c141c252c982da0532610c3b907663082963c22d041d4b1603f808303914b0e37986f70f0a4b06339839ca57f1b04127913ca57b05d40e4807f06f9456e0c181810736456a95dc6590ee54ae620b8508a56f104c28352b580fa13ba959c30706754ac60b48148a55f0f5c3c552ad87aa4a72955c6c30cf54aa61dd9112a0ab452c2cb818320a94a9e124839ca54b0c1c37f52a391a21e443b252a18d0e1c243b2529f814203a294ec249252d4a6e04d9078a44311ac910529991921f740d75297877a42c294ac7310d721e0a949c6190c2149361e9924ca5230dcc3ab486d90de21b43c8901d251f1d943288772a51b18643aa52778e5a17a421989df0ab649da945c61908321842944c5690ea94a1e4018766a50b1af43085283880e10d2940c589245e488e91188c8a4ff1d9c8ae838481b7094406d82c8a4fb05242a2527b845e082293cd0b3064a04f293bc6ff0a8a048c92e527587721db2939c40f108201a2938c8ad24df1cfc936c847115d499620a85970a0d158e3978563010e0214040870f0946421c22c9264a4d70d6419c5269813e0382933c70f0ada1d62932c50d0a8a498e08d8148a4c31e4445850fd88c643f292fc12124bb05ac0a4525b8e5e1d7c0b581490a7e00bc21b52598292150a92bc23b0c914956382861d0e81494e16482cb049a0832928c80b0f39493e0b8813ca49b093c1ce524b813e03a2924d0b30279491e7a88f490e7a) (ReplayFast.packedGroup 6 0x1760268e53045a39941178e7d010601642a4873d0eba26cc18c8e3300b7046c09e4059809e39d4665805b0e2614f49e48149009a394c665804f1cea1c4c02d855303ae14cc0418169041a0164721405b809a394c0278e7500b610ac0b5816d2862399473b86090e7a39f202dc313000e016c215813b00ba38cc42f87c1026110ae2158713009a394c0278e751996236a02ec05b00ba05a40b68e431cee14e42aa442b8856013c73a8451089a4d6a215c0850e26013c73a8ccb023610ac73283250c1910ae0278e7508a2021c04280810e2610aa51ac73d0bde28d2a19c83d10c526ae18c85ef1355236e0a5802f2792183c21c442b809a394c0278e75199610ac106802d03ae18362a9814a885739dc0268e53009e39d40298ccb0c12183c3068e7d27921cf40a588db085602222a9c53d0dfd01660278e75199614f49e485111cee14e40268e530c1239f402c873d24ba399202cc05900b601742a95431810a020c845542f845a0832a16c11b02ce052a306c6090c1e1d5229cc04d1ca6013c73a8ccb0b76170473d844f09664dec29c84bf087600bc01886090c1a052c041807d0412422427386930dbe0aaca0c542b82ce05ac71983191cc950a60e781ee9b9f37f41a68dcea84f0c34129839ca84b185c93d8610a83f452c2cb941ea8471a5c14b542183064b72a0fc01d060e1bdc82a84130a1e50760b9909a950f1c1454353e38e564f8a7dac10902160fda70bce171ee2097c7da541b81f649a2a0cc6db0daa19eaa0bc3d52235505683380890c861d72a09c7230ee92ff65fe88aea82308cc0fb540f8e264a92978c55b25e1485e343861d242d50362f48735264d502e3dc87daa8131acc9f15407a50e1dca542c6ab150922b62f188aca80b05a40a554038eca5006930873ea7ff0bfc39487a4a7fb1ccc3c353fb8e620f549d652718d42178c3119270a7f305ac0a653f7908e22fa9fac8c727e7219c36453f1a46e1392879c58508ee43ca9f7c4330e6a14fa8d7c79f235d4fb6335857ca7d718a439f53e9862a17ca9f3c09907414f9635f93e387aa1e129f0c5a70afd4f7e2d39220a7bb03d416b80b9100f465440353db8e7e49b42fd53d78eea19741c153d58e824e2e432889ca6bb1cd43084c0b8d6644c2602c5af25292fe62d5878297db08d40fb4be188b2105a5edc42321ce168c46a8855094d2f56395907a97531a7c34186c8974b09041c14ba18c320b3c365498f8d3e1c5c31493d10ee92636148829705e2031a4c1c475082d079e0f386811626481c38483a707760ee41d987650b0e163c58486c70ede4d744c18307180a1c4c183912103022e844c6898f174a302c5fc837321d211ac19c88270afa07ac396872f006622a45d1c41308152e8638983070d8e2e845d18ba906e615a497a83390eba499411a864897432c2c12490b1078e0c1c38486810d3e48842cd877911aa21f458c87130ad2141c20685f503b62fb24c1cbdb130626045d08bd517c2417c87c824908d61a5c2b4818103064154874867b104e1cb4362535d8e121a0434f8629160a1c5c1838713242e1dd43b983c70b3642c4935c6790af9485e46a88d310fa21942f9874103b649aa821c6fb06712fee5fd88d4a083169c29f4bed86e60ce20f3c68103ce292c2c687650e061c246074bdd90d6226a5d3d35d11a52a0631485f315021d02543c6290be12a0643588b0932740743ba41e783ce48bc3848b128e8f1f8c0dc41e78d02079c1d38a8683cf264c3a38681174e079c2c68a7f0eca1c245f941e78e1e23ac4748a81151649942cb914b240e141c28593d7075a104c08e869714fa0dcc09d920b17ba030c06080890066079c184833897bb0a6414a81eb049600ca5d3cbed150629fe2c683b30ed5264e340899314fe1d94384870b17b929fe3408993174e1c3c3a385870b1a1d845418a7d205e23ac4748a651516452c23590550302060c283857d263643a4206859b078e209c53f88730e5a2354546887d1fbb186c2f84bfb90ce1b2a5d3c76b0ece16343858a7c93271a044c98a878ed6481c2c68a8a93271d1c34083a7149616341dd87650e1247d4183870f06e60cec19c813b150e2fec1838c0507362e9c34b81ed13264994044920b01860a52602c3a304924f52543d31b174d1d1e3a38681150e30143848bf307963f743b5858d14fd3f763848bf30766292a602c6810eca16345254bfda03a1dca5ecc70b075a1d9a543c56f0e1e1d1c1e3855b0a921a045438bfd17b230142c4922f0ed61c241d38a4b21620eec1248ba6980b30143b5858d150530161e383a7149642c41dd824917452f6634f8bd917aa1c842cf904120861dca5fec55b0a921a0434f8a4b0b1a1d94370859717fa13ae275877297df436c3b94a878d020c4c385902f0eca48bc2c3858d15062a1c8a5850f03060604022841311d62994019830d26351d1e2ad85490d3e30145fe877911ae1e5482093db0b1a2a0c9ed858d0e8e481c5454747a7b6163434f855b180a2ff43bc88d510fa2fbc2b6856f0e1e1a041d387610e8e0c4c8178a870a1e011420688eb14ca2a2c90582490d2e17d40ed8290950f426c8a54747a7b61d841d3858d0d3e156c6028bfd0ef223548b3887d17de15b42b7870f0b761a045458a7d23ea0c1c90b813911d62a1c390912121d2052c9c586ff0e8e2a343a590ed0c36)))) (q (q (ReplayFast.packedGroup 6 0x548e3408bd8aa431c0ca0348a184862282a8fc17f0fae1efa616c10f18594e160a99384aa370234a8d551d8e7a1542a8dc0ed0175546613b867aaa2f4e3c06355158f5602eaa89c4510111544635e867a98fb31f45ca550f889e12dc21a51b9825e46e42a8550d8926031aa3dc10528f5542e25d80ff01c50a6622e86d70c9d0a3e147866d053154269d88426aa0f0c4c0985505a866153a9bec17926f91826304820caa07113c25984348937126c0635461a8c206e2a80c101018d53fe09694fda17206e2a7dc10120f153e624984e6a9ef023c05d54e382b6538aa7ac7330b6e1e2a8ddc1552376050aa79c23b011153c607383d70b7153be0ab822702820daca4dc8250fa530b60a9949b185953b604694eb81da0352a74c1792139539e2288434a9cb1f840e154e3821e5252a70c09701f2031aa6fc235210d53668ca883b29b1258e4b1895f0111537635f8788a9b7116c2ee8572a9b312040d1840f001e02eaa6bc099116553560279394a9a7006401080888623074c1884333802e007c044432386660c8c37f5381a32a4e029dfd3bf0265534624080ba895f175425793baa99f22944419106a99b116c259852b0869532e00580baa16704f438790b2a9931cbc3968438a98f013c1ff9272a98b0c8c0f954c38476192aa60c6bb0c2552fe197924ea767056c9d954bd865e424aa5dc09b013a19eaa5ac52f296952e615280d2a85308a4a1454b781060532a43c039290d2ac655883ad153552d60b6932ca96703e483c44bd896212f433d478b8d7e1e2a913c7030ecd0aee2db9226855f0abc15d867aa963147c0a140bd84be02f2136c07d010a13b434984e684cb099432b826ca95f170c0cf8860a95b0134a55c79d295320941b3533780760564025844b266d529e0aa811523760502a52c1110326528e0af812f2372153aa50c21f068e0d9a0f2c215039a0792a4fc55b0e1e1432a4ec153021e064c9c1549ba68204ba001c837228e000c212549989da139ca4bc693093d52560cf9493837642e40975491889a1304941506582164192a47c2b3041600a40724db7807a111c8a34897912e36dc0c58dbea91b298c52883cd1495520ea4181a10316324aa44c51f19fd02fe07980bea6c3367c2e08da8a327027c8744ad195a22b326b6c0ef26c1352e33b948899e736246508d6d1a9633cc113803701e605848c9548b99a634dc6b5831b19b1522614b8c77052951e618b815d0259473e0a98c2d821e0502615c5e9185330a461686231855350ea3c91cf1a85521e8a387c5025d521607c809701c1520e6868189193d52066b581a1193951fe021803f052d31d633b86fd0bda1bd414a829111b631d2a3ed1470e7a208c1b6536781e631e604780b898ef17b49b34c75867607ca61bc5e918f231dc63a4c33986e30ca669d47d19b60c54669547d862e0c6469c547b892e031aa3cc221043634ca3f4c1cd0fd1517ea2f819d0316333aa2fccdb030e3432569d45f15a551de3cf879b0f5a4e063e09380957b2af430e8aba9aab355464f819b19b535560ce8d54a8eb007c03680c6a8e70cc451a5471812e03926aac1a1191d351e6a38d63042e35526a3c2250436351aa22c451288951be3e88142a8db21a44168388a8d750ec6d6498f8cfe263aa1dc5e92875337e0aa815b19ee016c66f51bd828646f42a7543ba8762b7ca34c6230c522b5a61bc61b186d519e0769146a8cb426c03788da80b7059c02d54638f66034a3d5c7ab037551863ef87cb028128d62f68a34a8bf17a4567861d159931fe63e8c7b0c5231fa63ec61d0c4631f275bc04d053e3adaa2ec1550285516e027804b19e951660639457804e04f2a2ac6f90bd217ac2a28543096610daa29cdad1b421cf46ba545188be192a56fc5e915be187456c544f8bd217b4106544d8bda512e11a81f2a89312ec9b7544780ea01fc082810b234d51162f485eb0a5610e2476c8ed11de0222a21c8e911d60222a20c48f287f115420b543d85de08ec36f48db8082236aa1dc5e915cb2b6c572861b15c150e622a8105092613baa1bc4930a0d50d62f4807300e21922a18d431194e066c6705431833e068c647542ba85634ac653819b03123384a0e8d14a85750ac64a818d033e324ca0e8c8ea857068c0cb81a91a0650746684ad1959e186c56853a5820a4e92928d25105ad4f361a082c4a7770414273518d8df21bd422e918ca6b7168c5b54a35846607ca4d9c15b04364eda4d5cd951b3a147c67e48db823a026487447a18bd2183e04280830c91183622e86dd0aa7042c27644fb8d3e1c5c3ba40598096016471c442b8f42153a02ec6670cda0b2202ccccb009e013473a8e5300ba1824307842b00b21d543ab85332799016602c804d1ca64eec7328ccb009e39d402e860f08564f243048e7d0682392c27d8e770e7a26cca15853d863214e609e8e3289f701347298ccb009e39d402e860f08564f249bf442b809e39d40268e5300ba182473e860f00b2332c37b870f27760d047328e4b085639dc27d84ff1ce626ac719405d809a394c0278e7519960174106802d03ae14e42a99431029514e60278e75009a394c02e820d005a4dfc73b90751c96016438793bb1cca10ac73e84530c9510ae3878a350e7a39cc4d98505063238ca02ec04d1ca641d4725804f1cea021c041805d1cee14cc21c802f0295) (q (ReplayFast.packedGroup 6 0x40aab18c6b72255569635b95a4ac5f558cb01562d8e6616cc3c3562b9e9a58a675e819b1c51589e2d99130ac4b0e5c33d5343821e054c9a14dd9834e3762b11c6b90c2121c64338870ac43076c19b561f839e0a4a98cc5e3263131c630e8c709027204c465561d8cea1bfa87bc30921ed586eaad86fe8a37146c4535619840e2e828abc24f074a0e84186830f2b9619c423b847522ae015401956179792186c5e556158e5a1842b09c6f70df61d6a87ec68d0d5e43f2b08c05500ae185a3fac679052507fe0ff87f50fa1577634e95dcac1f1a7431187190bf95836399853eac1703cc366865b090d58268ce81baaa2b023c07981892a294d0e9a18140ac0f188c38c8740abe7178caf9560588e216a42c051df805e00c48ef5603a70e0612b00c8b722ce22b2affc68b0be157f62f186a710d157ee353888cabf31a8436452118d864842afbc0850106193aafac67f0c521b22af9c725114d56c618495b0abe31ae43988612ab63091cad855ef849a081c0ec55ed808600fc14755eb83f2184aaf4c02b005e0612846c6932119032608180c89d5f3abc70a819b1e7d579e3488868abcb069c0d48f3eabc7092418383c10745578635086ccabbf07f493655dd8c461b2a879d04f21e60e8a540c67f1501576ea5d80c6931b263404c829697bb2f7436555d982060332aebc40d150d575635186caaba71cb43094f079e0e3cba77dcefb032a379a783ce0703123c1a218c057086200caae8c6710b09573e0829524a00f108c8034899908e2262ae6c6231905572e1ca8582a2af0b148ab82cca18b42ac8628546a4db1c6434e86230bfa49b43a055c9a09e43cc1d255c78132032a860c243060a07f440dc351054e430440d55c59eea098c70e50438de6410a5d0c6bd058a2e8430955c3849e42c2ae0d3f9029a059c19d55bf88d61a4c8ad55bd8d0e1c242f950f7861643dc2c255bb88e2456aadcc477006556de23a857cab6b1a5c24f55b388d64362ad8c1eb03b141ae26e906aa7e719fc31493f2ab5f1a54ad6c249052151b612186a928d956ae11d864e97f71a7c33f84fb0c522feaad4c72b0f09569e30e89e2a39b22fc32e91ccab4b091434a867aab47114c21a55a18e1a18a4ac651198d2a11c488c53d5a7aa1b2a6fac0b7076a37d29f3c0cb01364f9aacfc3b7047e0b4481791d52b3b1fec4655287a50e1dd28d2c4e12349566e5ec915d263d566630d89e2974b0c041d48ba4ab1b0d7c38e8740901b1784406535f84724d7aa67c5e3299d4f3e32093cea6c717a49b140018096000293bc70f24ed4a8e34092a2aad71a04ac65505847255aa295c5d10a5552be2239504a927056ca4951b982c652ba0afc15f2371531e22094c698eb19a463a549582b65252938c72524e1482602b9208a0a71c8c8295433888650ca001c165000555ce2259572aabb113caae51e181da47828ddc115237552860aa94a0aa431c5ca9054d981e65362a71c5bf29c54ede0aa93b6ab2f046c9734bdb8d562f6a2b2c0850ac9469e33491a6ab1f0c14ac754138d3e504aab8c44b2ae155a60ae9568a317014c8c540bd81ea02f2a58c159296154a623a9528895f122c2574cdf82c6337aa47c0fd291d50f634a943ca76b056c9da537981da4de23a6c16f0e994ebe22193aeab2b056497b4201843608020f0c21f03c14bce1df92f2a4ab1c6492a5593897648a29dcc45d277118062298600a9b705dca6d54c5846653129bec23b26f918261178608a6a308549a854478cd2511a543c67f150d352e3348d4aa6cf06249b348ad8d4e22b29bdc44f26f54dce0769372a69f08c49a7489f8e3e227a44ac1531129224e38f889290f3010443c559181e20b6ca318804a967025ca59405980920162a38c0f928e14eb639893aca507113494150bd839e42f2301c44d0c05429602190a4a0a70f2c8299160ab1f09041e58382a5474a8ca09555b8616556aac6d28728254c461729310ab1745bc4658768ab131cac89b558784920efcac2c3d52279560e2d98c0a8ca3194432b936ca30308dc8c05581882e00ac064557f846207baabec2390c9d50ce0ac83ff0a3e1044a198550aaf70414066488b9076222a9afd17f0c99141628286fe80071cf41b54001a6be000c00087d1028955e602581590f3d078e10d85ef039a078aabbc0ff097648faabac11102be064c0975573844e05943cf557182ca1cf42aa556f82065492ab6c6730cf2130aab5c6dd0c9d557630684332ab955a618c8132aacf041424b87e6a3c312049bc452b896614ac8f08572aacb199c3398290a0cb08e48325563814e029433d5561821608e436e82faaabf042427746018c0212d421b555d8dba4542a86c1052a19556e1848032aab300c40f847b1839e1ec2aabc4bb2aab03fc27355538d6a119caa8c6930cf5553e2c2954d830200ca8c5c1692315205e1828357102e0e0aa82d505081d552e3998eb4aa930abc07e88ceaa8f118c2425545a1ba1b32aa1d27505fe4b4aaa0c44f086d54fe28485070e26426a9d3c7b30f9603540058140859702049d342c3859619cc161553d8bc61a74446553b91a240c49655539860e0ef482255378c6e1d72a9ad0e90e1e101c37f830d006554ce0b491e29fbb19fc7ee553181f648faa97d32d0b0554b62d9857caa570bac8bd5529805600bc0c28582aa4f0404a92c09920f1) (ReplayFast.packedGroup 6 0x29f24c7c46b2dc20eb41d996fd14ce1c0cb7483cb0e3a161c91b87132cf6166c11e824322e62994539898f14ee1adc84685e90dfa485c53a4a7d87962a5a1c5d6e107661c0c16c83cb0e3a0c141c58a7d1506161c97f87630b4211c452a4a838d1a1a1c55d4a7d8b2e0e2a3b1d2ff0eca166c45f8585203a415ca88438b8e060b641e5871d060a1d8c3468589245e4bfc45f859b203a415c3ba865d2dba0e2a3b1d6e107662a748de8abf14fa5ba438e873915761784343876327e62a0a3b1c69505e60914148829503da1d8a54eca7d237a5b841d987032dd21c7439c869708d648dcb3d859b047a195c121917328fe235443e8adf05e60a4414a81db03da030c98a8a8b11d62a7298ac69705e61d8c14a4adf8d2e2b6454782e10522076c2f98adf0c3a423c35e8b94953b1c4c2fa840d0a1e1364b774a7da37a5b8498a82f314f92a5eb3d857d0cae591253ed6e107660eb454b846b0d2e5ba438e92372cf6166c11e824322e60a4453e88d503b658dc43e85e9153659fc54e55118eea05f4b3b53038d6a4c0a9f9d63b2df223528dec71d0e065b841d983ad05b20f2c951858909f6234c432898f1536161c36396e90e72241c4858abb08d61a5cb3d823d04862a2c17082950522030c0f68ab10a921cfc311943b2a222b5a6c5c15923792ac638985070a161054b7742d985b21c0c1e592a30b0e55ac1d984fb11aa21f4469869f0e3a0dfc55887132df6296a558d3f315610b6616c8d8aac9f11148d74d8badc20ecc52f4a8585220a540f580332c9e02642c148e78a16143c2b3841685b30b64b7083b314b11d8e35b888508ba041432585e92dbd0d4e0e7944a85b35b841d996fd2dd20b641758a490d2a0914b638291052a020c03e81c509b6031c1fd802906e207ca16cd6e107665bf438196e907961dbc38e830506fe5c0417996c909a20d64a1e859307b63fec6c58fbb07ee1d8c0e281c701ce39c40788a8511aa234cb7c91a310ca239ca2182d906a20d4c3a1843f1012085cabc4a858eea58ec542570187961dbc1bf8a650b26090cb1d967b11aa11ac536868d07b6362cb7c56ff882e143ab7cc2432df21184b3d56fd87625b82b7dc865150d5be6356824310d15bde382830506be077c5d283a92d6220aaac6c7072b195bd6120868510d1409e2a69026950f2a1c9f5840d0a92141a9f5c70527d55bce2d0911cade3115c28756ef82760222b76c40d0a1d4da634a82f3051e4da414856eb8a9a1712b74c3a72dc15b9e12286b705ca0b12b72c5430e6a180ab71c6030a195b8638e870322c15b7ea5d88b4adbb05f42bf56db8d2a2212b6cc5a10b895b5e35585a30ef5458618283cb0ca21d9c8b096baadab168c52a56d3ad9a0feab68c245058d5b3e33586710dbd5b3603f807d06f909fe137827f0cf55b2e0ca8deead8f0914af686950d6e221414888152d8d5b261ed83f2ad8f08d48d256c58d621852b61c5e30de2278ab60d16713c55afe34f86ab16e15af640482d691431ab4450546396924c945a844a98e6a150a057c46321c657843648487044a186405980af26ba0b5c20c880528c612a2b26d64d2c4d5aee3289286a2c322fc32e905722c15ae62bd915aad6f090c32c52e38bd24b8a9aec6bd26b95ad62da90249327048c0a748a58d2a1b7a32cc38322ba1db2329c8a50ca619644c98764aad71a7cab555eb8d721cc4af556b3848e512ab58c80f06395ab633396aca2d71b048b556af8d021d92b56c49f08aa13b2936c35f24d95aae11b90a6ad533fec77a834d1f4d5a9e03e82faad4b0dc41b784df011110b6216840aad470c3c0c0839ead4305d40e4569f808a00fc24f5339a6722312b1dc3cf2c755a761d7958eacf70f2c182857d0b06166c0be967b0eed5a6e1209052a87b08ccab2943cad3307f441591a306a15a5e0168184a517188c38e90d110ca583c1a28740837f118c364928b094d06f62d893ef2075017e0de805f037d5a4e46388c522ce2194b4948c391865a1ab4ad22d1006439ab49d607068a583ab0cc24d2c315a46a708292a62740c43c8931307055a3e43d919713c55a36442968b858608bc9295689876e4a1ab43c45d09cd4a8e34f92a2ad0b090cb3556838f621852b40d075058959fe30e95bcacfb16ccb0655e788c6579ab3dd03307154fbe39a843327de59e69cb8546acef19741c55675845e083a9acc1fd2c1d229645288a711a223149ac56738c4617eab38c717227559be2f486451b59540604c9500acdb0c04190536d879a1ab4121936caa5b558c0c25375a6ea19c4a96566b8d5e118c446566985e60fdab33c6730529599634a8292acc71aac3479520a6b34d643b255b9ab6e56e42be56618c3a227ab2fc695052957ee2f195faacbb1a948834e9f876209043478e9eacb70f34b1d4c7b8c5231eaac5c3ad2b154b4e18092d317b15966347959aa91f08aca47546d8bc651b2b2bc22b05f5595637a90a50671594ea9686712c4d59467f58ff50e7a3f42b27c67908ea11dca3f8032ac9b19c4b21564b8196571c04e8582ac931ccc37f56038e6616cca96857f0cea11dcb015647864e1bfab22c59b25fd590e2d98584ac83010c020833e8f1716d43c5563f8d5a4a1ab1ec1fd220d58ee3568774a6b74d6c5bb56398d3e1a049434993932622fab1bc6b7211d58d606782a8ac671a7ca90558bab16))) (q (ReplayFast.packedGroup 6 0x402ab97c7032e5d5e4e2389792af7b1afc23384c2af7701bc03995890ae61ccc93557b188c62f6a82cc71920b15c5e3559716ac23186c5a854df8d721cc4b0853ef8c6e58528fcc3b92f05204e1dc92d910260c82826c04329bd41065a991f92f624104826526b80a6015c2a3504d973a166c5c385a116e240ec82693ef172941365ce8957170e16845b8903b030625540c090e914be40fc2c3859b16824134bdd926b165a5ef4bd9c8d10f225ecabded11125b62c5a935d2d9118a21949358b8eaf771cbc413504d861a413486257b1a3f22e74bd897b996fa167c5c357b1a3f22e7482f97a796fa168c5b8526b97361874ac650418b36410438984aca083417c82050c58df64312820c59b0b26155c256850b0a0e0c1ca0695972f4d12b68778593243e155c935866b0cea12b48208508acf3278c5a8564385c20a4a256c55727be016c84d854100fa12b2820c55727c24f7c4c18085089a426c820850aa3f35ec45a951318e664a5489886712c8657a4b3c8437010a11448fc57b187aa5ec2bdbd0e9264d5ece9508b8eaf6358b4bd897b30b362e1cbdad21f0ce21e22bd9c59d16f95ec65b8859b29b95ebe2a485caaf5b146428f8ef6a15b031c0668695297512b622790ad09d212b433d57ab864a5032a89c0572a255a7e33c866d2d3d59f65a183cf163159e639996792cf95ea60b5932caf4f180c2a057a5a33e15526a9c5ed0422354a153c6a9054d5e8e35688ccaf431a3cb44579f8d1e0eec3b6579d8772501abcdc3b7280d5e661dd9206870f0ecc1c3579783fa090c3c952dd81c249a496e5795a68a0fe2bc9c6bf09855e462d08b72af1f4424875889eaf1b113c21c578b859e0b0abc4c6e70ecd433639290ccac371c4c33a84772c355876b0e8584af0f1c7c3bd56998e4e5a62b1ad635098543ee2f0868721f6481a831c8bf0ed51e663cc83888ddb1bb437186e90dde418abaec5e90c954daebae88be919b2334bc386e726d55e1e3ba86e11199563e1d8958eaf0b0f2ca0957838d021d9a309c72327ad102630b86130812568a153c3c915be07f48e982a6af031a04acd516d848a45b2bbfc23b06f95df611a81f0aef704e40935779861a094c1d257778b6248da94cd29924b534ee0ef8d3aa19b1a9c86655858d665612b5dc58f0d1a49d28b6c6c122d94d36343934ca39b1944b5d91cd0ecd5dd6389804300820cf2bb9d3251671263638983072c8226328aed15d15395dc6a12864aa0fb09241e0907c8f9f01343e7576f8d72589abb6c3b30b1a1962bb5c61d11595da68ae9206a7b71c6c21186a727b5413e1cd904e931b2634af151538e36454a850c5e121414c4634a9310aecf0ef41ed498d931a4a72bb2cfbd0bde3d8abb1cf4903423892bb0d261244d224e30e8892aebf231c462916710ca59841a29254a7b718749ed575da03a4442badc26b01ea099abacc5c701ee03cc13457578bba3d3a850c68b21415d561e78a4eaea72d2496d8b0ca0831bcc8205751823a0612ba7d2db14954586401877897eb0ec48b04be997d20f2c5fa574d82061f9a8afc7790eee19748af574b8c2e192aba4c3c307e55d1e30d8b96ae8b1a7c3bc574396024ab45aa57418c3622b287ec58f21f95cfe08584e8ae7b186c90b54ff82b653fab9dc72322c15ce635b908cae6f0f5c75a498d8736456c4c681eb21e91b6636c867aae6b1acc5fc57338d821e12b98c595206d5cbe38c86810c46500a9fbc6812c1e4fdc3b2572d82ae52aa5d3c717174e59c2b95c5692e531c3c3ac572788a210e2b92d39f0a895c8e08e809f03095c8625c867aae3f1034283565f85e6597ab8ed3471bc953ce22e94f2ae37167cb8cc72122755c5e38b8772ae2b186499047f388ba495a3f4c55b0a850aae11581d5055608223e7c2150fd100463e787f300215c4e04680d2ae230a04ab7570f829a052439793c8ae1b115c022805101fa4602b85c16f21355c2606595c704aa0e8ab83c02700fa04f2701c61d03fa380ab82c54d25015ac692d83b703be5ac446252ab849e4aaab81d5bd237e4a82b80c80b05ad5bf620681290a1d5a4635b824505ca5a4416350b9a17204cab7dc10f290d595630c958ca87b0bbca1e55e58dfa5952a0fc19b2bc9000e1138002804b0094a0f56d78e425b5ab2ec71f2cb94c863459320a6131c3c98454c583a65312aa1c70b2a8554d602b9534a95b00eca5656f980fe193ab77c6930dbd575e43e95d6add31874642568ba46616acb455699860a5a6456f53ed8b564fb2b45c6b320d20f5c17588850e625a2c22e9556adc30f5c17583f2adbf19c42be56c788b6139ab11c7312c4559fe2d59220a7e702149f9567b83aa084283dc73120f559de11883faac8b16ac919560b81ee582ab1dc3c9162d57d631495f8abcf01f427340af8d4202baa88c67f271718a49f5938b2bf14fce03e84e8a6ef0ecc93f5315a2ba2b7a90bc69d0d9147761e48be2a37b4a849fb95a6a1571ccc37f8547215605b48b9d3c902912b7e18291dc9577043c9bb4a9d84860e0a54bc6832bc12a0e35095f494fb46fc3b24a73848e0822537c407082d299e34186cc94cb1aacaf34807900e0b5a4c7d32516f11d8e2f486bd211d0e2e34f86c885b30b641e5871d060a1c0cb7096fd07660e2c4c78a6d0d1a162497f87630b4211c4537498f8e061c74235898f0b2e) (q (ReplayFast.packedGroup 6 0x1bd41dc83bb186a2f2c19c81ed18e92b764bf829b0fe61be433b86fd0bd21bd456e944703fa2f241ef83e707462b8c643834b18c631b43ab87592fc64e5c1798cf107762f2a643cd6b1a420674a4088db19b1318e2f48ae30dfa19dc1d187f30dea0d2c1af8c352566565c46d8cf119d606846484add8bd217b4523497f95ba17a42f6829b042225fc6ab4c6191b601b4a924c3999e20d2c6a44bc98bd2320c33b86fd0bda4a5c98d8c35179607d469d4a238e12288a56ecadd03fa2f246c683df1b0e17a45e6c3b315c52f2614d837f0fe65b242f48add03fa320c18283a72ed22a7256ec5e90bda0a6c523c2111aad288e343976c92ff2d440fe8bf6902360ac53d47f38fe636b45e498330fe619bc33b86690bd23184408897f0dbe5ba46448c5306e607f451a8d33052247524bfc81118c22f241ac86770dfa17a416783e3073a291c4bf8c8918a6318c4dcc7270d520f24860497f846e288c0bc837d0dfa2f2433b83e3073a0b3c334835905e60be4035845b22fe28e44bf98211371291e11b8bc9144605e437e85e90dea0dccb2096e905f2116c8bf8a47147120466308bc9144605e43f986fd0cd21bd456e823710220dccb2096e9110a0be422d899d0111204637e8bc90cee0f8c1ce8237059e288c0bc835906fa321c6428c1518c630e417083ad10222f32643c66914461fcc44282f900d6116c4ce906695bb31843348bc930661fcc33786770bda1b7cb748c1506f20dcc56e81f31872318c14883ad23aa34e2630c669179260cc33786770bda1b1c643837906e607ccbfb8c6119162b74a1b82c505220f1cc0295cca86f0b84c184c61990e0dccbfb85ed06f207cc5e486770dfa17a4a1b83e3073a60ec1d6961118c160ee5e48d86b06346d46c354378cee19a414895cd286e0edc6ad4bc98fe636b4c198bc907ba0fa43f991851916355cc188d8ca86f0b44ae64c8b8bd2304c60a861b1821288e3f986f90dea1d54511983a98db322c62a81fd182d2f26337867707d20f741624add8cde19dc37e924d07a60fa41624a238dfa1fcc8c286770cd219bc36f83e3073a042c17982f70dea221437c87550bd260f42869437144613646d68bc915ba31b405b982b193d288ec1990a700ae288ac1ec7f30cd219bc36f810b05ee2214c1985e90bd61bd422a9441082e142c26490a7086e288ac1dd6e91b5960e66968ce319524edc67e5835b06a349ab74cc870bd22e6cb748c88b06f11142218d9ea88317aca2058359a3a17e469757e9afd236b2c19c5e90bda50babf4cd570bf23662a23c9d7148207f44ce51dd9b5a363c2f78d44a3ab3214bf48c38988347746114bab983a0eb46204a238bd2014c4eb8a41133a51540fe8a231a9e33b428f8d4c8fe72eac63885e90bda08ec106866f0cee19a41bd87f307c6205416380ff08ba4f3c92b47f38bd217b411d820d0cde19dc16282eb0fe52eae63887530bd247541b9837b289a117492b9447175660cc6c64bab9822266c5d58d44b06717a422e92570dba60c614e8d66a88f17a42f6823b041a355a8eacc710cee19a41b983e307ba513414891d518e20dcca26837b0ea617a42f6823b041a511c6ab8d4508ba07f492b8c1113362eaaa23cc4d18e219dc334837307c60f74a268c1d052235140ef8bb8a3ab17a46418c3523aa2f2a5d5cbe3133a077ca0a9447175560bec158a7b305b0ecc5e1582b87620eec55b49eb8ff609aa4dcc9b9102227aa199c33320f12f3e22f8bcea3ef47dcc14c19b0312333a638c23b2fb52f3e11c975c979317a45e78bc898db17a46388c6cb04f17b4bf55261a4c21db2c12ca35052146163378669230946d6c1091b4b04719dc33482f3052160861db83b11845607e04084d9018d49869309254b03b325468f825f1a35606e0f8832d05295d86bb08740b0330a7c68e58179a0a342412f8c92a3ef47dc6685815845643fac09c08100fe5d72c08cd59302234daa1bc6f52af6125ca1b581184be3272c07c21f044634d2c04c5e90bda6022c06c8430849602e206850cb0130bdc175820ab00f19bc33486deb00b40bc1db88bf1a72415c0ef8ba518c1600e37c86f50eb160061e183faafff124c20b4c738bd217ac299843898e331c463957fd876e47425e7cbcf0c3a2f2abfdc5490a19291e520861d148d5fde2f497f6aff31a8c34e8c12afef30bc30d8c3494fb29f42f8571f8b0e5c7abfacd451ace097c65757f39a8a35d418c8ce6afe308bc87f57ef8bd2585e040807f0c91321e2f48c86ab9b17a4b0b4c87990e18a430d8c8a990f17a4ae68c86afdb17b413d97eb846207c2bf4c1df179947560ef8d4490230c04386824103be4754408831cafcf002c9da57e58c3a59babf1c5e90c8a1be437a83fb2fc31d6422f9218a32704848c9526f8e321c1430e926f0bf95f7e22f8648afbb116c27657db88ba5d72becc597229611ac349849f09be549256ecae915ba187457157d78cda19cc36f53078e264c1abeac0f302b6066c0dc4197afaa3bfc0cb8deeafab06340d18de4afa75f4c74b81a31b8d5f4e0cf97d2a307116c8c14f7b9ef63f1412f8e2aafa706a46f757d18d1e489abe7ccaf19ce066c69857cd876e0eec47657cb9e86068c70d5339a6721db2be4c55b0ea95f1e323885311595f1634687030c464fd491657c38c82190c04457c1830a00a4adc57bf8846) (ReplayFast.packedGroup 6 0x34ac69385110a8a00dc04680ed035a110c02d8d23066a52f468d8d21043e05943cf80690f5a213405e85511a3e1cf43068d2e8997175469840d7809217b46228d29192a34ac693808d01da06b42218d23297a34840b280d70106059c09d81f319d6346cc01851f271a5d74431951d1a5d035e62294bd1a420594221803721364cb419a8ceb1a36147c10f938d0f3e218c3d68551017a1ce439e8d1f2a0a34ba000c5eb08aa105c249850109fa128426384cb099231fc2598c8318ea1be437a8d29192a34ac6938037011a03b40d68d23297a348400081670f4233ac697875b0a3e1cf461b4001a97a34840b28443009217a42f6909b265a0cd46758d1b0a3e087c3cf80010f6e0d2c06b8d1d05360842641c11d0df24b9c2a24c7f9a5a31d60b781c898db363c2808da70b3619d48b247b58f6a02e2631c6f918a7014c02b8544930f0d344c34c5185425642626c1731893116c2b94c4582de4892621c5e918fd2af62f48abc98730dcc84d4c35892e55ea617c5bf034605540dd4ae380a22b8a60ac5e90bd65e32609d2c5289d2fde11582b321fd2f7604780f501712f362f6977d078651325e5c22529a92f0e04680b897730adc9344a4784761d4cbed49d7809a086c3cd49d58dfa1bd4bf6833b18ed1fce337866930121fccbf886de8fe71fcc334888513a308bcbed47f38df21bd4c1987f292ff187430d8b9a8fe7187c3ab411b8fe635d45a2811b068a17a42f6897f148d26d636590dd2f0525fe08d83c70fe626d46d6866f0cee17a430f82c505d62b74322411b823625fc3f986f90dea1d5c4eb866913a2275462184df22164f3a4eac6f90dea1fcc3ab86430eb2274c4eb86690ae2312c30c85e918a2277c8858c49279e5f1c26a8c4493a3046c5e1897f13a20e9c37c86f50fe61d5c62985e918a21a7462686870c324fd490349d18df21bd43f987570eb2117c4eb8c4d0cee1bf433485e907f605dc4e889d50c9127463348109279d25fe5e1811b189a1fcc33786770dfa19a437a89d112fe1b7cbed89d5846a0a4419c8bb92ffa30724e8c5e9023631446268c550c3a59bc6c683e1023631545e186c7300e187cbed8213046a2f2c1d38c4d0e0a17a4628861d13a227543f98d671aea35146ab8d311b4203dc0b08687240e231c43e85f1088e52b40ef91da97970e9c2f4811b18a21c6462687050c3a152439f88b10f22481a5e1c11b1786274c4eb87f30df21bf42f686f517961d5c3ac8add0472190417982f9011207c40b98339291630725e5c6f50fe61bf42f68d8712fe0bcc17b8bb903e20edc19c8c1c92ff17a46288c4d2fca315208dc11b12fe2f0e1ef8d8c95bb1be42f486f52fc21d5a520c5e90bda08ac106497f8cee19bc4bf8bcb12fe2b7408d897f14822f341e983e117ba19dc337897f102a046c3f986fd0dea0f14a59833d2b2e2f0c531811b074e2d5c5c98b03060a1a1c3848241303a063432c4bdd823629045ee4bcd936a2f345eec3c316612f363f986f90cde19a42f686f52efa1d5c36f966e97970b1c30f89b51b5929064bf8bcb14820f4c5ab4bcb92fe2b764da8adc97872b8c68782c117952b8e02085ed0bd6027c08e803294830c4c33b866f12fe205408d83a70cd217b42f5837f078a29045e1944d0c3e590c163803f29c2025c9b7803309921e845e6870b15c64b2c416887d17b92f8e340868719092f7637a85970a1e10349188b9295c71bf40be8ae3024d2f36a32914a97871fcc37c86f5300e1d5cb374add8cde19dc162861f1b1129064bf89b58fe61be433486f50c3222143ab96e8933b090432c497f92fe2c6a30fc5e90bda08bc106411b92fe29044ce8d770fe61bf437a861f19e2046cacb833a8237046c598461f82361fcc6b586fd0bd217b437a804b0696055c6a4820d04220b048399075042608bc65f8d5b0672360c07889b5185e5fdc30f924482371fcc6b585e90bda0c4c1ad811b1a92083410882c120e641d4041822f197e356ca458d8315ba426c6864add8122564453dc61b1725046e3f98d6b062617b41a58cf102360524041816703e6334a08dc3130fe635ac2f485ed0bd6046c0908cd3289a07cc6c180870bf235e421b903b087126764ce897f0dfa29ec9268ab79526308c1d98aa295270ee41d68ab694f72f8c1dc8a92933b25fc3f986fd0dea0ce44ce8add14f60ecc58d86fd249a60ac5e14a7b8dfa29ec55b924d15252f266768cff0bf233d253dcadd076229ea56ec5e90dea1fcc37e833920ea076c19d97750cde19dc33485ed0bd607b456e829518ea0e8c5e482c7012e04e40194bcb9a0e33a41a58d0a97932fdc1d98a9295bb17a416782e105e6304460a8c8b0d0e5fe456e499d8bd241d433786770bda01c4028899d03e20b841634add97ba56f2520c5e912fe304c3f986fd0dea2b746b58a4117920cecaf2959718712f262f48bcb190617b40fa91d1186929062f487f31ad61bf451f8a410cde19dc33485ed0bd61bd41708291052a41d46a482c706964dbc04b8cf10066565c090833b03e6020c571d03b02992b762f486fd249a2f345a8497f8bd217b414d82111aae2b744bf85e90bda07f46418bc918c60e441de83bf07c230d457181f51796077c69a8d1b1a0a0a7c0c48cb92966325a631c5e90536511c3f986770dfa0fec1d1941b15c6318c6ad829f197d318e3f986fd0bd2))))) (q (q (q (ReplayFast.packedGroup 6 0x112c39e8227230d02f600081fb03461bd46c784550a16062468a8ae3198a02340d08d7f297a35c407985eb082e11e465f861f19da357c6a8980f1a7e0a7c12f880701791ea68398cae83f71bd46c784550a1617ac20b907300021ea4489861f136e07ec65385c3120a211cbae90a73005211e6c784550002329c2e18c99009a32fc64d82171b12058c11a8d3b1b3a46bc6468443053e211c65141fb800241cc6c78455122632fc6c4861f0f521be42f486f5006e07ec66948478bd6115420b866f0cee17a43018c43098e0b1c54441fb8c3200040b18d8f08aa17ac20b85e909b613243018d4d15162aa45668ac5159e1c9c35386870e1217c443b88470bfa22b42fd81fb088610aa545c5c31b4d26de26f97ee92271ea42f58d8f08aa105c83980010bd217b4489807f021603fc568820d136e2a2a489c0010f52058c2f58d8f08aa105c23c86f50a1641cc37c85e90bda2f246c48cdf041a60cc109875b151e244c674945520fe35dca2d8cc315c62a32674c6f519be17a42f6820d0106498c2854cdf97921ea437a8d8f08aa142c2f5841720e6000437c85e9136e32ac64d8a8b151e112c02880cf18861d6c6c690a706ea016a4dbcd47000241cc6c487a902c617ac6c78455082e11e437a850b008a17a42f680372b2e515483f8d771a9a1e6c4db919504b202eca8d808b011e337c8748139023a07d4c0b4cdf8bda01c402881f11add2f263d490730bd2290466f805300ae318c487890b12022f24619851f0c4233a46514cdf94821ea437a8d8f08aa142c2f5841720e6000402286f919be33a454796ab0eb533a652080010f52058c2f58d8f08aa105c23c86f50a1641cc2f4803701e6565ca2a907f1aee35343cd89b7232a096405d951b304e023c6b78ae31a2a345c2e18ce89227358c4898d5e95a317a408584df09ba358c6af85c315a1337e2f682131a862ac40f94cc3806e26dc3cf825904be1eb485294f71a092a3e6558ca71227170ca1d84db15a524362f484c9098e2b42484c5eb08aa105c2f4804f009224244868cc11992186c30184c912252a3601b879f136e1eb412c825f2a36429465c4a8b8cee19bc16782c70bd232ac6538c8d1932170c14f8a8b151a2a2430d84db151d2416a1a84db12091ea62f58d8f08aa105c23c86f50a1641cc0008ca501e6344c3d487b319be32fc6ae8d3d198603cc30f8d4f053e5c4a69ecd8f08aa337c37a850b0bd6105c23c9073194a00040798d13232a1f8402880ff1a7a05446b58d838476453269ed0b50001337e37a8d8f08aa142c2f5841708f241cc652800101e6344c8ca90ff006e367c6c18d7726a6353c66f89d69a2702eca8d808f19862b8c6894cdf994a19dc33485e919be35ac1979473052e35ec69e826314e9360e8398ca521fe35dc6cf8d91009e000407980370bd6363c22a841708f21bd4285804500aa474466180ff15c62fdc6898d5d011e089405d8d830f5a016c8b28ab0a3a303cc01b85e90bda546c3d6820d22cb084c1168d6b29a943fe2f58d8f08aa105c23c85e90c06310c2509379198541ce6418d8e999f333c68a818719c1333e0c6819f199d33a62f48d131a0a33a401d8221009610ac288851f20fe34426d1cda3031a062c6bf4da39a2a06946864d9d8002058c6c78459197e36242f48c431946013c22191ae9b1b32346528ca71922328c57185c30a3e035c6494d8981ee03cc64d4d8399ee46bc3cd91950176360665285c3194d35dec1b8d910896365a67bc16302aa33da6b7cd3b28b633246618cc5197232346598cc10896058c2e1822101e6147c2154d4d809e01346a64c8b9916364a6b5c1631a8305846b74d3b807600dc64b4c339b3e52246cb4c2b99fe111467a497f8bd230ac619897f0c5230c206bc1151b15000600080d71a6134be11d90a699db0cd4a264c858bba30da621c4b70c0530ce2f48c3318552b266218b8881af363c06b8ccb08aa510437a850b0bd6105c571914a81af0424a208c848003363c0008ced01ae2b2268ec21704c20a7c9ee40d79b1e19d437a944101ae142c636857c9577054c55d48198d160ec440c4d1ba91623ba687c08d2b21035e6c7944101ae342e2ea8c44959317a425086030df217ac69384a51a5a1154a208c83082e325423c803701da546c3d687c3233e342c27e8d290886565c67585450a3e55e40ac8ac90426154431387392eba34ba685c6750dea3344285938519d652d42c14d078f5e02e2676c0011b1e17ac22a841708f24de46764c858bba3212678c1532df533b66418cae990b32140e44cd38c8a495c3ac4cbf8bd21b7490c4c8b9b36147c67d4c8987621db2643c5eb0dea105c22b850a800300046c7944122a9321602285eb010a020c037807d02ee105c55886f5082a142c0b794d30279320e2f584552ffd000600086750afa51046c74a7d8e121a1c53e49ab9356320c28c851d19e9320e6c8852719ed31fe0b4932c800300046c785eb0dea1154a2084170a16124c6368cd11a5606a464a4c6d8ba230de084886382ee07223d0c5770a15132e08081c88003363c636800081af19d42be40018a0213f402485e90bd6115420b84790926000430180d71b3a368c6548d2d1b2a00dc04680ed035a05bc2218d81213652f419a8d731a82059410f879f0f5a02f41f68d6081af11e402486f90996311406b8d29192a) (ReplayFast.packedGroup 6 0x3dc6b340019b1e000400280bb1906362205dc1fb0002363c05e84fd09ea41cca188c8703862a3400284790b7e02ec3d58caf159a02fc22bc213044a089c11088471ab102ee8398a8d1b1e02f427a84fd190e11e400080bb159a32a4a228ca2817700046c780bd09fa13d4839943101761f346438a8d08f217a45548457021e4e143e2945d0f5e1444a8d907f1945115e6c780bd08ae1eb46ca8c7319f91eb6a228cf5296a34423d5c001038616fc6c780bd09fa13d483994310176321c546815b007211e4027879b088a32bc56680bf817e1eb43e193851b563404a5a8d18817f00046c780bd09ea13f46438479151a070c6578acd0b7e50c400285ed2a3602fc12c87ab2efa5fd23d5cd17199255dc6d441fb9b1e02f427a8da68177363c05e8a8d00021f049d984f509fa321c23c80bb270a320c0e18d8f017a13d40008ca7192632442df94b51951070e0008a8d02b600e40028d8f017a13d427e8c8708f2320c6c4943103f61eac0e187e10fc602ec64d8bcb1945070e0008d8f017a13f427a8c83286200146c48a8d02b6070a3d5c1fb1b1e02f427a84fd190e17a4301907f0992131c2ad8ac883f700046c780bd09fa13d46419431000a3624546815b03f61eaca7280011b1e02f427e84f5286200146c48a8d02b6321c23c87c1017604cc64e83130632513464b47ab8002363c05e84fd09ea320ca1880051b122a340ad8c8708f232ac05d94e483f702f45238dac817746543e097e7017500166c780bd09fa115c022810b197e001467287ab19ba07ec113821b19b253a466a47aba0e6363c05e84fd000a323c27a8c87122611e42f48603188612849bc8cb083f700040028d8f017a13f43d58cd902c241cc64780f3006e115c65f8ce503f6244c027964e8f5700048398d8f017a13f40028c8f01e600dc22b84f5190e32fc672810b122611e4022970d230232c4029804700ae546c6668cdd0f5a05549ca400583f6363c05e845709ea13f46439073197e000437e85e90dea001407980ef195632346218bf72e1a328c64c89d5067a32742fc8c970632309426d856912fd001648980050002056c0fd87aa800b07ec6c780bd09ea13f46439073122617a454789d7000a328c4868602800b2a3c4eb89b30002056c4848d8f017a115c27a84fd190e32fc4898479008a2b34a8d80bb0116001400594871552538c562805318e643a40908d10958b17a46158c4319652aa605e8d8f0bd22b146218aa91a212b166609445198d2aa62f48c432aee3652547c9091b1e02f422b84f509fa321c8398cbf122611e4000804519562b34a8d8d1719920144abb91931b52538c67f49d7809e00040ad80391b1e02f427a84fd190e41cc085891308f2115c0228445136633c43cd94870f82002c09980bb0626324463b8053192e4604ab48c9c9367363c05e90730216115c02282270442086c4d98c9d29d232624d9cd8f017a115c27a84fd190e32fc48984790002546c05f8259304e350c5fb8cb89213363c05e845709ea13f46439073197e244c23c800119c2329c6d289b302b603cc6c9804f088a2424a8d80bb017e3314005825917ee521cc138d429213363c05e84f509fa41cc0008ca701e633840ad81fb12261eaa0fdd0731b1e02f427a84fd190e11e40008a8d03f6329c07989b31b2624245478d149367363c05e84f520e6329c27e8c87122611e42f48603188612849bc8cc4921300046c780bd09ea41cc0fd8ca701e6115c27e8c87197e3694546815b0072244c23c844512123314a8d87ad232a53544eb82271aa260cc6b849099b1e02f427a845720e632fc0fd8da5194e2a34000804500a22fdc8c98d51136633ea0fdcd8f017a115c27e9073197e00040d980450bd216fc484805118862fdcb8689d51a8607ecabb91931b523654222983883f7363c05e845709fa32fc4848bf72e1a27546a185e918863534546800102b6363c05e845720e632fc6d68caf1a32366407981fa9213000454690731b1e02f427a84fd190e11e45629445155224246468cb5159b03cc547d3b326621ea2484cd8f017a13d427e8c8720e6244c22b8cbf00022424546815b021611e402280ef151e014c0b691fd01120434109812f290e1f143d7951b195611146514ac5800216fc6d54aa9951a363c05e845720e632fc0858001008a5114a5a8a8f191a33246608cb3088a4edc113821b197a53a465d4a8f951a363c05e845709ea13f46439073197e244c23c800101de2a3ca8d87ad0f864e146804a8fa8b632ac6518c91088a33c410d8a4119312a366c780bd09fa339a0fdc44503f526de0ad89b727092a2e222914695130adc07049b78f825392489cd8f017a13d427e80012862244cb8889b719c2069466d49b79b1e02f427a8001033e06746bf49139b1e02f427a84fd199e000205ecd8f288202f2482c5ed1a8e4d3c6a148478cee19a42f68d35303628d2411d047239d201e07e8bb88f530624a7b41fb830e0444a4340bd80021bd4839850b03f61ea46c081a30312068468a8d7f297a02f40fd80010f5206d40db86f51b1e142c2f48037034606246cd8da51ae23454225873d044e2b8c6628049011a55cc03491470f6e213441194eb0aa20db425083130c06016c64547a983f61bd428580010f5200dc07981a3031206846cd8d151afe058c57194bd198a35c402480bd1b4a)) (q (ReplayFast.packedGroup 6 0x3afc802900d02b603cc31994c68c5f02d402080450c5e25662cc850911e3174491b462f8e0a16dc38b862f0a92155c47888af117e4fac4fe91d912de1a2c3b2902f0b0e329c4d148f193de16dc80e90e720be27b2317c041008a10ce2c98508816b331405a89f112b2252c2db89bd05b2276496d89a30866163447c44338d0e0bfc1af87052d621d944b788c523b22194ad089fc816b252c4ac84330c3a186467880b50c5e16dc96d89cb05b22d42317c71300ee0104022807b264a32c205ac4330c32252c4ac861d19e2251403b8075007e010c022807900f618bc8ec80b512d226b499288ed0ae6269c05b854d1c3e17bc6fc462f8c52255205ac959128a252c21985b70e2e4b3c462880f0c3a186438280b5264a25dc4e581df076e0c0e1af82ff063902d603c807706fa4b3c46288650e0a006403d8573029602d44b5902712e502d6318862f007e010c0ef80b50e7a0d7c6fc80b711e102d60ef92cf118a21942c48705008200fc01a80432d6237cc74d87431dae0bfc18180b502a61534025924099e3331403a807b09cd26966708803259d10ce4a285b712b21c5c4a58cc519e2276c2198ce112e2162466697030e26077c4d24cf180ea01ec8ec84ee886701dc020804500f632d42c38cf108661c4c28681bd0ae510ce65a858719e225144a589590e0a16dc38b92cf199a231437984f710ca10cc8a9874113860d7c4d34cf1929625642db8717128a276c6828cf119ea4422682c5b70e26333267accf1259e231cbaf887d12d64c844cf4cf192ee26b4674c1df2e05276e3828041008a234c46888650f221cfc95085490b0e1422219c077003210ca4e0c9db05b22702666c7170082011438192cf118a21946664433886649f2670c5a12e2d3316662861919b633846744ce58b423392674c07500f613b2672c6ab280d3386349888499bf188c5164cdd8c3218a430e8a1b264a2e5266dc5971969336603a803f008a01ec2cb846b2931331603c807b19b21adc662975d1b59336603d807700ea010402285970a1215cc81f84ec99ab166c91b4cd38e060c6c18c9760999f0104022850e999b5fec39f4cc980ee01d403c807b0c5228e2662c5972d3e423265ac0770082011403d8509207e15ca64bcc97093d257e2f091a0926f077c6fa48dd8b263e2a2dbc95f20da25640208045198a14242c38cb511ba41b465989450a1a1c044a586870eca231443285b7127a153438d93eb126d16de03b80190b6e4962662c8dd20da32d403b807b142215ca659c0770082011403d86f31965237665a88dc9987153438d8742926f5cdc4aa48dda0da01040228cc30a1214342c3859712b224dc4a2870111ba24cc916894b0d1a231c4278867229e57d448d91d912a9330e03b807b245615ca65fc6f30a1932f63438681146132ee1df8c2a99731a043b54cb58082011483492330de6173665285cd0a1932ce3998cb18ae61432653c041008a1c4c2874ca580820114650c6f30a1d326e34b8292992f119c2764c919b7e3a4c0c48e88991b16748034c8b8e66150a643c6870d1e25d2641c9c1141e0d7c4d24a1187ae53d24cec68f13391ed604680ed0f6a5c4a503c0b71be528165088a050b3e281a508c5a10b462842639c4370a8d282651c85a3141130ae17095ec984b010402285570a11306e02a80510cf219c41664bf79282168c49c4bcb81fa595a5e4c0ff179129be2268a6e9793113c25b84e8977300dc0249466974f01fc041945720f12b4685f930f04112b3e863929508752b360aa9460958b46640dc4aa989fe1bfa547c27325352a362d9923695131c9cb614a478de6275e2c985ab2dbe2fe2486c6290d3e1a1c38b890d227526ce2c985de921b2354a908ba710fa4fa227ac67509ea24342ea85db0af9244e010813c921b13d407588630dea13d4000840d188a1432484c1770bb317640e448478b3207223e1c4b303851eb6000840d0dea14320fdc6f903f615123d5c66f0cd25f0c36f44f5800a34c215bc001081a1bd428341ff8a3a035a0fdc44f28a9001603180eb000203cc077800503f6323405f8bf7195632640ff8ca307fe17e415b8c910f5a324c08a84f50f56109c9d8945c8f5707fc6518001081a19d4293851f1952329425d85d108b613e4a4c44f583f603cc15b8c9100c603bc646800517ee326405f8cab03fe328c2fc84f500020ffc02880eb0dfa17a437a8c8f0f56147c652845b2302275464e833d192e0c641a58c1a8f5b00040ff8ca307fe2b8cabb8c8f1952149c3d5d50911290ade07981fb000a02fc65580ef191a2fdc64c81ff194617e427a805123260ada27ac0010bd2010c3e18a2c856f07ec079800501de32345fb8c99017e32ac0ff8ca30bf2014400086f90cee1bf42f48c9309ea01040b387ad193e0e8c5a8838119420adca1695930a7e460c11887aa8f8717bc64b47ad83f603cc00280ef191a2fdc64c80bf195607fc65185f900025fb464b85ef0bd22e3227ac0f303f600140778c8d17ee326405f8cab03fe328c2fc80eb000217a427a97ed0f57325c2f78b8c89eb324c64781870cee1bf437a8c9f074613d4013925d13aa0ce4a458a4c89eb2a24650838114a107ee07781fb199507fe25b81c283f707ecab386752aee15f20fdc0970cea51ec2c141c38bd217acaa040bf88ba32fa05ec3ff084902ee0ff8140800b) (q (ReplayFast.packedGroup 6 0x2d44cb86ad083e28ac9178ccd117e40743b98ce11462167c66e8a0c88ff1c4c05a847d132e0104022949f139a286c88888d70f2a26b4515859f1c8911ee1db868d0bc2077c23f902908f6496c46387f9119a21a223dc47b090227ac332447f876e1a3443b887f106a22343fd88c504d611fc92d447d901a220420f80b508fa26044b2899103be02d44b28981205e231c3fc884f076e1a3447480b70b1e18ce8168663090d11f6440880d08fa25d44b48633240e22fc80e911112d511f6406847d135240bc45f901d2222272223ec07700ea01e403d97cd047e1ab420f807700ea01e403d920721f6231c43e88f5016e11f481488ec91eb481c45f901d2222231c3fc841f047e1a3413581df133d233623e826a901b220405a89db101a25444b2480d9102107c4ed868d0d5a20344ba89e1047e0ec4466480d93b620343848e9f13460eec47a49a38e123a7c90388bf203a44444dd488184b2203401f804311020e9c4484881934e220435689a3083e1a3494387170e421c8c4e189cf00820114a4f49a78e121c2c4d448819346107c05a89810e161a54346803f0086220417990d313120a4c180823d11d2163c32c49a3816a268c1e6891e934702d401f8043134622044c449a3879e28544dd496f8e42167ca03441f816a00fc021841f134e27f45fa898b134625bc61583cd13b130ae4fa8687016a262c01f80432b36276644089d8942b00fc021888094131ac49f749fd934e107c020804513fa26bc4bc869714621a1c50a8a090e2e1c845cd949f1435285605a8997079e2732504c70b016a265c356959b250e27941d3824928fd269e20f89a7101b02d44ed880d074e0f0c4e08c8712ca3e044f7c2432f452036020803f0086224419b880d12d5269e20f8041008625e41e189cd066e20361b989a6883f02d420f880d132e28c43848e9f13b62792466c3cd1199203605a89db101a25464c88989130a1c244a8480d84b2206440649338762233240cc0452fb120364fa881913b1107e34780b512661c8c20f8997135e0f3c356870b2d11107e03c80b50036082403b8041007e006400e8043008a01ec50491f100d61a4c4c589a313ea27e4a4f83cf0d5a0edc0ef81fd029627bc21c8df11daa3d5474c8f53101a3d5c1f0835b083e4edc78e4a09816a28246158a15205e0bfc1af83b7118a22fc407901d063a44440ef8990985727fc5fac4c909b63362499c9cd17ea136c4994bf59266132466c4a158d1e02d403b807500f201ec4c089b113461ab466a97cd2a412826381870b136128162cf877293e337046dd49dd879a4c7a400c04100860e9c400918e93b701040218713077a41224e2d1f11459269e3898041007e010c4d382d9138241244b6889113c927061e183bd12d9269e01f8043173625ec1e1889092bf0bfc4af49a1a27625de40196ae9207174448149738e264a424a8c72317e9252e34f86ca928b496c8df9028927b0d1c6e5485b816e37ea05ac0b512951a465048a148a531cb431b8754816b14a405a870f0d211b960c481871b8d1a4602080451d424a822dbc709245d14a6294869106b222fc80e88c710ce02d42db8041008a527c38786e50e5a1d5c30c863712aa1a7c33f86c88d23237405a4529816a1c3c4d685b712521c8c3488259016a0114020949f117e407400c80170dca17a429489550d3e1dcc2cd8a05246e11c434c85852422093c0c246e58b6e1b9442d893c8dcb16dc8ac89508a5324a434880b50e1e1cb431b85290a921d52294c0b50e5a17a42db8723117e407437285290ee6216e2cf89448dcb02d438780450082527c45f90570b6e209c28782fd0b0e1c24ac796b113ba4a944d34529816a1adc9f7841923e207e439685e90b6e1c8c05a870f118a216c8d18041008a209c28782fd0b0e0d441e587710a521b9449796b125b624924b8c70f25111a4605a870f008a0104a4f88bf203a16dc348896b138647644e6971b135a2712348c8bf20ae407446291a3016a16dc391869107965e1418293d722120d441d381f91856239e4bc91f112ed1a464978cbb123518ce1dc88e28c5f1a7c3409406816b02d42c988e70c5e1a444b887010e2618cc4b989a1117e407405a8c2520be27024d0d02f0ece0ec44d049c18b6e09644e086ab08c6439c4ee8a150482463c87d49c1938216da4b9c5b70c6625c438987010dee18bc47386910e2e02d40208045249a0e9c3b388c5117e219480e905f0b26142461285490e86320c873893c92e326b405a4959a1ce23443c888d510ce168c4d687010d561a34a03922d074e163caf682cf152e2442473c5b70c661c5c05a8041003a011403d88e70d6e47644ba870320be164c4b88509194a30942a48973086a439c9ed89db252625da473c5b70c661c5c05a88e712f225d4314905f0b26276c4b88c2521ce25ca473c03f0086091465d82e1052619ac00c8017030a1a262c985828c6702d42c98a330c5e1a2405a84790b6e1c2431991d912f6309450e87210082007482f88e7141e1c4c35585a32f3626c2319c0b5184a2874652862f0b6e007403c807b0c9e417c507843508c62f6c9428a3c8c5f02d402080450c5e25644ff462f816a16dc317863313e926b62c98cce8c671dbc03b8075008200fc01a801d008a01e403d85990a12136c61285d1098e193c5188a15086a282471597572036) (ReplayFast.packedGroup 6 0x1d401a87090d0e11f400c801724020f1c0c290390cb101d623e892e806b11f44f0801d083e02d403b8075008200fc00d804300f201ec473887f14720f0c105820913920cdc44882cf07920d641b995ab146257c43518035145921fe4ba8c87003a0ec447389c915be45bc465876b0ffb161c65345cd860a274a23ec9db003911ee3fc88c70ed5082e00e83c32bd9039646b8e7c803b1ff423e8925016a010402185cd11d245d400e887f01ca262c4ca868108f6266438c8ec119a63df2072c01d003601e405a847d11d245d410588d701c9007623e88e922ea007403c807b0c91235e7ff82a51f5121fe23e88e922ea17343fe801d11ae23b423d8a3d0c3628ca23dc8e908fa11ec00e887e91db27e430d89f481cb23a400b8075016a11ec0728e6f003601e405a847d11d245d4105801700ea11ec07289250082010c7288e491c620a7418d83191cb239a41f48e6291d311f41ea892f0b9a1a0447389290d9e2492473c0b5123d2066385881890ff01d401f804500f64bf4ad486670ce2127c2e784ec90330eb4b5b47fd80ea01ec00e847b08f213a223ec47b003a01d403d84ed083e0074521892508fa2314432870b0b26107c02080451f1630942848a4514421524664871b0e7d11f620f801d1486249438591f9123111ee20f87fd016a247c2e6881908f60b3c168891b007e010c23e48198032005c0c296b48f171a04367c3c92b35173600e895488f7249400e80b508f617344cb83d5139a27941d682a720f628ea2e6cbd50d0211ec49280b50b9a247c34083c70e16566c35180b5003601e41ea820913760d7c38e95df27aa2d4430c95f08b9b0f1c05a89992b360f544f3447b8f161cac00e8731197a249438592150b0e1d9446388c510ce219423d8b9b139a28c443f958c88f702d436686cf0d46235c4cc40358e4e430200ec01d00d61a543498667124a00d420f80b500ee01d400d807900f608248f883c527c6266c4be8a39140611ec51f401d924a00d403b8079003a0efc1be85cc900316aca0b45cd80820114400941728121bcc2e68cb29003107c03b8075007e010c03c807b148a274c4be8919147220641af81df140e280a00ec035003a107c3fec07700ea01e403d89628f1b107c05a899b0c321874af88994803b0f1435980b50036007403c807b0d2a0bcc8e5864b0e62509494a84b32c4e10d201ac035124a01ac333803f008622443c6841f10020edc4b693e312f91e360358693007e010c44880b5003601e410491f10f1a26144b589c9137a272c23dc23f0d5211ea3c6c2ff00f202d400d820923e201ac3338045007e010c44886c7083e1e344be896511ce25d49f181fd0ffa3d4c2f78f948f1b01e405a801b041201ac333841f00ee01d401f804300f61e3451c89c513224f8c0fe89e11bfa3d4c12f82a68f1b010c8f34035807e010c44880b500ee006400d8079006a26c44bd83b704120df44e78a3303be052476c4035807e010c448807700f200d41be899f12d201dc03a807900f65f3403c80b50036082403b80191fa23e6c1a581491dd900d601f8043112202d403b8019003601e438388e904120df43c68cb3281200d40a489e112da26ec1db81df1db11e363c689ac91d300fc0218891083e23a23c6c03f0086224420f89250f1a23a64be841f076e01dc03a804300f201ec4e9837d06be3d940ef8a388f1b00fc0218891124a1c04379807700f250241be803512da26ec1db81dd86be3f4201ac0b5003600fc02188911d6a0f1c03b8019029201e41048035130a59644b54035802e02d403a80e106be1c7448d8301078e010401f8035008601141d48ba51db238347e58ea71ad23e2472e8ee51056077412f88a7009a02340878fab08021e341f387bf276a3cda46ecfb71c16098c7b142a784860a9a46bc87f19bd1c36386930a90b7077c42d48cd816a090c1208964876b08fc0ef83b5205922368b3888183fa433243fc6290c3a28ea2d6c0b50036007403d8c050d721cc494a85ad086a509243bc18f1e111fee38990488d230c049b646658c324d9223fc3cd13dd11f61df828e883f02d4332841f117e407423e898b222226f223ec59708fd107e23f858708fa107c340807700ea01e403d96af25421dac381870b074e28cc51289a9120e47d453f89e08ccb11f420f86c700ea01ec332447f88fa107c363807500f611fc332c47909dd11fe0208045241a11f423f8041008a14242a4841f13fe1c5c4fa9511196a27b223fc07500f6107c363847d09da333c3878cdb08fb26b43878665083e0104022859320be142461285490d2222fc23e901d08fd1a462c980790d8e01ec387864f0e261c042dd8041007e010cbc196af0d2247e40d681ab13e226a2348c041008a142447c8903246d199620f807700ea01e403d8665135a1c04389870f2d5e161c2c78c2520be23b447e88ff120e24542d1890c8ccb22fc80e8041008a23742c9905f0a1230942a4847d08ff28748738a0e88fb22fc80e88c510ca107c3b7807700ea01e403d87172ce24fac348441f88fa11fc4d7870b083e1994515922f117e40743fd480d8e4228123fdc0b50ff6265a332c47d016a265c3328a1b184a161c51892a1117e40743fdd1111399199605a847d132e107c390905f141a28c44ac846321ce25e485088d488ff1c4c4d6847d08fe2e6c38187170e26)))) (q (q (ReplayFast.packedGroup 6 0xde46174cd98ea60fea669c03b00720eb4b364ccf82ae0d1c0a0949b21312f761a593428f5703d410b91b117b9005e00b87aa999b005c8c14cc9802e464a662c0172f8532f600b97b69977005cb0d4cb5802e544a659c0172b9132c600b97c09563005c5584a85802e2a12653c0172605329600b90f29917005cb524c89802e5ae2643c0172b71320e00b91568863005c2184c2f802e41aa615c01721ed309600b95be980b005cadd4bf5802e462a5f4c0172ab52f6600b954e9797005c8c04ad5802e4d7a566c0172a692a8e00b90649503005ca0a4a45802e4d8a521c01720a928fe00b9238947b005c8ad4a3b802e469a51cc017240928ce00b91fc9463005c9054a2d802e46422b8c0170ae128ae00b917e944b005c87c446f802e11ba510c01721e9287600b90f09437005c8744a15802e4272507c017210d00ce00b80328113005c04449f983fa27e2506c26123b5281e70d825f1ee528165f483cf079a30fa501d6ed000127fe38491a893fb1a1c38292a12ebe44324fcd0cd21d65b5a4fac20f258e08bc3ae49f1a2c25e0a4f7c01708b645c20a0c157028127b61dc929893d71a0cb054951869a2542488c177122127a608a8acc90330c0440c49e781e630ba256c5a709591f3e01d87ce93cb1c149ed49e18e165ac24edc6952d212596052896493b31a3c64449d382d20722204c6710811273e38591f8939b17a46a949cb8e064fda4e4c3c92d3104b60a9812c92ab04444aa447381fe4f0a05ec4410179037e18380de808b11cc02249c585662f2a4e1c5b3191527062da9792937b0f5c8b649bb81da5c4a4cbc3d7132d26c638992b286731c4c19c433f8e260cfa19dc713067526be0b881730eb926b617983bf2b5d26a6ab19096934f19c4b5649a38e2657024cfc70b2b15266e3828a808a5711742954999807a531a4cbc24522d5265600b845f04724642096c10f025926463898340931709f4ab7498982a6043c293800f28dd26161dd83b7154526063c8903106022f6432b838292fb4dac916497b8b1a243a4bcc55b11c525d6037806d039125a602b805312d125b62c7922c92d7015c029855b12d31cbc2a24965802e094caa6495981ee0a744a896bc92ab0644a3c4951853a085c008433d8e260cf2497c52f259124a60b1818d0b8606ea492c16b0292053429d93c8923f1a4c50491f10bd2479426c82ab2146506248dc63b2185246600b9066814347bc07380e309da139c05086b72aa1245600b94f29223447c2b949079c2238b439e8e24906f1b6c34c400f8f7220dc06a800f0849240e0ae831906cd23fe1ff8441082123f601b80ed0f1d23e6a86947b0a1110ae0ac85bd085523d6abd80c7050a52ea476c72f23891936040807f0c9923a62fd8853094d239e877970b0a15238e387850a8f5303cc3d448d78cfe1c6c2a6938a919b1c6c2a693ea837f1a844338855037d221e43291a30e3a0d7cac683510c3257aa43fc4630d42129a1b5c2190696051e1b5949b028d1ff6150829f1f3d1e3672b8e4f053a39b23a2c5890b1e2b522e6c72f0e1e5f222d6c2e1261e0b0c85e956488fb1a1411f82d104cd10b600b91772255107e17f835f0e19082e758819b1c35037e38983c1067102d6223840e80f71a5c12580c1052501e600b86fb24d610b4019407597162cec1e58b4c80d705640a1404584a2037c0544043849e0b12020c017234900d600b8034807f005c0858035a0ca46043ab401d802e014c8cd401b868e473a00cc71307c60cdc19d823103a607c200bc41f08fa006400b85cd13d1005e00e801905fa5dd4389964107d20f7403c80b50036082400b803508fa00fc021807b22ea192c02083051312279c4e08b510c3a07f47018f5904be3e12020c01d0e2601044d691f2808300d400b801d139e006417e97750e2659041ee917513960d641d387090d0e498200cc92900d6010401a87090d0e107c05a8019133642ec12186590766246200cc04100320ec40224019808a010400c83a70766238c00e87132c821bec01f804304160f8c3c286670ce60a5a022c041006a481c45f9057008a2314432801906b201e405a801b04121c2456f871d0f1a1d02022c017016a266456f89ce808301ac02092a10069010600e847d1376005c4f3871d016a262420f89e900320d6403c801b041200d438487130082011446388c522ce2194ad38b512be21864bfd8744803311f400c892e80d71ff400e4019803a010c020833707860e9c01a88cd00320074bba86fb0086010419b83a700f202d400d8209002e00d4384841f00f60f1c035899b130a266475a89970c9e57c49039693132901ae1e4892880335da41c1401780ea007401a87090d0e1c4c20f80b50082010c1b991c7066e0bf41d383c3119a005c00c899a802f01d400e804300820dcc19b83c3119a0e9c8e386fb05fa005c36380350e121a1c389807900f61d5c3249175078e1ff432c401780ea007420f80b50082010c1b9806b066e266c4cb83c3119a005a035c075048601e405a801b003a082401a87090d0e1c4c20f8373238e0bf437d875700d647c452189cd122216b41e4976d145501ae03c807b00d6192203bc9e3232e2b7a035c043003a01041b98337074e471c17e8075048600d438486870e26005c00cd0bb110e196200bc06b0cd6010c00e804106e60cdc1d391c705fa) (q (ReplayFast.packedGroup 6 0x3fb26f5cded1e8206b47a54de98cd64b326dfc6672ccd36e66df8de91bd636e40d68e949b7f36fc0d0819d034a370a6dfceaf033e068c6df4deb8356507c6f54de99bd2507c7494ae58d8e2b9273fce811cfd2b96a348ae4a337114421d519982e649228cbd3ad0d825a027e4c1d103e93e267728fc9069a3e22145c28b2a311fd633587f4a31f0eb45785181881600ca7bbc15d290d3d8634093f50e165e0a748c1f30fde463a71bc04f1c6d39fe8c08e7f02ae3a426ddcf6b1ec100ee01c803b006e36ea50dca1b1722188c5c64f699ed2087c1138f7694071bd45014a1b8c525d1a093c1271435464e2f591dea323075c0194edf80963b7a740c15b1d013c8610e82231e413dae112821d044645947b54f61a2ca3d820e9c1d303ea463e2f686fea2cb0d047bf4f61843e089c7b04fd7843e0c648b248fd91fa1ecc9b94edf809e013476f4f699ed208847eb518b80aa08ac0445187a65a3c2285cce2d1d8242e47a85183844e43ea63dcc7b171146060ae815b02a63b2a8bfcd670dfd450e8a1836c97d73a7c5f5436986960da271ec231046e0cda6d9cdb31c7a03b46f34d7f82aa35fa740c16102aa3a0263dc62318f536ce07980ef1b6545de22f8572936b1a0438189b4a2e33b5c3bd4c97992e13ba8b6d2070e124d5a8b5c22322cb05749df836ca2c74c0416b516189262f82226c057089a02228adc15b03711d1e0aa87469c6f012471b4db181e203d46d85157821e051289dd2830a1d44ae76090f31df1440e2f686fd03e20cf285cc15b21725f52545c04f151543fe048817ea1f7112ca3e50f9820a13ba87bd3a52872116c2864ccf822a333a87ac15b030e53f49d950f38ae61444878c89521d74d049c250e982da15ca86dc03d24e53e3e28f8a189adf0dbc6b74f8586522aa2195c71306561bfa064c27d01913d7e7af8fad043a3da27afc21f04463d7a7bfcf851efe089410b8f8e9eff3e147bf821b1f5d3e1610c822704463e127b3c31706363d9a869d39d11fd43362e784951b3d431e11582088037054c1a3801b2187526c1b350c1966a0f3c58550bb94c202dc58048979922068444b509d8e6a151284cc35f03fa39ba77ec191032a36e2648cefd1921002e14f800a931312944c4436b82ae0daa503c21f04463d8a46ec8dd2426281a43bc8771c15425e1b9972aa10f104c019507383fa272a835c89d2bf1419e22a84eea0cb1684355868d07620904889876b0dd229944635055a0a6415453183cb149d41568299055078e1becb99505594960f245275053860e294247bc3b111ed41261929092a08f3d340d68deea0733d340c98e968b5f16bca6e4e21876209043479789070515c671084e109c615c448c82f707f1409e2ef900782ea042448a442d8dfa10b2499c2411265184e82b901d060a0f2c30950058e26591a7edc2410762414a7e5d2e522213eae33c9162999b01446664fa982ae043c18b81309f3f11549d44f95807251da7c5c10508aa53e2430c16310c10ad608586dd08ba13a213fc1cf056a015422c90a504fe28744c14f81821e51727b7d3c928093d963d8822f12a13d665a0835f17353d5e04196a69eab00b401382569ea7075c1064f378ade15b484d96fe9def3bdc1a38fda9e3b021c2774ed9805a04f276bc7230e3e1c846234ed580aa08bc0444a8985fe2a22269c69f0e461b3486d90d683a7074c0fa44cd89a613340444ead8cda199c16383e305993a861318e178bde2bea6fbc081010e0bea3f4c72f0fd1312e70b92131f89303658e83cf16092fc601e803b006e37da5f2cbe518be312c1e48c0c97cb2f945f883cf18792f961e683cb17c93a7e1e58b1a9d370f341e48b449d3350a40fb82e7058939be39183509cdb1cac90083dd0eb139a612195fc9cc739745ba8b8b0b3a2e0272ed35b0b42167c5b44e59805600c412b4e578e160eb4b9d4e518ab61864b09469187561a42727cf6f1f920c64756499f879a267a724c47508ee00ca722c30903e138c62ee81c7038a13845404e2189c6138448c875d0dba0fe265dc4751975387e37f8507081a0002701d53b2f0937f630d93209bf31c6c8688865263217ec28a873e9beb1aa4b1e45f38e0a20d443285f30e82076c1ac83389be70d7c38e87429be30824116822f0ead372e2e081ae9b832e3c34f969b167936a648c89de902f205c29391069b3f021495a4d9d846a08ec19e4d9b8d06485a4bbc9772e353656b78850a9b1f0cb40f74c4198820f2c1e78bd294e7091453949e981e606244f44d8d846e08cc147495186720c24104474792a21d1a6c4c10f28f109de08282771b0352eca8b4981875a2602438c6a110e1034e08a817e81770ef498340118072056c07b878e8017085c00887b701a6002c00680ba9aff03b4b0489ba9aef559c81f4d71879a4cea6b7c3f31ad708c419c4d63849e0f4c1644d5f889e12dcaaa4d5d8d4a5e1a6a9c45d09dd181e303907488f71a341dd858f08f640b2438c5c510e21b226a7c2d12ba9351e234840a9a870f549004d3f87aa4ba49f148138e16204a69ec68122065c6a669c70b19a534ee7108e010bf2389a69ac70f0ad2345e39587589a2b0dd48534d13820a13a2688cdd71c4a147c7114d058132061267ac45509d1239e387856911ce4182678c72b2e69337e45690eb21cd337608182fa93f30f3c4fc4cdb86f6) (ReplayFast.packedGroup 6 0x6ea952c70326c927c634f89f080330f7c00c5259a58e49628b6c68722d93a7e1e48e9e9aef35dc81d4d4f8d0a353a94cc6812bf1240e10f8902a527054c97b515782a6455a948c16f0995363e1198d8e9993014466440af8d0602ba215c04b085500fe22d803ea5130914b2148e98d4e23a2486c70712194a163859338a4fb1a74be24f019bca097c780527387220fe2790d4bb1e41498eb669524918340fc46084e494d729e453582d914d1498608484eca2cb3eec77183471f61114622884369b7745946dd400b9e6a390c078800a81a7024406951f3ac0a22ac2c04f2da1de417ca984f21a3e641e278fce0b03523a92632c5b908e2160a62ad4c9080e328260bcf211e3e087c7964a05940a305c63283c918a9305e5028c16858b199c33682c485c7056c09742df85c60b7c044525b8d0258ca92cc7b104220c2419c524187320f6a90bc2311bd9484eab78db8a41b1264a5d9078a34b2c2474f8b069c9339242c15191a29613927cec0391f3910be02b94c1085e46427a0c69f1dae2fbe5f786cc9d0319fc3428afa9bdb39140fb48b3805207544594cb1a0964a6c1d04acf81fe49a2192c1971e9a38a40c48f1686230c4419284f902e615fc08e909b25f222f66f68cb08c9b0dcc1fd4325864a193436388bd092e469245ec311252a116c45e8f41159d22f622d83110c9a041494a9233290a3a0435f88bc9d03116c188864d020a1b1c274848b0af922f6bde88bd018d0c96188864d0e5648f433792fd1d020c9427b9387241a1bfa740c3111d0147a68f492171d2d47a60cf9212a1730f541df92c08c9b193418892369ed75f4cb15464da5923dac32686c7234a48523c5c3c507f5193636391e906224a547b586c70f16117c32684e88f173dac36391a524820c4494a92331ed61b1c92c83d508b613a4914807f01d6083c92d878b15ca0c4c85c525b9b720f7473f97d32c52002a92cc311246149067b594daa4635b7c3c451e988b65cfa8e5d2310f0d082e1058f42a34b116c2eb91a48dcb47a437291cb1d1d48e60178416a4631e2437d932a9b67375c0cd8e829b6336c46d951b1834206746e351a78bae13927c2cf850312061c6de4f6b862248dc2b4831121963a2a740d6df24790c9618895d124790c463638311064a3a042d58c4c9d0315a42b68f6a864b0c4419285d118990c962da831109f2469c27e85690d8e15b42a9872b1dfa3a046858173064a0fea8d3d1b1234d48b619894109d0305cc74052198efa1bfa760ca1b1d8238b2188c5ab0b6a0c42760c19b1d810c4618882cb0d8e5f72188c5ab0621485e0d28eb0a42706ac7a143118d8e116c1888f6b8b6a4e8a787c0ef01e636d2188c45b0e563c3c363870f0622485c8ba85b52c2e13b2188c70f1e1e1cac36392170e561c3c3ab837306223c3c22d86c70f0a16d42bb857b0cde13b437f8f6b1f690c4622d8f0f0d8e0c4490985b50aa5484e3a9870f0e561b1c90992178f020f542bb85b51406143c27284912c5d484e63683f886231c3c22d872b1e1e1b1c3ab837306f2484c1f183dd07aa28ec14793870622209a909c7850b6a199c339866f0dfe154ca628292a41b0e6468251fda3fa0fd2905c19b1c15002e79a8e4323aa3b4c0058f2aa40b0c3401951fdae220fe28fcc72b0e1e0f943ab51d59e7a3b4c1a58f2aa073475481c8ebd031a3a3a8fbc1d5041147d60c3819d1e2147ce34b82790cf547b60a9815d1dcd479e57683b1163d477e34e86a316293c3e8a58f0e94731bd437e8a38996f606465b4f4b9b4e34c40c68d188f1729345288a4f0f16292a6d8c0f71b61382681c8e091e95476646e8a48a3ab40e40c3819f1e2d40e681c8efe9d1b063c0c88e1a9bc73a340d38de2a3a31a5c14a4faf9f5e2b928e5c19b1bc929ce53987b105253d6e7ad8ea31f423e4477083190035471e1a6834b1fa547167778ee1068a3b9a8dfc373067146c62b485b51d15377e6ef90471e853d2e7f7818b1e2d0c968598325155100d6081803489ff13fc7a551a980e601bc2b94f0f9e1e469e363845b0ba246966cf8572a3431c4c1978756a10f0a04aec4fb9aeca3f1a797c45b09dd223ebe9888e9e1f5ad42b48e8b8d8e1392744ce151e69223e4478f4c8ffb18fc044478d8ffa1e347458fb89c2b3a940c38f089c13067c0d2818d1d11381e3148a609bcf04f4859802720f23bf26f0cde11bce06947044de79bce06b47994de19f663cbc0d18e069a4b055c6924ddf9bc2377c70a81891e1d37860c581a51bc13fb683a8f5306793ebe2c68c7a9f07324c6484f6bab960f127aecaef05a22c1a77ec6690cea127a722ce450675287650e90872301391672283369c1306847044e8b854a3e0a47bc8f711c9049e37e81269d0b2fa419d4c478e361c7438c8c469a4b0d2c0054cf399e6349271bc04b1c6d3766184833c9b870a0c8f64dbb9b763dac7ae82211f5d223e4478e8b0312370a648c17906f9225e44b8c911dfa37647424f859bba066c7434c93810e4eaa647d1f7192a60a464781871925377e0d1818d1bbd3d2e554832923313d0683f8ca09bc306846f04aa1956a0eb45504eaf9a56348c0cc8d028ffb1ff43c64e9588ce56d2749cb3f0c362cf214bc6690cee0a5a740cf852165389e13982850cf538663348677052937b600f81849bd737ac6f68e19034a389a6f6c1a10346))) (q (ReplayFast.packedGroup 6 0x404477a851f20152a7e25c95cf21b23a0253bc37101112246179869511220a546c6824703e51de68a5964a8e8b2acc1d88a76855b04e4724429985321d1460c858285330ab45f982ad0e8a0a64ae78aa10ef22a9c96d8a3d17a20f8c54f887923b12a9e9a985b909663b5cae78aa1212614249cf84552b56184452f8ae51ea240642e1901495434d0c535d047034206947144779a6a60a643a282ad17e6573c9a188110ef2424c43c81712a7e0dbc22a8a6b214e042c46e47798ef22a7e389850a8ef34d0c54f859b10222a84b3888d510ce1c5c2dc8ed709661a04381838b273e268430c86111f5d0a663a28c19055a2a9c9a98ed721b2367c74082991b7221e4a9f8f9f051d0a661568bf3154e06040c1874518320ab49a992f30b723b5c51e84b321b2427c5e88e8115860f8c1cc8d8d197a0a3c14c8778954f0ab45539343033a0474849887902e254fc1b78c0508aa3ed48534c0587c63414147419da3d23d340ce8ebc97e70dcc84988e2954f1d1455383f705c252345e8d3631ff52a9e60c93531dae57a41ed930d1b3e50fca9f4a3d94965d5453144c5a78e027cba88db8893b1c843918aa6855b0ab41fa42b19a5e2e72156cbd12b9e1d1460c83fb059e042c9a990890b363b5c2dc8a3d07a60b9c15682b10d32131424e875d0c2a30149a18bf3102239546f54a3d8216306455c82fb07b64904118822b030606041cd8a3d03b200cc2488d46983311ac23884e497a334ec1fa4bab97560ee460c83cd17a12a4e54983b3184530661dc8c189daf12e42dc4a9f98422a7c1d68ab29a7734ec34b935307f616e425c89a902160bb42628121023a05eca694e81820a1f9a72aca7b173134ee3a28d9f07f63e7ca9f408181025be2697cb4107962d4a644d3011739303e9d387de980b2e545cd93032122170c9234bf39d023d025f5cbeb01ee03bc72a4beb9e6203c471f4ae997d62c224a7c0371a76253a565c16523052b0e6cf96cd1e3a0df255ccdf727511de6b4187368e8b4edc6078bf3144a0604ae393530b721ad426784d527aa12cc3a28db91a5e0fd460286db07f51d166078a2526a655dc53685b909664f5426a84cf0d6a166c5f987790e8929b612783d32a551d163a28ac315962ba42a69223259d1de6525859b144a571c0c086ad15721b6c1fd83f71a5e0f1c28587790e021c4c46894110f2223749178a6c9573292c3568a250af6166c0c08c890cf60fd41ac8d2f277e142c9cf86170e023b5c3b988d311a221943c8922f15824bec55c4bf38d2a0bcc88c8bf2a08b1c4437d9044a7af1154227840aa7ab135426793d4a5d31a3c97453d592324f0c3ae53d3840e0b1a9e1c6dd07f54efe11691f6975b0eec5d64c0f981e4ede91b9393899216e2996c3b114d5303e607932d05d64d4c9b586d50db615ecab1941904ae00b4a96532da6d64d4c9c987130a0e142c22a813b0b72135499683faa72716e426795e907f6424c95c5329858e0f6a608c7032651303e9db869505e62fce2dc939297cf30445f38bf305b2303a5fec71717fa1d0213bc69504ed4e4e2be82778ce209dc9c953b78d2a1ad49b595e92a5a04749dac50927571324a1f536dac2e354a9a1d3431fdd4d4e9a9936ca72b1c3c283538da0621e44710437586ee0dd2697d24f214e34bca07822d2d8a1cda68acd15249d4e2e26f84d901114de604295e6a6e7091c019536d9e9a40442e09016a6d731942bf427784ee37a29b1cff90b863d129afc11d2a594d5e38792b6a6a74d4c9ab535b8e12501a9abcf4f0b86404a9a9c5bd0b7e3d229a1cfeb0b863d0a99dcaf92cc62daa99cca5b14c2187452e47458e8a2b0a998cb75229e2c0a887c695221d3afe75f8e2b03363d3a996c36f01114cae13c93bb091619ea060c0c114394c8e16c8b3aa6331a4c33c8255093e137c83c5029a0525bf419040a181fe0282800c44508924002613c6b72d192f1e6139319178d4c3e347930ea6331c0c3478301261f09043cc530b8d6a130a983c001089211046cb4bcd867a2f343ab5303a0164f4c7d342f5953a0e0c1208aea85df0bbc17a8088a6032d4c1e68b16a5b3163496c437586ea0222639d5e9272e31ca819c3d52c59343e1508d0e9ae340cc6b852f7af2e2b7a974c68715f54b9e01496969b6736cc76948ab91560aba86fc68108fd3be61a38eaa85731a0486f8cb8855b0ab415c867a9adb3be47a88d6d1e354b96340954519714b3634f869d1731469e74f83cf161141c62f486c715ca59ba760d071053a0a8472947bb904a1eea75cceb31c3a063c789487790ee3a92460cec10ab61b1c75c864511821b1c0de91a6884f0ffc2208426a417482c75241d783ae37c2965c843084d3b062ae92251182156c22d84f90d8e4e9475c84e5264a161c50d8f511d822974529927d14c13e067c092c78f961f7cbea4eb98b2e2302007c895001e1f42711ceb90336388a882c7df0fc21f2c8ca94cb02853c8608a945c9c0f2cdc2d08b44918323042ad85e90d8e286cb3748c18d8e156c88288c090eb52f408e887507f123064608e070ab21b1c08293a321f2126423384b91e41381e703852f11831b1c4604e079c0e1574912512b8b7e2962703c6c71182156c29684ff1ed615742ac8e069adb35b473e4e0794b6381c89551058c8a4c8c9cc822f22094ad65308a6314a20b6452752b381de) (q (ReplayFast.packedGroup 6 0x2f9443785c6975728146208baaa4f70b0cb7394b290df21bc3818a049e771eb4a5d4c4186be3102572c1712efd22ce93d87b111652ace57281b515650a2ea26828a90df21bc3c887689e6719d47ea4f2984f20a3433d4ed18de6150a0a3c347028d14c629886fe9c8339047948ed11e7634947994e4781fe391a5d6c3b917592b960b18ae4a877021409e4e47896e50ea3fec1e11c8d18f6ae9863d0ff940aea418d229ecf01c4037837c9d533fa49cc837c9d3b3d9c74e83151d513e5e0e788b29dd70b0c08094fb253640aa733ce671f2e3baaa20d6e32c19397e02780491cbd50ee22784ec951f040c547848ca86f3aac786818f1c2141ae7888e8d1d61146ea5d88f88a27144c28d426b83be1a2c1354655a1a219548355435848257ea75dd01120263aec7128577031e3c52a18c59d2dd537ce2a68df2a83f188cb5790dd2531505630c960122a54a36387928ca823077c23d540b83b626b2a02c61925314fde0be84610b094fbe16892e490531a8441453eb8b1a4e9a21ed19b08794fa63838df2975b0ecc5d64fb38d5a444a5e9c3b907662f4a5dad3471df640e24c2c98507722ed27cbcfb31a4a3e5a77dc0cb2e0e03326edcefb031606846ed45e58c461792709c4c92af510f68bc843c97631c0cb57464987720eec5d844dd877e59a226bc4db0ad24fa426e84d712320fe43ae82e70c91373e6e78e12a7d31cb466d972a9fbb10347ee53dd8d7a0b226b0cd611ff54f4e7a18e1b03123c42126c24d27a54f6e7148fef034e3af231fce1d1ff606a475944298d7610a431e961484071cb431f820329810816102863f2ba54f3e381873ea79b05ac9e55035884640d29dfc70312f94ede14983c4a74f5c5c40193348ddb0ecc2c786eca6d7231c433838aa12f1cb484b536391a21e440f35343ae0220fa99dc8992bb9221e17f88868bcb4d6444c8d4e8687581c1a18df889e3179427888a6a6572264364530b8df61d62980d4291ef54bee3149320a5e711dc23a8c1b00654b4e7f58eed0a3a3fca0dfc683037d23a621188e8a573481c3b3868f15f5490631189b4a41b4ea4aaf83f8a4131c2443587910be25c7c3b651e98c323f2a8f3c70b25a5467634f8f60a31f1b0402150fd8d2a4caa376c6ed21f9460e38194012669458e32e87989ac33d147ef818d033e068c7898eb31c3a52f48fe42ef89aa1ad434a8d6105de4f3c45250dfa8be348a851c91907f5427e7588f43030e3c42848c779064940ae01490bf059135c61e68d71205528de51b8f349c7f088c8b14d739c3638fc7f7474b8e960fe2696d16f119632e2671cd2d19c6066c65442ef9ac20bbc26495d89ac31324a3a419da3d206747f74cfd9e223d0c8fa818d1d6213e47f74cc78ade15b451f409da46e1f9c063809d0b0927366b98cc71ac233f469289cc9d4f38747dd80f51d4d34960788d24a0ff42fc06d50678e260cec823c6fb0ead3c2e8a5955e9d4f3eec7778e711fa634947d0446f88de4602706cfd50b0531f67068ea7031e3c2a63dcb8918f631f2635c58f18d5143e83f850e9fab19ac338846b2bb534760468d1c93d33bcc7a48f151ff23f541a389e8a07b08641118f869e1f3c3c0768e42a02f0bcc452501584aa02a27f4c08500fa13b27f2c001081a3bf27d7c245279928361118a0c83a30744bf54f9fa61618dc9044f41811e02446da4f3fa3de1b6c36a95489e333bfc2e08f189e7302446284f318532479a793c50908aa4ae278ed2832146525a22cc4591da93956239802b2a1d35f608586dd1aa51d263a787490dfd308e069940b26a927a677989e91c492ef6a0c84e4931b0d1c0a04299876e463a13bc2b7013f027c13b8299207a2ef213bc277144a027c4c6901694e34adc019498d931a027c91b498d84ee027c14c898d1ca90e1e1c38a70931b15f4338866b2b8e1f9c4c68c22981f0924b2f4bb387a60b8492683f1298a0a3a13bc277013e15fa13bc09f04ee2a7e60c857c84ef05f404f829904ee303c2be8471177a48dcadb8bb3153e2e22607c713178f142c08e88bc977b39745c54bb3a87e4e5254fcbbd178e2ef499d427784ee15f254cc8d310ca235443e8a86898b46749aa409fa6d6445c2dc809f153e0a6452c8b7715f20eec7f48eeb0a3e12cc7f2438787720eec5d9409f870e16e49e3857b0532131452c8db9013e4a74403828f10f20fea04fc09f18462a6417080e0898b131452c4387a22e0a6454f859b0b720e1c88c8c0f253a0f1c5c58b3b170e2e0c38492a2981f16e488c84a11e3a3fa46be8eeb181e2e2c52c8b77164e2e1c39185170d02550a78eca5907722c9a1c3c17d053201d45c58a59070e2d3276bc70925fd303e7f48f3f02c63cfc7758e6701de303c0e04ecb8766437a54fca9f18c909de1798276953f2a7c14c8e5594b229acbe54e3f83463d0a6c6c58f16b934ee7ab83f0983f1244b904a99849244d41478dbf21b22a6460f4c5f87a60b1260fc50921260fea54cd43f20ce00c403f81f294e32a641db8a70978f2f1c62f4a9f8af6307c54f85b8984701f4178909b11c65b4a60fc0991a0a047447c4bbd983e0edc5de4c1f983e0ec45d94c058e160c043cc4bf384fa485a47ac10b11e92b960ac8ae497d70a2c5e8c105241a55ea572c1651d952ace5f58f311c7e3ce47678d251e4d2a9e82a833a91eb23d4713920c9543) (ReplayFast.packedGroup 6 0x22941e2409b80120fec1fc877f07ae1acc03d85b50b66117404d857513b628ee24b93ba813711748aa809b21fa2f424edc6d70dca276c51d807f22965a1a51dc45d086a5d7433d91f72e95276e28191928c3f08bc8fb409baa52223c2c1846b26f204f4016845d086a139c03f977080f700242da807b223e498430f80090b6616d403d911f27365c2c2bb86b32dc223e4973922504da4de436f8fe5211a51e404d461f801216cc2da807b223e5c2c2bb926107c2447c9cd939f1d6901ee1fd857b001201ec30f948907f21e041e2828723ea3ca230fc07b0aee00242da8fe921363daa03dc5770af6002435983c500f652245018f2884af11042238d908137558c12b407b80120fe43598577078a1a5479c941d023a0adc4d440098012026c03d911f1e1501ee03d8a73001109d625c926080f715dc04d8009223e4b1403d955f17ea4984abb810918da422425c8275078a3c5a13ad2e71d2a103478b8fe5211e4b141d383e115a23a1c9cf94251e3e2f9c2c68c7a8137002403d861f013609d248dc3b907662c7a257d1551c19026e88f92c5095e246c2c18c3528f61a54014809b03e60a4248dc101039201bc431911f04f30f1434a82790b0651ec24b8029004e4eec3d68ca683ab075448d486f93b621da3fac02903dd09d63fa82750c3e01ec6d747f584ea1fd41f947fd879a0ee458f47f5a6220f6a13ac61f00124b1403d83a707c20f1451d82750ffa161c0d9859b10de3ae213ac7f504ea44d481b8cd7a6f248923fac7f50b05187e004861f14e701ec080886311f3026447c461f8c3e15dc03d8f168c3f0f142bb807b1e2e00246368109223e4b145fa857b0aee57a403d859b0c3e16e4a4c840d14e61ac421b972494e70f841d392c514765694a0d81b3202e18645398be71e3e36025f3cec122da2f9a30fd5e92769002630f80090aee01ec7b5461f801215dc30f85b11a0a008466b952505960f1413b4cd780f6187c0048cd708e20fec14391f509723ca266bc4c91d01002603d86e50f16002430f807b07f60fe41438279051a47d490883da8013187c2d8807b0d8e1ad426484cf09761354259957b018e42b412c86950052000466b8f3b007a324c2b997db03e6054427a8dbb260e002230fc07b0c3e15dc7b5861f00f6026471793a308b623e2717c61f07f24dbc74095cf07b61adcb1b87f32da1187e03d86e50c3e306427284970b0514ee29d91728c3f01ec30f86e4901304147ea461f87f20fec1e28695050e452c13c861e8ffb1a5435b96e71b7a4a223f5c7c11f51002616e91db10121fac02780490012397c3fe8e2e9d4f0d1458342d78aba05ea03dc07b05ae5c2ca0e909b0af615dc08e82b7030a02941fd83c526f2443c6cf42d7988a0b5a4edc3db1d82469475342d787f60f1412c83f900f6276ca33944f146e088c1ed829b05ae201625d84e485af28dc6d882d7100a13943d984a101b2390c71dce3b031236d2a33c3fb078a01ec4ed869528ce5b6c35b928908ba555c1a096d0a8cf0f6c1fc407ba2965c2c84d811d00f51a465cd8b9d0e2e1a4203dc3fb010606141e2802903e601ea4edd29129123bec1fd8279051a276ca46946709ca4cfe2f48471267d519ea44929113b6523477d83fb051a09e41fc83db09ca4844a33966e93b7522477d929107f60a3413c828707f2523430fc3db2db61adc4ed861f2976607c89a93baa91b52248a5545980fe020ca2c4efba2963beaa44c11d1a093d4646083109e37041c63a4e2d9c5a3d440c48f1aa9030a041e2547fa17634445bf4d6d8e7a15346b653d3a57a1b926f2cde527a542ee85d8b64a8fb2bc45818aef05b22c02a3cc28f2d660a52a3bc1012d41342626a84c9018d335e66b8d1f030e34226decfaf285131f66de8c7ca8df2d9c5b29469968e0b6459a42bf857e0f6aa33ca1b1f4f2e6c5a08b9d05b22d4a476d24f004e23b2348cb9d162e2cb43488b529eb33d6459648edad9a031a00ec7e90b9a23b4229801c9d7b151c65a8542858b0b14b1849599ac23af477a8f4d1e563e9c0a9834d12b15186a4f8a6f11d9515e9ef84e89efb087c1138f7ca8ab0d347c84de59bca5b2c77f4de5831606846f2544f9e7a3c340c48e10a7b703d48ed4f939e7a3f440d28fd89d573f6475581a91c213e26b858f17a7b63e4c6e3c1ad0356371a747cf891e2e06640d58e8ea88f092494d4f939c3606a47584f899e223ac40c98fee9dd3559c1054edd9dba3e24774834b1f2547d6b3797f312fd46c68fa81911dfd082e10591b11bde069c74b544583163a3a751cf051d46063c7024f179d7a3c5c0c88fee996f32dc68f4ed9841e08440418ed89e573a9479a819f1f853ade7218eb71e553fc625a86c49fc31b7c35a84e69a1f3f0c73c8e291a1e3fea7b8cec11f763e1c1528e5a9e7315dc7b54f15a38e3e8271ac07d013937260c492469b5f2eb48354c51810e139a48dc91b041102b66d780ad04be314471a4daf9b5e3ce46e44d8190de3eea539c6951b0229cc48dc91b04213a1e77a8fa71fb23f0c6928e789c2f3b1c0c48dd69bc73c540c48e249bbb040c70b4dbd9b7a06540d38e869b7b36f40c88ddc9b8b378c0c881951b893b767c48347068a3b7270bca8f2bb536060ea961e828f1cf40a34c4b845a2b42620c1051b01228e2a085430e6a228a5f2cff11ee23f846258e1690df)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x153459c40e796762e241af8b2680773604622803b001207dc07393c11b020e1c1cf83a115261bdc37d830f04aa0be44e988630392151403792d100650e1e0fb8009181e166c1e381b320760e1c8358dc7130a2eb4355934a8077360462280e703ee00246c0911f2736303c896859b1d1e161c01d838720d63aec75c8649130a1534b3e403b8b7236041f384c903ee039c0048c0f1d1e161c9e092c503de00ec35a9345223e4e6c8968209257a1b1c2cd88cf07461bdc37d850d14de3b7c30b864b244a3dfc0a8906b1b8a192446e8ebb10ee112c9ed8d10919f07dc0738009181e360495e912d27824b14104911f27364d141c383e70b723a3c2c381ef007631f435a86c70b3619b426a88cf244a12cc71b815120d6192481e88dd1d7621dc688854b27b50e1e1c3906a9b0307dc0738de49af3055c0b28ece9ae73b346e881891d8935566aa871d0e462e7a6aacb430e2e2d12684cb07168a3ecc5774ad188b643a21c9c73d0719039e0fb8009077e039cbbc8393223e4b141f683eb03de2fd46228eb9286e21dc5038ad118f712ec0504ad1aef229b41048f5b1d823a9a1c9c0e7001207dc1c983e90dca493c187914b074a19b45684393874e00241df80e718f6161c0fb83f905d61b9402d84f913d215d46aa8d09072650626aad44f0b361c546a9c38d0e7a1b747164d0f97164e9c5b5438d96322e7c7d98b0081cf00241df86c703ee0f4c1c6838f07ba0f841ef8c7b194e016ca278a370446343c2dc80e71a121cd476c8d251dfe3d0475b4d259c2e38ec6928f0503123812687c1f709f2016c2ba903b0d6a19ec264944f0dae38b4259947f248e1cf46f14d098a061bfa653c1f70dc931ee0fb832497cf355464a8d23034e33420fbc1f70aee2f9cb858a0298a35d7436f4be7a8560ada0fbc57703ed2ebe1dd8afa975b0ee41dd8bae975704248444ac387720eec5764a93a58a44e41f941f783ee3e240fb89b594d635ca0fbc57703ed1a4639e901883ef07dc348911f2e1600241cb8c6d2abe49842338c1f0a1107de2bb8691223e5c2c00481f728121ccc379939b0a1507deabb80090d220fac1f683bf258a447cb8581f70d621ad42dc8c6d273e14243018bf50a8907de36392c52e1600241c88397211a07dc7558a071a1e25662c68d8c91db161c5968b8f15fe2d047ac82ff13c11a46004869107220e5c1df83a71e72016c84d909311da0fe247ecb89170e496c5c548ed810601f417d829b059e05440378085001206040c1857b0aee55dc9d48fe92112307c25085b50972287471b921b2bee0b3410388ed0b1a2e245c38c7b259a26d2476cf69200638a473c900b088223f2348c57b1e72424c0048391072e12bea0c83f8851b00a400f80270496329a138c44f147508b67d091c71ddd02964cc8d78801308b41468271014a3bec0048f1b1bc90a360528271045a5c2ca448577175a35ca052c22d00120bc414680a505e6452c06380271b3e04f2146c22d04e200241788c75014a3792141c4f9095e377a052c22d00120bc4179811d21365074a4485770af6061404282b7014a13b42778c1f2b6909c61e2828d001252041f682f304e216d4192859709c909c6004948107da0a3417983250506165c13882f105c213946a9933f1c5a286c348428d878a0024116828d023a06140528577283a0adc84d807d010a15eca4083df07d20a0c90684ed183e325a146c2f307890a2e8a595d8845b0024476828b045a0a341f6911f274a3a3a145c22d0012041c14688ed05e60a2a476c28d045a00241f68daf12b208b488f88ed001208b41f682e107de0a3463e83e71d722eac8354959801208b41f6828d05e636ba476c5b524c10a36004828d2ade08b4179827d0af60fbc88f91f504ea389a146c577001208b41f68f16845b08b4146851ba13e46c4a228e96851b08b413cc577033908b600483c5050201ee79c86e48013002403d9477045a424c8a588ec845b01ec004822d2d9a09e4145d14b019909e6004828b00f616d41be822d04f228ec704428b80120df4116807b04f20fdc70483db0aea4e941228695304a569213cc22d00f60a3413c851b207109e603d828d00120df4b668f67045a0a2c2ba849712b209e21bec085010e0df24acc45b26fa3f82404cc350ef1146e082849714e63cbc25c87ad0a350a2e8aa88090b0508b603d85770af6002411685b51d521accb6687e72a4a5bbc6388f29033908b603d8009045a15dc75494390b623e0c284422d80f615ec004822d07ee5b341ed87e72a4a1adc12296db0d260a2c148422d80f63414090809925ce15dc00483a707ba573c12c8d0926de312c7c585091922084c6b089590b1a01d203dc07b0b6a08b40048a9321264642549c00927a6002495e8f38845b01ec2da80092d9a08b48498171229631441be422d801201ecb6696a10b663e0c2da822d112e0f7475a86f30ffb452c286845509cd08b6b508f3881372a4c3fe8bd280f701ec004809b22962b0a04dc009257a01ec0048be7013605c48a583c507ee0f6c568837d010e08b4aab8eac97cf01ec00486950136452c568c1712d9a2b941be80871fc1026e372807b8012424c2bb807b07d63c5a03dc00921263ce2004c00900f6026c2da922522964de2539c49709c9026e04d807b0012276e2da919081cf03a4b8380e68137002435983fb0136) (ReplayFast.packedGroup 6 0x3c0466780ac895f24442dc92c5223e0024389833d22961434aaf9559275511be0058d0b00121c4c48887a08727565c37240a9ab2a4e749d7407ba6824a4a01dc703283d002e005803b2295002e01d800900f60ca4197800b077a0e341d380a907be421c00487132b2e0c9427c85750dfe0e4c2da8bbc87271c542ba85870b360e4ca2789e911fa2ae4174846f138a1922237c4e51afa4224250903b1ada51fa1c9c5870b360bac160944f13d20e4c71642c18da61b62054c03b001201ec19a8329065e002c1de838d074e1c4c1fc84dd0151065e85485728153565c00487132122161c27c85750dfe04e428082c1100a0fe42cd88fd2af613940548197207612e425980550e6e11bc12683da858312bc9e38bf10d8e0fe42cd8d5f2aae12ec91486d1087e0a6c1608edf1efe1eeca278a370c2a491407a81b71bdd1eee6878b88895f0024189957b0da2513c6d88a3717e2088c30a80591c5a43ec476449185ee4e2a216d1c5068e515204fc3471de900ee03d8009077a0ca4197800b0e2615dc2bd86ff0076027c2d985b50efe10b462684910a0d10b65de83f880770024389807b06520ef4acb857b25ce15dca449723065e002c1c683a70b3612bc21692e30b624e643dd820d07be042c01d93888f774b9c9cc820d1d0e163447e442d80f6002421687130af615dc00585b9189a307c28344af885a002caa984af0b7110b621685b109ca12be00483bd00f60ca408e857b065e002c3dd83df095d1eee38986ff0a5a57a42bb83f907b61adc4d488f90a0d10b603d959700120ef42bb94892e460cd4194832f074e0c4c2dc84a1085a0f7c6b089591c523f6477a8f4d1cf23de4a7687bb294110b6af48577291236c41fc80590b7204740048713062612e43f789a90a0e4ee44ac8e291fb24044216901880f70e3403d8c352b9e40e24bfcb4905b22dd247cc693287d23b66f18f488fdf42a4626442d806e2b2a005c673071a2f443398009077a002c03d832f2b2e1fbc46788ed05561e14399832509f223e4216944e91f32cec1c389e891db002403d87ef065e0fe2467c6730cda4d7a3f7c00b001201ec194871309bb1dfc37f44cb973615345be42bf968258ec5a941d58cda0752005c00b00121c4c26584dd065213e437f832f077a0e341d382be8efb469c74f8b56857f565c2bb87150b0e166c1fc89e9289e0afc1558649885a23b47d342bfa89e0fe438a85870b360bac6a9400b8012132c26e832f077a0f7c15f85772b2e28dc27c83db057a513c30a8d25001518560b08d788a0714bc56844dd899615dc37244cb864a00241de86730cda558c0c2811d1ed50e361e18008813f027c9c3877d2129027e90c952c8077042c25c89a71779002601d809f0dfa19dc004838d0746573c04f838d0996361cb3783b912fd132e337982305e65134452438d813e0e3401d8009099630d48aa44cb87225c44a9384dd2a490e361df8008813f140c04f8009099600ec30a86491df609241d186fb071a02149d246499df64a4412482f307460c3c92783fa8c2b132c01d84970a0600ec30a9347019a5764b6946158996002401d809f0a0609241d186f721ee140c04f800904920e8c2658575221e26b417986f70c2a0fec96287ee8c2b50f4b668c910ff9140e281809f2295140e01d8009077e55ea265c4cb013e40da265c03b013e132c004947514491376b6683f88997002401d83bf013e40dc5da41f7ab9e3a04124938e813f00ec04f84cb02ee5c2c47c409f8076002404f83d503ed027e01d8009013e07de8fe90932d9a54941df8278813f07dc00483910aee067484d941d010a01bc03e809f0b6213b20fbc03b001207dc26e926323f907de004803b072215dc28189ad05e607dc84283fa8a0755bcb69952483ef00241c8819c807700ec37e81f7001219dc1d183a507c20f666578d31031234620cbca37289e3494559800a807700ec0fb8009119e412c0cb92c507b244b495e864887b3065c622803b0012065c1f583ed074e07dc467977920964b142cd8eb9286e21dc7ac8503049e0f641d28d55061e4ac430a858711da0d1c6eb8ec7031e3a0a476cb4515de1a7c8894615a5e6160a281c2091eba0d14751419783ee0024467904b0076065c8968897073e1bdc37d830f2492493c69d442d885a0d1c1a28dcd1d860624764442d9ae60d2c6ff8f2503123c0a1c6c5032491065e01d8009074e07dc467904b0b361b94192819700b613e430a83e9289e27a47ac842d1eae37dc1c6813d22ea008456a8a1b1c5910b63728325049e0e9437b86fb249202142a984b900de021490690cd08590e366aa8d09071a0d7c39d89a11661185600481f70076233c19286e520960fe40b88ae5249e5b341be8e2d061e28544768a1b074a19cc75484b30c29233e0fb8009119e4b141f083e507ce4f0407381ef11ba2bbc5768b0106be384478681951fa1233e004803b03ee166c4678de4930b376c78348cf87aa35541e983c7074e0efc1ee944f032e3d64684838d06be1a046088b308c930fcc08382fa81cf07cc147403b80761acc0fb800928120f5437d873126660e9433680e7223e4b141f6864b0dbd039e004803b03ee0f641ea94090df60e94336873126661ccc3598ca701ce0fa457286de81cf016c0fb80092ef20844192944f09f227a40738387238a0d1c78a43879686)) (q (ReplayFast.packedGroup 6 0x156cb938753065a052c000840d30665fa48ee8ad6802f600c3d68171187245543d68171231a60cc6ab804d28e61be437a8755017e359c1f8814b0f4206542ba85e924ae1b1c36c82970cee1bf41d18001007a23dc1b9801727aa016c07f81c3093e095c8a48cb7248906563d094730df219dc33486f50eaa02fc149832f0cee1bf40ca4575800200f46bd8d0d0aea327c69c8d5b1a92111c12f804d0f551e86a3d802706e6493a196c6f90dea08cc1968e908ef301cc03684e68db3001468f80f5192918fe2f6823303e1095e12b80008aeb348c0b18d7a8ae71b64c07821d1a6d127e67b863e809f1de46a08d288093013c0248cc08783238451c41958ae60f120a5c7a1032a30dc0a542838f4230da0a5c1950aea052c14184f913690a0e0ca8575029613e41e086fd0506127c4c591be893f052c32643c19b463aba141c1950aea04140a594650505052e0ca857502e6156c1e087ef0272052c2ba819507821fbc19782750bd217ac3d0855b2e4e516c27a800109f2201422083350626103433a8669093e1ce437c91a1017e4db4363879d182e3d7cc0781a3193920166938ca30346364a3cec001007a1e74412836d1ab260448ed43c1832a15d4402941d18c20f04a4448058aea065427c8f4a8aeb15d45f3846f2ace280a3fec0bf0ead15d650187fd0aea338c647866f247a046c2f485eb032a1e842ad972708b61be433a86fd0dea39742618051159e03fc324880506ea2f32402c6f90cd21bd41e28919251251343ab45758aea1ff60ca87a108b630d49d28a3b0ade0bba3f7c4f928551eee11a8338832b1eec37c86f50eb21eb40ca837321250656c0187ad28e619dc37e86690fde065419783dd07d20e949db47efa2aa1eb40b886f90dea1d5424b810528ea24523ddc1090f421be437a96a10eb11e862b48593056d1de60b281631a411b66c078d588da728ac56e46498cea17b42f5818317b118fe694815919d518561438d8e8aeb15dc647457387ba0e92237d0df28be340c0c88cd087e3087410b8d32832b520c8158c95032a340a0fbc07300da13ba0cbc1211a0902b60cb86b3015a0414856914b0012002c35981f701321acc0c294890af60c2c5f5833e84a32dcc4bf8b36832f065c056800b0012094418395e322965c22128c251032e02b4179828a84a3002c1fb800908de002c05683f1032e0f6c2b983db117601fc9e386b72296032c0148251058e08341fd97ab0a3515ce2ba95a488df02b40cb85b922961ad408290ac87e3065c05683f105e61de21f8c00b0012065c6328e09015a4f1c2b983db07e24e44bd5820f08de40dc4ac45738d6e041481b90ac832f00243898197060e02b42b990a90aee0264a8685068ae716e435a81f6832f02b404c800b00121c4c2bb81852bd25224010830b032e3a12237d27b08dd065e2858d9502f2065a056c00b015a379229dcb89144e187451444dd93fa2c4a237c78d160e2c2458d82d9163102b62bb89b5001702b426e9291001602b400484dd066a11bc2f48645000210341e183ed09ff4774bfa8afa89bb002c0568009258a0f0c1f5910288df002c056866f0cd20fb488f92c518a10f661408c34871b19bc3348c710dbd0c9e03980712eb9061e6988ce7030e066c68c9711195d09d613a8d2102ae33aa13ac15502c233ba056c0ad00120f0c005966f159216346d38c3504db15dc1ec40ad815a09b4297800b00120f0c38982751012565c64742758df21bf42bb8e1e84db002c0048275015a0f0c000840d0cea07ec22d83270aee573c13682f929310c9e8aa880909f2323a13ac5b1015b002c37c80ad1d6a16e4005838d00120c9c13a438d98e24612193d42d07861bf42f6833d296e07c213ac00b0df202b475a811b00120f0c37e826d07d25fb417584c9067a55ec52080bf182a12ec62693071c6e514cb3e8cf284db002c05682078cde19a436f8c7107f102b605685b30012002c334866f07be1b7cbed845d00fe1fcc1de83c300021034103866f0cee12ec99440ad801619a433783df0dbe0024bed807f08ba0f0c000840d015a081ebec84e6815b16d42dc800b0cde00241ef86770fe612ec16397668017002c056911f18f502b623785b30012002c237871309ba002c962911f04da00241f0846f07da14ec056820704ea494a103c2c30e261cd49ee820704a2427437f830b086102b600583ed00120f841f5846f071a4b1429d8eeb058601741de8713062642a4460852d09fe0c241858327015a42fca96453b801600241f583ed077a0e3429d8c45258a002438985730f623764104453b84da002400583e107d611bc1f683bd071a1c4c18988632152230429684ff02020c9c64480ad0aee18fa136c46f00160f84aa5846f00160024389826d09bb05a429d426d80120e3400583bd07c20fb41f5826d258a12bc10784dd0c2915ce28585770ae621ba30ac0090e26042463a850b0aee30d443744dd986e002a136c46f071a002c00483bd07c20fb41f585b10e260c4c39a86b10dfe4014185832925621b1c912826d17a254b405644af80ba309a237c00b095e11bc62285b509b915ce8a5934689bb0024488871302121ff2257c4af097616e2257c00b188a002c00483e107da0fac23783bd071a1c4c25786fb064e3dbc8a5911f268e1374363955e89bb002418980ada86e3ae443b947d140e) (q (ReplayFast.packedGroup 6 0x17a448b890b121e013c38192a10e3218742a49400809f318c002832700ae014c2f48901122e242c487861d186500fe08d803f0b263c6c0c380bf024e00fc0278593000a052c27f816c830f046c1f6811b07d202fc093804f0b2600140b6d45304ea2e2205fc0bf0235049e27c803e823700fc2c98c45023600fc0278593000a19bc33486df1a6213e46d58dad1b421704564411b83f600142f48645040e046c1de80050cde274402786f90f0619dc01f86750b0a2b8c994411b800a00fc02786f92fb6020c37e86f52136587201fc16d029600fc08d83ef13aa0fb414b411b823619dc334814b052a05b40fa866f0cd21b7c093411b807e013c2c9814b02da0014000803d0df219bc37e86690dea1e0c28186df065a046c6d5917f19ce36b46578d750892115c56480f5031e05742d0859f1a32304c6ab804d0f3e451c3db87d129da22546658cc91a0105b601f8593000a4b14bed403f82da052c01f82570f5a0a0c4ea8296807f05b4bf686fd05260cf40c3804f007e19241e2418782da095c179818685270fa40b642759b5634c42e08da084af00145e787ac83870014569414b820a052a0cac005302505b62c9866f0cd21bd40b681950dbe049c0fa90f71c31065600285e90c8a31c49e1416d82da164c0e197cf0a0505b600285e90c8a081c1e3804f2fb608d403f866f0df21e0c08d8587029619dc33482932f9e5fd412b414b809e0272093cdad000a000420686fd0bd2477419f81951851013e027838d18ee164c002800902960fbc0b6812704ea3c6ca45438d809e052c2c983ef02da1bf478d833a84eb31dc000840d23ba2a6a0a5c14b009e0f6427c816d024e09d41c6982709f20e342f6934f000a17a4838945315c22e6c98898151522355c0fe8aac84eb052c093804f07b205b4a3983f128e60014000840d20e20bcc13a43f1986a127a0a5c16d0aee052a1ecc04f02da049c37e83d907e20cec4ea8d4b093d0fc602787ad0507042c14143d98b261bd461a82f321ed05b602783ed009e164c002800b024e05b41f484f92fda0e360028001081a514c8ee8ada82db15dc0b6428388b62f2a0b6c127009e0f6437c818705ee0bac3d689ef02da564c51c4127817e013e093804f02de11ba12bc0050bd22bec53c8a750e0646b2027c04f024e19dc33481fb07f651cc1488c3507e107ee00285e90c8a0e341fd404f8b26049c14180050016140c1c68ced09f25f6c4e887c30ae6013c03f80831a9a095c10385770bd630d436c863f2b2e001428182072fb601fc0fd86d3027228ca369c4bb29e118fe000803d078a04f41e98a4b004e03848a48cb68bd719dc33483c30526125ca2c4283800a002c14141278f5a049c2ebc17708df164c91242838bd2191428141f58dfa17b414181f4824f175c09385030aee11ba2ebc1270f5a00142f4845f0aeb530c1fd4127824e164c002800b0a07001433786690dbe51aa093c0050f5a117cbae82350dfa36742c98c930bd219142818675040e15dc0938575078a30d41e99593202915d62c986770cd20a4c6bb8a3a89ff51cc14b4187800a061ca3542838c7e0cea0a5cd311b0e062c68c403fafda1bf41f4833d09fd001601f8283000901261d8899c807f1bd437c8759007e01bc010800502960fac1b98a3511de04f40ca403f800a3214c018005021200fc22d8918807f00140ba8109122a475a00bc06f1225001600280490bda00fc37e801706724d3c33b8add2cbe609a00bc01700de008409e804918ee00fc00b80050296346a00bc0170ade012437c86f5007e1d5c00b845f0da50a5e14b849e807f012411b801702f20d64167800502961be433786770dfa17a437a810b08b660cc01f8ccd07c60e74166893111e6510c4dc890e893f00046c38dad195e3a846a241959b0e339c18d8d44809300141fd8373002e05e40248001081a065477e8105000a19a437c8677146a0a446f38a03032b00141fd80050cee19a40248497052a005c3a9819484eb477456c404984ea001424f86f90dea01243ab94730cd219dc14883f118c2455224fca0304eb012400b86f90dea1d5c22d86690cde1b7c00286770bae43e414a81958c7e0fc2024c00519b2005a002c0170002103437c8195000a1eac0b980491dfa042c05f82812342379a024c005210e005c0ca8001081a1be433486f50aea116c05f810b192e46143ab4005832a1be437a849f002e156c3a987ab009211e42f485eb2e4e33b42b98d991a62000401e8005298e05846ba40498f5633b400b81730ea615d42f485eb0ab65c9c000936d0d8e190c66680491b3211040ca87a10db215cc00b87390cea17ac37a91550afa3cdca5a831304ea1e723d5c19514051e86a3a82ee893f1d5c50194bd22a90bbe46d9154832b005c27c86f90dea06543fe82ee87830a1c61a42ef8cde0f04177923c8783046c37c86f5032a1d5c00b85d7093e190c2ad845b0cde19d433b86fd0fe60bbc2b78ccd1f3e0b1c72e92c913990bbe0ca86f90dea1d5c00b85d7093e190c2ad845b029615dc2b78ccd05de4b241e042ef986a0bbc51d449f8df21bd43ab80170bd25f7c11a849e8aeb15a400b44ff8cee1bf41e283df0749127e0a587390df21bf437a917f19ce35d4bf9916a865b0cb41f8c6770cd20a4c000840d09fd070e33786f521ee125c61a9087114906562f485eb002e) (ReplayFast.packedGroup 6 0x2ed61ea8931176a0ecc4704bb587ae0b3c496892329be0a9c4a94bb3a216499c515497fa19e474c98f482f905e25fa03dc07b11291a26344800b0b092eb61df95ac8e1b0edc3864ae98d1e2accace826695cb0fd41fd83c723d52b8e02991c295c34974b0945158a4a14547794517a012145c7784add8fde053a56dc31125d9230e35b8695202e21bc47b847111851a0e34195f895b31a749204ad78e061c5cb1c4ad594da47bc47c40e9879e1c8cb1f40a3a53e028c07446518ca2184c8314ad3a2b22e52568c72f0f552b26397855b12f21bf42a2832900b52b063878d16957b16ac8778a470b262f1a474c61911d125463d8895095671a3c3b34aa984964dca040c4df01012a6e0ac810f27052a4e381940295230fd440383fa951f2ba474d8b5694f3539c30b4a7590de47bc8be4649840e134427184e10c92428a520c53f2a82480c2a1498f8c322db44c78a1a94731a8c9f740a3814619ea51ac723149d28ce774851a945329745288a5714aa294c5278a4b0bc61a9c121868d08c640844404a2794ba293c52f8a6120e6292a50fc3d52395286691992f92172505c50c84e92e7e5b344fd4a199bee0df44fd4649856a1922509d6b529ba0aec94a923307aa49a42f484391381281e39288e88bd357a42f44a0385e660022b2c12123c649742b24a0181fe48fa4fdd27307f500762e689df04760072162c3bd07ed000600082c4851b000414646d180021b42160c001058127a60008c40919f000446740ad800202b24eac0012c4914c6000853093a3000454749cd800237724e2c001279926ae0008f3e8657000419549a980025ce247ac00111e9269e0008bd093470004887499d800254b24c2c0011b8525fe00093ca92f70004b17493380024662492c001212909fe000827e92270004492491180024aaa050c0010141243e0009648920b00045544901800242b247ec0012e1d23ee00090aa91f30004b1848f7800258da473c0012ac5236e000908e917700049e248b580024842455c001211921be00095a4904f000488c4817800256ca282c0010a092026000940e897b000425e42af80020aba402c0012165200e00093868647000419147fd800250623f9c001264d1fbe00093c88f8700049e347ad80024c32246c00109191eae00088268f43000445d479d800243623a4c00121511d1e00088b48dff00044d4467b800219ea37ec0010dfd1be6340838a8deb565ca304205840a127a36cc36f06e20102369c0ab036913361b78371099919de59b82ff164519d658b9111168119be5cd971716e10ae634f82b88cd31c4c598464987c61d7231fc3b307762f022f6cb4b05b22ce22f5c3cf167117a623a85848bb30ef44d844ff877613fa2b9c243047e2bc22b8d0e714a914ee1758a3c8a07200c4b644ff87662bc227ad1711aba1ab458a449f827605ea22bcb39079e2c3a1a1c7032d5e2314432869d0c460d0c4e5438d8e320e32218c2d1130910be000817124f21d22215d10114950fc685780fd800203f445543d98e462ce21c6c69d2ce50da65bf90e716e50cf6bc2928b16a1033639a961908624d72014c0cd2bb201fc014432d844a4942193cb31173e0d7c5a24029a9c2032c06682c3005241fa177cb5507962d0a15bc7170e422dfa03cc47122460c3403c429780024c12149c6f726150a0e14295d884eb00043a78924803b00744ef426d875a301212bc4c91e3909361249318824f0bfc09342079c6215c2102c9931345075615581d483f702ac78741f5877e2eca01fc157007d074607b874683871af412641b5877e303a0cac6bd0409063e13781d0815f0a6c05741878e52205a0b6c3071979052e28e842a824f0f3c84c411b9f923a6205fd2131c11029637d842e809f162483240478d1e24ca01fc21906d100162c988e68003013c0008177024e4892000c03f000a17a4093811b00aa015c19380011a5660d44bd8a288003046c00285e902da000448589170c3a243a000c11b00aa00141938001081a00fc09382b723521444023816d0bd214ec0a58efd120a11e427a80bf00ae06940da800b0149052e036805700aa007c00085e90296031c2c584811932328c2fc890e82db046c02984f5000a0c9c02b8055007e00042068cff1b2e05540b684791dfa24144cc416d82360014093803f056e46a42888047017e166c193806d003e00040638cab0386120447d4047800a0c9c02b930700a613d402a8047007e000401e8cfb1aa2364c6d2815504360ffc2fc92cb0f1d046e01f8001081a046c77e8195007e280a08dc03f024e046c0c78a03000a000433a8195030e3254240816d035a07d46914187807e049c08d818f1406065400081870b7e070c0b68481195d070e00281a50346327c0058ca8830f049c01f8005000219d40c381c30902069464f81f5801615f20c7c18f1b59065601f82ee831f0014027803f1406049c6268195207e5a1a0c3c005171217a4633861d18d105b655e80051581052e00285e9140227ec30e89f6824f013c2e88675007e15f208dc03f1b4d013e15b803f807e01bc027806d0bb2046a027c03f0b26013c05f411b807e318c002832700ae015402985e91b423404bf48f8f1b3102fe002832700ae015402986f90bd249ac8d489ab143e284c50b8a190c3a4d84c1a404f809e00fc00f947b04d9013e01f8587000a)))) (q (q (ReplayFast.packedGroup 6 0x23840778fc306de06e404487e1020a16248ca951b1c1508ee02f81a3149a0584040817904763a94a5e904914b215a41b789050e2a0d647db8fc30ec215245308743115e40742ab8a57023a23840d985d1099a30bc45e85711432298a11dc1a300be020452c8a4d0ba23f140ad812902c2017c0d18fc30e2608ecbd48ee3157604b429387c11f7e1f8417a8e5b096e44ea11dc5111576497c771408181023b8c7e18fc10b86058c02f8161034606cc4708a590bbe55dc72d80ef03761f843f291950f8204b47528171297a21e47b193371f8e24540828e0b11ba2f0a040cfc31f82170c02f8161034606cc526871314b2244c2ef405f82c2068c7e1831321263a940ad823b1f82170c02f87e10fc61f048cf93851dc6014c0b597a90a2225e4284854f0896110c7e38fbf1b060204537423b8476114e07980ef08a6382a11dc77f0a22058418990931d4a056c01c81a303721f7c3f287cb112a3b8c2998fbf0ab61e04109823b15163f1a3c0cc9102c11dfe0b081790626424c752815b03465ea4771877f07ba3edc18d8f6304661e040778ccd1cb51dfe0b081790626424c7528fbb0efe473c1a68f870fea03ac22d8a148feb3a940ad81a30f0306e4332c6650fc11dfe75281a321d519963e0938482c306cc4fd81b3034648740b083fb074e0f1c0be8a5106020e148b788cb240e296a133c63714bd058690e83c71f6205f40d181b313f60fec1d38161149a294452783c3060a0e14524882d0d1e09043cc87f90e0609a413390b5043e450a0d1cfc303663cac0d2818d03463edc78488751c15158607980ef1c16512472d455f8976173c22a80a08abb111c2218fbd1f7e101c9bd40e381d612ec071455382aa056c7718525ab2e3a92229c7c31cb510ee78495671f8510de082849312010a36a3d8c35274a28ec34a828c87534a4c7d483131f6e420c14387f4861307242ea857e85eb16fc95942f19c5637bc2e08e2485971a8c311932b26b10b065a181fd16310ab60e381c5011108162b0872f040a314c3ae84e109c62462102c5a70b26158432086430bbe2fd43af41dd8e56006475a402b869a208ca5c4019859607741f183df07ae0f541f382cf078e157c00c929500560b04178820513be0ab2178d295059e5624156cf3105e9081694a82cf1eae37dc0a6843b040a34d44d982ad1e620c441538b16858300642af8bb507ce0bcc9f889b30ad6159c518402b80324a542af83d707aa1c4c01582c10e661fcc47d830b06120bc417683a902923af21d4c7130aba04eca2043099bee17a421b42c18056006494a855f059607745da83d707ce0b3c9f889b3062215ac2b38b17172a28c415383b115fd08166fb85528057006494a82cb03ba0f5c1ea82cf078e0bccac482f509fe199200cc02b2b060f5c1ef83e306122544015877f176a2ecc179855f07aa0f9c16083a9015a0814624813b0031081638983df07c60f9c1028a2b24ca28a21d4c2f707c60f7c1f38a0f040a0102184c02b0efe2ed41f18781059607741e382f317662fe40048a4d14b62924b7b8a60855b0c145bd8b9715fa2cac394835f0e0e2e941d48ee51ad23f344158525114d00ae3bf87810abe07741658305176a0f8c1ef83d707aa0b3c1e388071426273458b8b7d16e2090c357872900560ab47ac89b910362e540fc95f10c2e114cabe42ad965a2dc4357870f0eb20eb44bf82a703f2464c53c8b948057273458b8243060a0b3c4a88bf9144e483c93392ed0f5608e4518830b06122bfc1d882a7172a185ca738e45005613e40c282ac944f2e6c5c38703171e1a1cbb68a5e939b0c44b948a2717f22734389926509c9273600489cc9483394c1a58e38944f2fe42a94a138f02589a4e8c3b30cc9201e3bf87810abe201a4e6c68114961b3c526480797f23fa2332c3b114910bd618282f522de232c33282a7172e5f4457e466596325f44575457396220a9c5c2455f8ae616d42af46398b0e289a2b9c3d7100e5ad4857455f939a2702165c3e307ce15cc165958921962d0431c866513be0c42165c573252a2ed41f183df07aa0f9c16589d114261cccb268b3b07ce26cc2af8c7294272cec4d983111682283e270856b14550b2e2b983e307be0f9c16589d18d7e5ad42388a9109862736085844f14250b2e2dd8573252a0b2c4e687332b063fa452049cd8b7618341f18b4321022ce42ce8b36859716ec2b982cb0ae64a5416795832ca6589c5a085870d362d0c74992a48e032cdc01d8b3e85970b2c91b96c68ae70f8c2d585b30b6a15cc5a083110cca2cec5a18b39166e235c59e46658c1a1d722b9c77f176a0f8c5d985ab07ce02b452741dd87aa077459944098eb21d74380866483bb0f8c1ea81dd08122d4c4ef872b0ae518e62d589b30ac20c422b9c3112e5110265da81dd07c61cac5d942c18e621accaf88617081218e421a8e59058107761ea8b550ae62d4439889cd05ee0be417986b307c60f7c1eb81dd12a257c430b8a0f027639120eecb1f1e6207722b9c9cd05e60f8c1ef83d707aa0f9c5aa8b090ae607f43548ae50ffe4344ad38b4e939b0f8c1ef83d707aa0f9c1e382cf16aa2c245a987030d0227345a889d1113a226c4438791163e5e0c3b2858712a22ef40ce8a50977b565c8ea81a514a12546115895093a30b3c58486810d461b324e6d33b26b10a0e4e689d10505) (q (ReplayFast.packedGroup 6 0x444a168ee31846034c25087db0f5e40dca6893bb1c1504460718fc30b7e3f140268fc10346022c72d80910aa6144429787d91dc5038e0268fc109f20202045c081009a3f040be800708b647bc0b584f90b01020687a8ea4809b045c2b081b91d4a02047848111009a3f0c2e19494809b020478480e3022e065c02681a90abe3d0413a8a60809b020478481b91d4a044402680e3032e3ef4223815f0a224fe421b8ee30116024428f8e5b08e63efa026c04d231106e608b81b91e1215dc02f41b9800e08ec08b8561009a065c2a98007087211340dc8e0a889b51ec1468027287510e6071819714c201340d9864c87830a3c8ec41b9836606e43f0919526ce096446e922d07f5038e0038197022e29642e1854d1f86038c752856121ea1132071c197000e29642e181170aa6565c77183c11e421f2c3ef90b51c16038c0dc43c1889a3f0a026c197022e001c02683c11c1603cc21c823b14b2565c530854d1dc61164790844c88b3154c56244399d4a065c08b800714b2170c7e18439276611362bb8f0888730f0470580f3032e154ca7e43c1832e001c52c85c31f8606a41e0828d08ba3ee452d40e381de396c04b80e2809b10e40408f0904ea1f0c02644399c160204784808f04eb001c0cb8a590b863f0c08b85490e1e10e452b85cd0e5e277c13a842f0a1a15142478a6e88731c3c0038f09022e152428884371d4a565c771851f1f7e12cc4548529232110de0cb81112a3e4eca040c1170a9215dc0404197822e06cc0d181970aee28da0cbc1a3022e152400381971e1238540c58fb7001651ec146802708ba52fc3ae41978aee068a08bc1b31f8a045c288851d1dc650b421b8e8924165ea44fd8196886f3f142e0800714b1045e7e285c10a92154c0038b77022e3efc2a08443087221842a780f301de21747058e5b108606a49b78fbd094202f208bcfc50b82001c20c8a59000e3f142e08b770a92154c6b281a308723b8c21b87e9171214042a18fbd0e2a1ccc39a844717162e142a78d8b10be004c08b81191076104444987050de110de0d181b3086d10e60d181b32b2e10de7448341aace482a05ac47907fa02d2194c3290df90b8e3e087e122b507960e786088353001c0bfcf8b28721ad421b416b897602820a8c1690297001c91240d7851e36fc7d740078b26052c9f0800702a2035c0a68ee28297001c0a880d723c63b8a003c59302963cd43a180071f8216ec0a58f350b26068c0bf81931cb605f40b5419381de1314959417f8b26001c7e085d11f8a05f40a58f350346035c77185bb02d6396c04892b3094a1f7c7df87d726fe04340bf416b8ba203fc8f9414b800e3f0406b8ee302964e5c784414b8296164c0be93e0800f035c77180070a4904ce22e8ed4800f15242c98fc301ae3b8c2dd8129000e05ac0998f350bbe3cac2b0855d292646e408883408267001c2c98fc30a92035c77180530b7617548138fc7089604cc28894a524be3c22099c0d727f23b8a026c0911cb5001e2c98fc3009a55d4784800701ae54cc7714007809a3ec42c981290072152406b8ee30b763cd42ef8f2b05c615842ae8133000e06ec8d787e306ca5e92026c1290a92164c2dd87c10fc2013479a85df1e5615840dd404d9f6206a470585bb0f922134ab88fc70f8a1fb406b8ee302d204040c9845d17ea3b5410982351f0e3d8c02683191b6e4d447de8259092656020c9cfb10352382c06b8ee30b263f0c2dd87c9109a21643df87d700c6153c2888c7f1e12064c08885931f8616ec2c8847929c243fc72d41a98b761f2442695710f821f8442c87c50fda1ebc0d4806301e603b42a78f351cb614442ea8e551f8a14647df41a99f8e11742c98fc30352035c77185bb03763cd40b4810917ea54cc76a82351e123e1c7b1859118f20c640f2848104c645b21a0c511230d052e06b93451dc5035e0a5859301ad0c261988340810f021c109843507fa436a0b0c4a126a9052e2dd85d50bba176c7e28fc11f86056428e814b1f7a111c0ff8f091b16004ca57847909025404705414b8baa3f142ee8fc10a3a176c7e1814b1d4a527478485331c1606a454d414b82c2101c2ea813f0296310ca8787352281052e084816f0bb6396c1848161021205bc2268213080e015c22a85db1f8617747e085d51f8a0474b8585331c1600dc076814b08963f1c9dc904d08b21804473803317d214140ec86050cf2470421c4533892654020b0c5d51f8a17747e0851d02b216ec7df84431e5a396c6c5854f094a004cc06885c81af3cd43bf85d101ae3f047de85a70ec1035e01e877f1e6a05540d1804b1f8616ec2e88fc1088e035c72d80ef136e06ec43091af1d4a1f843f1851f042605848cf8fbf1c1646cc02b844f020a017c8538f091f620d84a5340d78efe17447e08f350b7655dc25d8f090a66035c70585110a3e51c47df88a9089e1af425f94e10f5a52ca3bfcf350bbe017c2e8857e8ec33f0c2e1805f1e120bd47df84430a3e035a3a1c05f1e1114ce7e181630b86068c07981bb0fc205847de87c10fbe1f2caba8ea52b2e3b8c08a91bb296214447df82f589664a0a11dcfc30b86068c52c4161888e536202fc1a31f86058402f8081047616fc7e294b52aee3b8c72d80ef05ea424c75284cd821e53fa17ac0811f8608ec2df8fc5296a3b8c0aa95771cb6116c0b081790346) (ReplayFast.packedGroup 6 0x61c27a40fb8ede252439780fb101232ec43783db05e60dccba440fb964e03ec4d68ad1298a277a07dca5907721a545a682f323ca2e14461871f162227746b8916f0b36232cb5d923716b9022e0408b871712022c9918b4c81172e0c59d8b8914b2022c588911111aa23448b387912b4e4a845c2895901c71ac440b408b94b2022c1dc80e281172e243829207118a203c96d8b2706be0bfca05831c8103296457c8081169a022c5c483bb0e062acc462880f170602445888b3b083e038e96d8b2681232be452c83bb0e060244559408b970e2e0c52c808b00ea2be41dd8081169a27fc463887d01f6038c5bb40fb8e5e156c3f48ad11012048c5709715164d038e57c8a590776022c03a89ff117e40743878081169a439c5b59237204a384c5ae80e3052e20240e98937164d038e52c808b00ea2be41dd89ff11921f7438488bf203a439c5b5902502fa48dc5ae80b7036204a40d781b301022d3438788c710fa03ec347872d170a44341e380e305d61d2cc0540fb95f21a3c52c83bb01162c4403a80910ed5038e384868f128a17d459381db01670ef418391be812322fc80e91111675022e5c18a5915f20eec0408b4d0ede481c463887d109e1fe40458b27077a0c1c1b992db06722b4458881db272608fc8168b5c81171a3c52c83bb03be4c8430c85cd27262d744ac80b70c65020657c8a59075e2e0c90388bf20ae5a7459d4075a46e256202fcb3b00ea55ac5c5405982d2565c0a4830b067501361f98fb514ed00fe0c691ba80571bcc2834023a1a604ba00bc06d003e00fc063802b004639ac00b8e43034a125c73c4017802e399402a8e5300a638e41f783e5000e39c41618ec1130d008e01580171cca0fac0118e428057005c732802b1cd60fac02f8e42805701bc010802b027a23bc0268e328057005c73280551ca6014c71c831311e60d3473883e307ca001c72180f702aa00ac2668e3280570c4c037807300e201b401f833304b2005c73280571cea0154729833100561f3c725402380aa394c011803f002e399430a8e4b042a014c71c8021297e38cc0a9806f00e601c403683330502001c00f80c708f2015c73a80f7033e39e424d89991ce500fe01f8e431b6a01bc0108059027a38cc0cd88ef00be39ac026c31b0099017e00b8e6500aa394c0298e3907ba0fa473881d1000d01666da803f03f6390c00b8e6500a638e41898059065e38cc087819b29fd016600b8e6506e60c4c0298e39007e390c0aa8db503f601547298e6b034223cc48b834d069e39c41f18007042e0984472828f03b60cc44858e3313364e048db403f9b6a005c7328055004200fc719924f06620cbc7258e6b04c60fbc1f2800705860a3c7608966807f005c732805507d60fbc1f28e6b000e0b0c0d38ec111d5005e00b80591c66014c71c803f00aa29048ab81571ca60864861405980b200fc02a8053148238e40ab80571cea01b400f80c7005611e402f87d3107e0514009840f2a1a39ca02fc01700aa014c5208e53043238e40ab94a880b3005c02a80531482394c10c8e3900ae39d4037806d00b236d401b802b00be5cb407a800707da39ac47981ad016639e442389be80bf00dc00b805500a6290472982191c72055c02c81fb295500ae22084431ce613f473b401780de00840118071062600ac72581ef002e0a1c73583170a71005e0388313004600ac72581ef007e01540298a411ca6086471c815700ae39d46da8037002e38cc8ab83170fa239ac13d800701ea2a2ca258e7c80570c4c015403f80de008401f83130a7200fc1898319009b17fc72540178626005a01fc05500a6290471c80571cea149c73d851f1cee1444729806f0ba231244e38739007e207c3e0883b252638cc27e84f91ce639e4479844107fe162c207402b80de008429e4007809a3cd4003802b188a3a92015c04d1e6a001c02f8fc102a23b8c0408fb70116382c0d38a590782024418983171f625a8483b83e501d603ec72d808d00563e1c0e78c4b285102460948a4d157641142a68a60811702047db804d1e6a001c962805f02a23b8c08094771f620fcc045834b1f0e3e5c04882090eba0f4c1eb92b50356064421d4091809a3cd400394771f62054477180811f6e022c1a58f87062e0fcc0808129012222cc19b82bd149a535c0c88f088123013479a800728ee3ec40a88ee300be02047db808b06963e1c1f989910f6242f430383d307ae0af43ac92b5035606447e18f09091a5402045c10f02821fac3e64081809a3cd40a88ee3021e001c96283eb07c23ec47dd9165131a1f4c3e688250f82240c7b1808100fa0ea40268f35000e0fac1f0815122ca017c7e08ee3021e3ec47dd898d0fa620944818f630252447c70580911cb6028425d84b701163f142a088770a3a295a048c04d1e6a0544771810f1f623eec4c687d10f720234076802b13763e1c14d87b08117013479a800707d605441f09165223e017c7e08ee3014255dc25b8fc50a82147459c4081809a052c79a405f809a3cd40bb814a809b0204784804d1f82017c9cb8ee280bf01347e0809109f23a9402f8e0b01e6022c069c66522b50246040874280bf0204784805f0102559c784408b81023c240268fc1034613e41a0408188a6001c07181a314b201347e0845b009a3f04040817d01c613f47de81a31f86022c72d8091000e))) (q (ReplayFast.packedGroup 6 0x6ac037806d00e201cc4b1892d042a0b76470858f229624d210ac8e100a2085448e83bb269222fc80e8613222224c45368922842b0854491911111a21e44950894c857b19e434441ab83560b7415e88e100de01b40e480ac83570b744709201078e06ac6a1892300be24b44988243060a288c4a642dd8b560af6a0b88e1057a134488d83c72b1224e44ad893103561c0c49184db0dda24d215ed7bb15c65624a6f805700a2250402f895312b6153464689c112710aa683c86e4854715e43fe42978c325a3a143c69f17dd0a0602b805500a609ee7708fa30a3e3e9213ac59f2e362b4a130c67f2e79091e02b805320265eb4806423b8a2a145a10ac24505ca1adc40a41fba54227da0fac05700a62a820f7c06f00da01c4039896283ab188c07241d380ae4a848058a17141628ba0e8c957099224d20e0c55715c506e68888a4a83571acca6f805100e20bac1eb92528353488c3b541a58b6648dc37a87e883474e7c2848a6f0a7d067e3938df4832f04949028184830f4c543b4415b8d521c9c0fe94cf25c210643ff963482a31c9c35483c904860c148838883111240c43c88797103a21ec71082a9219e0d44078822305ba46ac9aa414988ce05220a5c697048e19ea0a4c6970cf505161d9931514fd050612083b11a5a0e0a08bc3b1139104461dd8a38820316ac2bf40e78d4212aa06cc68d0d5616242d0922f118e22fc4278855203a4144255911d0ee61ed415186e92cd502ce8cd93a10ea902562a08ed12dca141a048c6c31ac5022e4ea899c80ef156c188405f967600542cd807714b2017c5c4800901162e2c16c9671169a235418392db22ce2c449ac83cf170a50342dc84710d7602443ce8b5d12b24efa048c07715f20b445fd8b828117296400a805f00122e2459d807701162d3495692db10122be458887310bca2e12045c05f01162c44360809114b20054004871316762e2438e859b00ee1a0438183b30ece231c462887d10ca4a2c2da8b8516d61cc40df8b5d0b2e2a1c5c1409196760c1400a8a5900be2e2403b86c70d021c0c1d9927f02fa276a045cb3b060a296402f8b8900ee0f243408703076601d68ae876680bf2cec00a80770d0201d4836805f16222d343678b2725da16cc1884075967600542cd807714b22e2c34f87230ee623443c88075169a0ecc9038b8280eb2cec5c5872314b201dc34f80150b361dcc4688791139e2c9c46a916725b654e40598b1106561cb45c295991705017e39580770d0229644a483d51a7e2c9c02f88830f2249d42c3895926ea0c4452187aa80bf0f548ba8b8527c61afc5b5906d1622005444085b316ed005603b8a59002a2d341d9805f16222cec56f916f119601d465c405f94b200545a683b300ee017c57c808b17161a7cb4d8b3a811701dc52c906d255e0f5c9d68b8916761ccc5c2807506862dda02fc09107862e0c384805f07ae022a02fcb830e12296400a8b4d0766017c03b409194b200545a683b300ee2c9c385809107ae017a048cb270e16296400a8b4d076601dc59d805f20da26f49d68b8903f249b45c2408b85c2091452c8015169a0ecc03b805f0b5a465c3e1828e802b00541df808b16220f4c96d82e10b5a509c3e181f5258a039a045c08b17162cec52c911111a21e4403a92a11705022e00a8b3b077e01dc52c83d5224e4bf49d68b1117122e140fe80751395005603b8a5915f20eec00a8b8b07aa4bf49d68b89170a01d434e924113960b3c16881f9231e2c4200acaf901162e2400a8b11012a0244593409580ee0b4411f8a59077602cc0ed847d15d21fdc3708b3b203a0f3c86b409180ee567c5c14015a46e296457c8b5d12b255ec03b8a5925b62c9c4e788c7109e438c05b88c90fba219c462870b07a60a6c34f83bb0d02251c4a18949196605f459d89ed03621c8c17f81b302b627ac094812b280e07043ef87e10f6620c406c85a50a2213c488b80152a86148c6d940158cc2197c2f380950029022e03b869f14b22be41dd837f0d022524381952115ae1d9c1e38075118e2314464884f10ce21943ee809116224b6c593923716ba02dc871957b195a32cc0be89ed0362056c4f581c10fbe1fc441883d10b4a0bfc28993e880ef02045c58b8714b201dc0808b4d01162c44836800b2465040635993e3282e0ef40044077970e02045c58b3b14b201dc57c83bb0d66252407d8b1101162d341ea93e3282e44f4999954b25aa002405681d5223e549c76e8c8b1b9e02dc5ae40fba0da5b849198009015a0dc4912408b81022e2c59d8a5900ee2be41dd829b15be45bc465808b0c3203ec167801922ea15ca07dc08117162e1c52c807715f20eec35996ef12b227fc5c1408b970e2cec52c807715f20eec56f916f119620b443e8b830e122764aff8959081a5f6203bcb8701022e2c3598a590d2a0bcc36f8b3b0c32561c5a68077060a1e0c75a9069078e2c4404580fb105a0ecc54e40fb8c32296443e916713c62e1431b8009015a2e0c91281752b7a04ecb10408b94b20e9c0058adf23ca20b4b608b8480ef02045c58b870e622e14359869505e61b7c30c8b3b14b22d341d988c300ee2c42040cb870102022c34a80fb16ee04044138b6b05e6479459d8b85118627e45884101969a29641d980fb0d2a0bcc8f288c316220f341218b850d4a2ddc59d8adf03fa20b48b7916711b2) (q (ReplayFast.packedGroup 6 0x126e52a86f30e561ccc3988a6114ae29742118a5b26722794807854d087a125e2c9805e859b1cac53087030e66295c2cd815b8b565c1402f4151a52a29740a8815b14ae0b34395870f219602cc8978a54859b056c0a89295092e0b3499c901a892f125c52f84c914a61a34530929514ba056c52b872520be485402f85870a9a4ce4549449794c2056c52b8151252a297418886232026406c2a6805f20be0b3652b8a5d14aa4e84897415ba52a056a0a8d29502a2295c0adcc0b246a594c0d2863882a34a5424b8a5f0d66562488d8a61078e48cc1669417149629441218a5d149e07f43818511246e28a4250847102b614840a84497892e017c28883111366164c7d58101157a291c28583d5252e5c2a24bc6c7252a167452a9233219618e490a42cd949e0bfc1828a4d25f22942136c5ab00bd03f607e82cc832f090c1364017802e065a249c017141d0ab600b82ac809b005c0264491802e1922246c017155111f600b86d888e7005c6d44467802e124222cc017200d114e00b863c889b005c26b443b802e331a21cc0172d5510de00b8a708863005c68a40c1802e03021bac01706e909de00b82768833005c9c542df802e0b7a1e0c0171c910ebe00b8e84806b005c01a43ab802e46021d4c0171439081e00b82068723005c7184383802e336a1a7c01712c90d0600b89ee8667005c4ca432f802e2452195c017198905b600b816c85bb005c65942c3802e2ac2154c01715090a7e00b8ca48503005c6454247802e321a10ac017185507ee00b8c248083005c02041f7802e2fa20fac01717b107be00b8aa283a7005c54041d1802e45320e0c017148906ae00b8a3e8293005c518409d802e28b2044c0171455020600b8a2480e7005c5104071802e429a019c017006501be00b808880db005c48c4055877a015202bd2010016446a02ac0550d661a4c36f845d1a7e0f548ba94c308ba0c1c19c82350c95015600c911b002e0be402a837109210156183833b07ea175463a40518e061a043b288c710ce008634e86230d91007e34085b50576432cb5a9215252a2ce488b8b430b0e2cfc381972f0eca5eb446391670719005e00f80570b56007c02b85a700da248c00b805500a23b04010406d802e015402882c3059e015c00f85ab0b4e008202bc01f002e0204036805700a201cc03789231836052482d945680df01b4039801f010201bc82f84e880df01bc04e801f002e0154028859527be1e34167802080df23842c7923712690086037807100da01cc4b189410e420084340801f050e417c5fb414980de01c40368073013a258c4a0872100421a0400b805700aa014460d82c320b60b3c5fb828681c74fd4913409d803e005c040806d00e65374b3f84e8803f007c010c08112ad007e040806d00e613b404e80e3002e238403780550042007c0288071030a258c49882dd0d021a7c1d9847f25ca5e2c49140e380ae01444e0409d810201b403984ed00ae01444e0806d00e60204276809d074e0204470806f00da01440388073077e255c02f8963123a1a7c2c6811125ca248c1678090813b0204036807309da25d44708053002e0204037806d00ae00840288071027a4a7494b92db05f655b468583f680a728cc0ce40178102005c0fb92370102255c00b806f00e201b4039805700a213b4470809d1382258c010801f030a0e6c0fb83c70b3612e4ba2814911a224743c897991299005e037807100da01cc4708021013a007c0c283d512c624b4391808112ae1a7c1c88017078e1a04a0988d511a623442c9887d10ce21943c886cd139e0b3c493894d0e261934543895a802f0274037806d00ae008400f805100a607240c285d50bba0f9c1e98541124625040038017053e0a0204ec09d00de01b40e4809d00ae014c2ea85dd0bb615044a082dd03e90276071809d124e24c447083ab0102255c1e3806f00da01c403982dd0e161a0440c892307ae258cb9d892c813b038c49888e103560f0c1d982dd11c2379404e8fee83572384036801f20f21b94470806d003e41e419281ab074e015c029858709f207042a0894121de02044ab806f00da015c028807100e6017c27681f71a7a5ef44b141c18102173c8a581f683572384036801f20f23792071c08111c201bc0368021003e01c44ab83d31246038c09e95e3077a41e448e82fb0861038e470806d003e038c1df82a881c7238444b8e09013b125ca3a4081813a02040d5806f00da015c029807100e6177426885d50a8225044b18bf7048d02764ba80818102038c04e85870afa0204071809d08d60742071c05700a21ad423884c2813b0704071809d03de08544708021003e061449c81d312b64e9c1dd81b51239074e0409060838307bc5fb80e301020702071c06d00e6020491b84e6813b0204036809c810308542bb808109a2169c19580e300ae282449c89412f7e254a071c8e10042085400f81850b3607bc49c82b712b61aac38193a70ee60eec468891d0f2225b40fd80e303a50cae04084db03a10c7639b880883a323842c78934810306ac47080ad010216342c789f3099225ac2dc408191c202b40f7831d0102015c504859b03561b1c4a981d10e3e1a942dc84eb0a9225a2040c1ef0d8e020218ec479042a07bc02b88e1015a28242cd8021003e06143bc8953104e1c7c35292a9123907be0d581ee842b) (ReplayFast.packedGroup 6 0x407453096710b3602ec52b859f0ae211c490f805e81770154531815b14be005c45f901d14c213ec1e396710b361c5c1668a5d0d3e029c524868f118a468c46388670e6a0b445258a4f256a02ec1278a4d17420bfc1af81f906aa04fc2a142d1859a29742cd805514c6056c52f80a71492005c463886705a2353c30c932514aa168454b805f2442294a166c05514c6056c52f8017117e40744629109059a2984381928b149d0b3618a872f00aa298c0ad8a5f002e22fc80e9109078e029c52488c710fa0b3452880bb149a37f452d41bf837e294218aca57002e015453188bf203a45642cf805f20be15c2166c05514c6056c52f869f014e29240dfcfdb149d056e02a8a6302b6292c00b88bf203a06fa12dc59f20be017a0dcc6370e5a25c20adca4f00aa298c0ad80a70d6e269c5248017117e415c80e87232b1e21cc3b98a51078e1aac12792db05d629b452a913309764c020adc15b14ba005c45f901d00aa298c2cd81b914aa1aac2d085a300be295c1028a610e2e1dd41e392b5049b29b450082dc8373015453181bd09a2295c2cf805e82b701540ad8a63002e22fc80e805f22b2167c52b85a114aa133c26a847314c206e412792b4837301545318017117e407488483c705d6231c8b3913303f2598452d415b85d6178c0538a490d1e005c45f901d118e213c02a8a6309b6294c8ac9109000e166c1e384d114aa2994231823d04b6121c8bd858723de15f2053c017117e407402a8a63149e06e4527805514c6005c45f901d049a29441e5941314be1a5495a815b048a029c1028a5709a25b52126c017117e407402a8a63077e293c8888a4b01af0f4c96d82e10b5a1f0c06b415b80aa298c00b88bf203a056c125ca4b037f4444527415b80aa298c00b88bf203a293c88a887314be0f1c53a40a780be015453185a1116a295203bc2490e2641f406f87fb2846040c11b80710ace499200bc01700be01dc52985b714b501de0ad9236802f296c00b8a5f02b6015453185e10d0e487c33584610cf219c403b8a610e2e481c1d3824b14920ec45288ad5147a408c52540778722418200bc05514c61b1c0ad8a5b2542161c91b905f21de487cadb8a5314aa19c40538017049a29741668a570b46439c03b88d514c21cb40df42cda81a12b2126d05f14aa487c23086c700aa298c30d8bdb049a295c38984ac84af1cb41c1972a849b0154531905f14aa337c52b85570a16565c04a41d3ab6e15fc2be86fd014e005a0adc59b00aa296c0ad8a5f03a6017c2db92072542294c2c3914b04ae0b3435888ab256a0d3c209824c859b298452d86870e1201545318a5d0e3e456446a88d310fa219499c92550e7e56f42f88549062a103452682678e26141a12bd3930e5e099c2e641d394b6056c52f859b00aa298c2c982570e1e081426d856914ae294c294849d09a2138c2708a5d14aa074c23188e311d226ba12bc05514b6056c52f86870bc2166c5318a61240e0e9c26d8a530b52169c52a8a572e2e1aac23188d510d2459c11e976b14ba1ac41258a49076e0ec48508a4d2e9e2942125c69513d2597a0adc59b0e12015453196af240e0e9c03b8a610b0e1a7c387815b149a0eb45288a4f0e461dcc46a916704960c3c37d802514a648bc02f85692e56493c471424ba49a1bf4525872d2b322972012d14b0306009400b415b8b360154531869f02b6235451a877282b7166c38496af00ee29841b9870f0b0e21f40ad90970ad229747ee850682b7219c43e859b0e125abc90383a700ee2984387868700be16dc529914b02fa293c0ad824b06721bf40ed872d2b7a186c52e424b80aa298c82989d1114222ec525415b80aa29542dc95f902a3394456840778b0e01545318717121a59c452680758e262a6202ac1510b6a04940ad825714be015452882cd149a01d41d383b1149211ac22e86d12296165ca9482810496233c1d74075859a2934527805514a20c1403b8a610e06130c52b81250c32295403a8a5d27421a9c2118df91fce23141e18ab3149101d6527805514a20c1403b8a610e061cc48ba9069078e296c525868700e90b3602a8a51149e01dc53084c314ae049430c8a552b1a22dc4589167130222b41e3917514b90156527825714be1acc03b8a610986295c0ad81250c322954a0480552b0e1cc45268a4914ba0d7c1db903484af293c092861914aa130c52b8257113a43444568a5d0d721cc403b8a610e061a0444d87910ece0e9cb5785870e3621943a083590622056cac68a4d20d21c4c7b292b72b46185a12bca55280a049203bc2570b0e1c3c395815b024a452c0fd8a5f00ee5ca421788e283f71acc3498eb503f625ea12bc4c314ae056c092861914aa296c95088c722ce219c456929914ba247c52f415b82a2294c0ad825684cf1c3c4ef842f12f1056e0a882cd024a18640ad8a610e1e099c2a497290b56017c21785890a1a103453e8a5a84cf054452a815b14c204942cd826d0d1a18642c497c710e2099c52e412582a2166c24d812514a6130c52b815b14c21c3c984875500be1524940870914b5056e2cd870302b5130e2d98150824b054409282578b66295a092c49b02a2144412b8a610e1e1d5418887ab2296297c09286b324021a4c37f42578a22296c52a84c300be11ac2a688d70b2e279452f8a5d0d665bbc26c962311ea095a261c5ab02a1))))) (q (q (q (ReplayFast.packedGroup 6 0xf60478fe300623fac22380f91dda3c4401e8ff303fe004c0b785bb244900c62ab8030811f13f428080f9007a00fe81f8094807b342c0094031988a004e017801500623fac0b984fd1fc60414009844908823fd42958fe6802700c47f58173005e3d0c082845b00de084c27e8fe3007a00540ac80f91dda0554025879f00d21edc420801308f20ffc2078fe707fa5332009c0311fd63d0c22d801502b200bc00994e11d024eec73581611e2100c67a1801300623f8c2808fef0b86017a018cf43002a056401780311f6e040c01f808f1fa205c41978ff50442086c7b983091f35023e017821f04323dcc7cd827d214900c67a180f7007e088c0188fd0807f00bc00980f91dda3d0c0aa804b1b6e1f4402f85c31fde559c788828d022a113ca588fe68063089410e82171ee63e6c198810d249d00be0178de5014d00be0178577002900be7a180131fde26d4017801509fa3f8c7a18fef1c3612044da80f91dda00c47888115011e4dc43d440319e8603cc07c8eed02aa55dc73590b72a35004e00a85930026386c4da85d11fde3d0c04b85bb0b3603e477681551fd600c4abb8f11007e5454288851f09023f9c046c2f51fc500c607c8eed1e8605546c28e6b1afe02340dd87df0fc21ecc8ca80d52a3602e423186af090608fc3d18857094e110c28f886080273fbc7a180970b76005407c8eed02aa17447f58031007e3c4404c8e812a1a11e47f194af088e004c6c54031802a17447f581051fde3d0c04b80f91dda055402585110a3e3f9c17a84b3089e3f8c21a803d088e00c41fe91790e261c3c0c68f111d02424c84d847909b63f4404190db0c9e07cc7be418d9e86025c2dd80f91dda0554025818d125246bca5387e30426467c038855506c23f42017cfeb0b86296200acf431fe608e400a82730aae3d0c13980f91dda055413f81f7005e0474a8794e71e2233f473584a1032507de139827f09f213f47f1856702e604f4adb950f29ce39ac250828503ee33f405342859fde386c4da91e084ff09cc27c8fef09fa3f8c2b38f43012e05cc7f980f91dda3f9c293803f1e2250741428e811a8e07de04c81f704fd0a167f780f91dda3d0c0aa8e1b136a279c240910484ff0414262806e84e726cc00a40ef81e609fc70d409781ee03cc07782731f6e386c73584c7012d03e6acb80f904f3014c053427381ee03cc0778fb71c3639aca7094710916126415742398b7e17047f784f91fd5080625b8fe683c70a3474640f981f204244e940f983c603e42ed96dc81f303e40b485d52449078ea998f10839b3f4410f82391ee503e607c80a682b303cc0778e1b289239aa07cd59704f2146a01bc1590a3e3f8c7fa8445006e012c07c8fb703c623fca1988391082210c21380bd0bee17e431384a11f36073403441e380963fd47f1851f02b203e47db8549088a00dc0f1884310ba1544b2886310f1e03cc1f78f4283c703e47db8445006e109c05e85f70bf2187431084a11f364cbc0e6d48f01da39aa07cc445006e03d4112879b0f1e4cbc41d884311fe187421340c99d6216ec2ed8f172945025e99e8259012e03e40648273050a3dcc25e9471056a0a6c17282b31fea33d45e48f9b1fc63f9c0e681e30f4e080213fc0f701de3edc73594e129661a5c2458273097a0abca3842399fa2086411182271f363edc7fa835304fe0c2c09c833a839f110c2238fe7080e3f8a086cff50c0e073c4c8822f021a1fbc77683230dfa3d4c9be86090bee3fac11c8fe68647181c19144c586de59dc19c43ff87fe110420744c38a6a1fca04ec231013908e6a5893b10a3e109a0e8c23903a112e6387891313bd127643d8a4a89371c3c01286fc88e718dc2e644598e5a18dc907441785be091434b91d10522030c0f6806e863315a439692f5082d04b690f807321dd019614184b914e50036025821f06323e5409680650f8a00346834417ae5615a42c9837b100a238a209c3730ad25cac84b8599208a1d74821802b0276585c11a81d0875f0b94122966486932cc40ef8b02809319fc3b688c5101e231c3fc887d0602077c1208ce913c2012497d975b064218ac31683491f390d5656e92c92b2e4e7a1a1c30f0df907ee38781fb229503ee8368b5501f659141d792330b6a0d5462d40fb875e068cb228c3d155e163c1eb9233001645d407d8b51068631720d1c7030a9a068a1d7d22b16950216a1692c9029e0534284802f010a105a1c1c8530c8d0d56381854d1692068e2ce928082cf155c9ef85a720be43bc2c980950346059c8f14315a6c65c6a0fac18303e90b4658f82d916390b364018d048497117480b41bf87620904574415b88b25f5a09fc3bb1565044e38387172f41029e00b88bf203a0154531824b027e186405d8549059a297402a8a6302b6297c0538a49002e22fc82b88c510ca203c46f86bd149e1c8cac78a5125b6293438583b705fe4fa453081952c2a296c315862d03be257c386832102263ddc2b780eb196904fe02a8a6302b6297c34f80a714921a3c9fa801681770154531815b14be1a7c0538a49002e231c433887d017618646a78a5b14964c8452692db037d02ee02a8a63002e22fc80e824b014e292400b88bf20ae2314407805514c6293cac78a5125b6293417f80bb06b21c3452d40bb859a297405d872d0e1e1d6a05dc05514c6056c52f8017117e) (q (ReplayFast.packedGroup 6 0x12e031804b04cd018e1f783ed0e26041c2b389090ba6027482181d28097071402584550291014e0298a05045901861a58fa080a70ecc61f404b820e07140e883ed07de0f9c025850109fa014c1568d6f060e565c0318061268e549c8a5406387da0f9c1568d6f020e07148c583ef0eba41547e98ff91dde3e847ff91c70e7a2ab2029c107038a07441f7804b09fa1d7428083ed007a0f9c6fb841500a6410c19c88091d6a018c829800f00cb4cb44084063a68e01863ae80130c7e241c0d68fd90d224042029c3ed07ce063c94b80a709fe004a025c3ed07de0cdc71e8dec807b00f402580a6807b07140d58567007a0b8417582e707da041c1f783e70b5e1b04b9991752086164c16190750d32063c07e404b8b2607140d5856707ce0fb401e95c305c20fbc02980390c7e012c03081ad0332018c0329527120d01968a5971c80c7159c389810703a2141a030c3e707da00f4ae182eb05c200dc34f80530c7e07140d5856707de0b3c7ec90110e761cf49b24053838a06ac2b3810707de5cac3ae81d10055012ec15982c807b0b841f680391e6244b4a93970b014e164c78b403987da003a01bc3b307762efa018c91b014d008e30c8a888037155c04a400f801e004c0778f428027003c01b8013003639ac07680f11c363edc01185d5006205fc284403185061b540324023801e006c73580f11f6e03b470d8063006e3fac07c8eed00263ac408781531fe64b4c03587d5109a008c7f78c3504fa0fbc8fd807a804716f42a7401b8f86003c70d80f51f6e018c01b8feb002603e47768eb1021e008c96980c907de3f440308153223e26ac05083e71c8e3f7ca6e8541028e2e045be919d0035008e25d85d5223e0282007c0311cd6019c2dd80371fd603e477680131d62043c0a9800f00463f9c01c8ff325a617042de806b1e863fbc3e687d10faa042413887c1109a01ec70d808f0aa22ee41b296a11fa100e607c8eed00263ac4087815300723d0c029803c8073019c2dd800f00463f9c22780371fd603e477680131d62043c0a9804b02122eac273869308f200e4288854b250610d445484bf1fc60ff4358808721b6103c33d806f108205d43e48fd10262088c113831323f63edc7fa826f17d900e607c8eed00263ac487880670b76008c7f38bab021200dc7f580f91dda004c758810f02a6012c04680392d423f4411182271f6e1b747fa4023801e00c473580670b7600dc7f580f91dda004c758810f02a6012c221851f13123fcc01c80b50212025c7f1802319ae11e49d780a910760c4c42f80090e721542011c0371fd603e4776851f0886004c758810f02a6057c9de802308f218c4b438ff4816b004c75880f91dda014c878400f806203e401b8feb1dda02e47f3851f094239ac0098eb1016a003a01cc039265e1ce405d40b9894200c473580670b7600dc7f580f91dda004c758810f089e12cc7f992d30b7a01ac7f787d10f7253b41468e1a816b019c01b8feb00263ac407c8eed0a960234878403180ce16ec01b8feb006210fc2218201014100c601b8feb00ce00c47f980ff0b823d0c07c92d31dda004c758810f02a600e402580b5094212dc7f380b9017a3f8c04b878f0f9601aa05cc03701f200c49698feb1dda004c758810f10961f5403540b580263ac407c8eed2a624dbc7888e8d21e1025e22a8096811f03e477680131d62043c0a9808d025d00c6033808f00623f9a04bc213039a05d40374031806e3fac07c8eed0b7612ec9b7816b1c361154018408f80ce004c75880f91dda023c878808f098216ec01b8feb01f23bb40098eb1021e054c28894911fc604bc3e2883d01fe113ca8780b509cd023e00980532aee1754227808e80cf03e404b8067006e4b4c05c8013092e067205cc5d500bd025e03380371fd603e477680131d62043c6c5808d806e3fac00984470896073c7f18ff517c245842478f1680cf02e401b8feb01f23bb40098eb1021e054c025851125a6147c7f3812f0f8a019c6db808c80cf03e477680131d62043c0a9812f0f92213401b8feb0a3e3f9c0338555012e3d0c61683611fa20fbc06a409781f23bb400989b71d6100de07c8eed00263ac408780370b76034c7a18097292600dc06980130b26067206ac007042e089410e8f9b1fea07947b940d38bba00da05dc039290e451c00487c52a0d00de05d8f43006e004c0778f1121ea3ac205dc45b006e023c0098eb101f23bb40bb810921e601b47e8845b021205dc0378037011e03e477680131d62043c879873901763e6c5ee834b23f653bc11a8ff481771ce47e8806f00263ac41148fd71ee5023e78880131d62078c74740378026023c01b85110173004c75880f921e23bb201bc013006e023e61b8052806f00dc6368f4301de03e4776801301a63ac201ec2e3025d00de01b85d7006e2964ab38e1b1fe603e477680131d62043c0a9803d011e3f9c2ce812f0f7e1ecca768e6b0b2e357a047cf4301f23bb40098f811d6100f67a180f91dda004c758810f0a4e4b1ca2e40379fe603e47768fef006e3f9c2938a590b1200f201bcfef002600dc8958f42806f116c0bb939b021201bc3878c552276143c25a820308a606546f8403188ba00da009c01302de48940098d0b006203e42ee859325a63fbc05d858f007b48dc5ad4031802605bc0478031007a5c2c389846f0a0d) (ReplayFast.packedGroup 6 0x16ac2da95830f56017c17e809723e202f45848b4716a22d245a58383110102f605e8b6116162d7c5ac872703fa090c56f86870f2502f634680bd0dc21c245c68b1325ee2db205ec68d262619644288243162a2c343238b0e8173027c05c8959014d02e6387809f0ad239b424840b58e562c1c59a8b33167a090c05a858904d902d6384868d0cb20bf43d5407b816a1acc6a18013074e19341fd8f31114a01ec082832e816b1cac1bd910a813f1cac0fd401383ba004a04ec6f7208d025e37b81d6811b0f2c701407b86e6224201bc0370e8901ce383830280d71c1482c406780e607d2032c4691745018e359901680c30fcc00683f480b30a3c5f2405381ea283201ec48d0551009e343920880270be417b8013002b15b42b7806e8027004c36e875c80270be4036864106f60dcc1f183e900260bdc179800d00820d042678455004e128c65f85b91e620052013c4a3197e1bec849839e80270be44ef806d0c821732006c3e700c245d41f68013001a00f408383ef223e4b140298aab004e509c95f809d00ca292c10692dd155a2a541db8a6905e62d048a881d480a7018401e83ed07de0f9c02992c1013a0194004405380a6041c01e8c7500c20fb41f783e700b20cdc19d898b0df63c5c2bb878680b30fb4009800d00cd014e030803d07ce041c0e48c7507da004c0069333004e019c1f683e700c24ccc8ba8013001a0fbc19b833b0df6014c75a827d1682183c7498dc4804f018401e83e707de041c0e4816918ea0fb4009800d004e0164553808c80c3018403283ed07ce509c031807b0026003401e83ef00d60b8482590c72e1628f4046cfd3011a0c5c759406b80c2019403183ed002600340358063001a2a52035c3b714d10186031807b07da004c006803d07de0f9c0358061012d026e59983b115dd025e189801312a20234047ca8f16660f34583408d820e3f4c7778fa102ae08641b3881f0f82362463a8eb280d7018c1f68013001a0162033cb1d075a2cca031c3ed0026003401e810707de0f9c63a808d00a60b84031806b00ce025a046c107007a31d41f68013001a0fbc1f389b1011a0b8404b808f0772307204bcfd31d660c5c58e408f87723032046c3ef020e00f463a83ed13622b0c009406587da0fbc1f39427253a0c1cbf5833880c30b8455283b114d1016655283ad1529014e1d983bb176d012e77b8ffc80733fec04f8fd8801b00340b7803d262d00b6216822c804f08ac1f783e722ea41bc7f682e11e61003602983ed07de0f9c013802d0bb2509c01c80131fa647b4777822d0556431c159806107420b847388f752a4e387403595c501da003201cd533011d00b601682eb007a041c0e4804b00721ce4afb4039805a0b841f68039012e021a01cc04b007a447c01682e105d60f9c8a89175007218fc02c404b820e00f4431802d05c20b9c01383ed07de0f9c3ae80b5009501660328ab48097485c722808c805b009c1f783e71fa60fb4007802700a60fb41f783e7005a016418b8b1e805b014c18b815d004e0f9c04d80bd00961ec48638f75005a072c10f92b11dde02e43e287c70fda20940f0836d04b20b648da404b862e05747d0804b043254cc78989550f8e20941b682d9166102f68ba906f009658b49a240b98766362204dc02707da0fbc1f3805992a20164025409787da0fbc83383332089009e1f6810707de0f9c04b809b0172003c05e95332562009c09180e1073e3e447868e6507020a9458440bd87ce0fbc1f68097013602e405e409da5861cac04e8d16817b515477340b9a18e41bca1391750ef9026e1f6800f05c20b9c1f683ef1c8a0b8404b805307de026c18d8f6d00c255fc7c8802d069a4ac4773409d86661d5a04dc2e107da0fbc1f3809d0ede026c5769427225a55fca938f6d04c6384204ec3ed05c22cc495f8f30812f014c1f683ef07ce0d1c04b82e100720c5c04e80b90bb2509c896957f2a4e2bb476d82631bad02e61f783ed012e00f405c923320da41a437d833b0177002405340b987de0fb40298039062e026c04b82e705c2391204ed533268a0164896922b01372c7c1e58b30812f014c04b83170071025e1a2834707da0fbc1f380970bb2509c60690c716624ccca998ee0812f0fb41f783e701360f2474f9175160a41bc04b409b87da0fbc1f38b1f12a2025e02c91c480a7014c03dc03d020e274a030c7b105c250a2029c3e71d663a0c1f78ef880970184777403d838a07bc1f3804b00f65c2c1f681c5027a047c1cf803d012e00b4104805b055a159c1f7923b013a004c053809b00a602d67e98ff90e7a3ffa04ec3e722ea0fbc91d83e7009601ecb8583ed038a04f408f839f020e00f401380e1012e00b410480131e62029c17980b5184101ee04b82ad0ace027455e807a816b286c0728bd280f7025c15680b5082a02741f6804b007a0f9c2c98013014e3c5ca80807a816b025c1568567086502a637b850c813b025c1f683e7055a159c04e409787da012c0e283e705da025cb85813d023e0e7c043409785da0fb4025810707ce021c0548909012e549c65840a987ce0fb402582ed010e0276083859322520e74a2380979e2e029a046c08d165d023e1cf830f256101ee04d807a811b3a7472740879e62003a03dcf1303223aca035ce1d034e3aca033cbf3066d012e2c9804a80c72a3c8d383b31665))) (q (ReplayFast.packedGroup 6 0x29c1d9800f0786054c5cf869f16aa2c04177804682bb029c18986c7095a273c45f901d02a62e7c82f836882a716ac2c98153157a291c877850b0bbe4be4b85415b84fa33720acc02d168100fe0ac85570b26169c01f41598d8e164c9ef903f27c24fcc8f14109821201ba07dc0fb161105563899602827316ac09c41538aae0c4209ccbc721dd038e34080e2826b05e43a99176825b1c4c1944105837a2cfa061d23305765ad42f48acf2f1a270205fc685163220a45b940978b3e2dfa04ac9fd16a101fe1e1800e80e315a49ca405995f60eec95c4053860e014c19d8279001a0f940ad90b080a70c1c029836f098a025419c85d503d204b2029c05302de0104912405380a6016423e89b30b26010403083fb010204d436a86db0dfd016604b8307224201c403f80530b7209dc14f857928f606d40538501017e0b141fd904f06621b44061805901c206847a740c39cba2374581409789aa13442678095027601ba04ac307258a131203fc30707aa561496f80611ade3ed433c837100de4f5c1a7407181860254183807f074601c44d6965f03da041420c87e6812b0c1c029809700e201fc0a9810909c6041426a810b074650344fd92db23c603c404a82790b0e0cc446e813915f62c0457791bd15f9054e038830700fe0e8c8f1805302a60dbc26289b11a16489423784d10129054e038830700fe0e8c8f1871300a601bc22a844f0a8215dc283407f80e20c1c33c82550492094c03f810b02a601bc0f893d706720cfc01983e3023a4b7a03fc3070ce619b4038807f02aa056408483e500de1eecbeb4159860e1c4c8ff87350ce619b40aa80970aea5f5a0aac45d0dbd01fe038807f008248941fb4139962a2c1c58c84dd163501fe038807f2722072423e8060820f03d416d407180a60dc42ec816f07f601c40534097820e0ddc4d8816f012d041e1b9810700a60cac3ae41078212025a029c45b060e014c19d8179067e08cc037810904f1014e22d86c7060e1c4c189817302ba056427c815f00de10640208ccd01d604240828c4d09fa04e43a484c30a6250340b083a32b6e4b6c92c806703b2514419880a71efe38dc6f08deb12b23bd44a78e412002041c0aa8e672956014c1a58e0082c319e412a82530755057e183874d098905760a9834082b31d3404b4153846e35aa054c72f0b9a1c3c568855b14de10bc0544147968218a459e4131817a2d0a097c58d014d048eb4a81218b1e029a08fc00b014d045646288d3251d043e072875c821b0f1c03041079c8239847e78e0f1f1a3eb40d08d1c81f30ee400740f7a24a4a9a079c0a7005f01c417b808b01e600bc0068f6a81e70be417995d920f211b401780712ade004c0068581092602b205fc07105ee0034179802f017e022e0b9834080e300bc17982f705f2004c0068071015a1b6c26d84e12af61b54020808b087203cc09a80f705ee00340098071015a00bc02082f30db6136cabd86d5011603cc09a83bd133a0c92045c00d017e223c1f4817b024215ec04540f787ea1bfc6ef40f3801a004c03880ad005e138417c843905ee010436a84db05e655ec36d813701e61bfc492899d072e0182079c00d1bbe0f041ef9779078901c6017800d0bbe4d4c02f402f85d603dc2bc80f3005e0034179820b0db61b544ea807081ef03cc017800d0dc903ce179956f051501c636a80f90ff900be006801301ee03cc1798ac300e230d4017808707be0b72079c07105d60bcc2c9805f09f230d4ab080f30276119a07fc019223503ce006801301ee0bcc17888ed1bca42ec78c83e91b9101c62c9805f023a0bdc17c86db0daa239c079807108aa113c2bc87fd08160eac1a792e681e7003427c86db0daa047407983f501fb15e404540f3801a004c07b86db0daa03cc1cd899c81f33d544ce40f78b2602b2079c2a326a503c605680a681df004c1fc40edaf722e72072c4e309c201b2015c0e50ad2161c26d84e309c20dd4387850b02e220142189239005503962b4858709b60814b95923b273e00ac3208643285a260c07280410dae05bc24f80ed10de23e43c540edae5615a42c3939f2476190c020816f0c82136c01589830da2039469a820707f60e3c1ed40e58dba48ea070c59305e2017a06ac67f2ce218a49e840d38e2e01d4b3840c98d164d6a061c733281102f61e583050e46194205cc713256e1c4c05c848d0272142a05cc69705220a540f680c3058502d6396849a813f0eb40074087878a021a04bc013077a193203dc0b500f601541d9839100be027c2c58479012d02d603d839100be027c05e80550b1611e430c920107c2350c8368b0916662d3c34680b50e12220c43587912b7a1db40ed936909fd027e03d80bd1a86027c321920107ca1cac06480b9187503266a1809f20da2c2403d839124020f8430c8643016a220c43587910192034c62c8c570e1256f42c681db2f3e4da45dd40d380f648041f2872b0171032604f8d4314a102f603d91f92401027e05e824300f60e4490083c70e56017c04f8b3d0e121a1c084886300aa1c44bb683011639027e03d839100be02f41219201078e0c1404f8b5f0e121a1cbb680a6817b01ec1c89201078e1acc836805f16162c1c58987090d0e0c1402a976d047a22aa05cd10b083102d630c86372cf101ee04f807b0172025e8368d430e5644dc90083c7016a) (q (ReplayFast.packedGroup 6 0xccbda85ab0067017c1ea81470066043457787310e562d0c59f80a70b1a0eecb978b4100ae003a0a3c0330e561ccc1c3410d8df605ba019c3d5021a00cc88d8a9e806704341ea8033021a1bec1ea87310e561ccc88b811f249a509c108812f2d5104361ea810d0aee1cac37d811f073d043650f810d077a0f540ba9233028d05d688d872b2d9a0df4a6e84ec828f04343999117028e0f54398817513f5051e1ea8731258a0fac89f814682ef153402384ca82eb41bc0164171801601520b7c3d5263505b61dd80b71b9d05ae34082ca82d31adc34a824513d20eba0b2c61b1b3643742db4095a07e06f42c3809482c30c2cbbd415f8b424faa0aec145014d051e107802c827b1294805410d87aa4b02084ce35027903de8888b3280674514bbc8583074a11d423b830f006503565848b1b160e395c58240cd9c120b346dc40838ad6159c0a4407d80fa020c2ca856b0585024e59883b71605014e1de805280d3219443391670d1e09043cc87190c462b64a9e838d2c0e1cfc6cd82d305aa100c049844302ca119403440cb8d1601aca1a88ae817f3fe47fe85c11e890296030801306f20dec50483f7089e042204bc58d0ed5023605286108103407495d87a480ef077c41a880f205101d67118f4680b3059c5ad403f90061612010c0470e061a04010803f0eca2314432805916ce01dc02f927d17323a2c0de807480ef1c0c3408765118e219c82f8b7515062e4a03acb81119a2e4a02cc0470e061a0401f8765118a2194463887d168a35542cb8b932b4219a4543403f807e04845b3403f968a011c02c8b45008e1c0c340803f16ae0c148a5817d1726029c03a83b322c500fe01f92db163501d631483b301c501969bb80a680b32cc405389cf118a2194ad08b92807f1a8c2c38d550d02011c18383bd014e02042c6818100be059c5c98809063a18a42f9889d1a9e1b2c58182cf0d2e205c01e860b00c9008601f802080a30ee4053403f8d3e355402387030d0200fc02c812128de48dc2cd8051280e2ff41d3835902190166053858d0b1e017c0b380a7078e1a7c381868120be016491b80250b364c6ca0380d5175d01668608b5916b64b6c2d1979d164100fe2c3869f1aaa011c3818681250e1dd41d388d10f2200fc04080a7030606042c6858f0772017c0b3905f00b21a7c03a8b251646168c06a405980b22d7c5948077102e05b418e81eb02bd00fe023803f00a31b1c314814705b22d3a01fcd550d3e1dd446a88670df1008601f80470e061a043b288bf203a13ec1e396710b36231443288c710ce1a7c16e818303020084028816700be3384703808d25164b6c5b78b232caa0332028c7030d021d9445f901d09f6014404690e708ad023659b91111619014638186810eca22fc80e96710b3613ec1e382dd222e3974462886525b601442d18b370cee2c8c9f485130a3a164c67c405190ca0232010c0470e061a043b288bf203a59c427d88c510ca008402892db04b6023659c8b252b422de2028c05104b617aa028c25b161d008602387030d021d9445f901d2ce2166c27d83c705ba05f446388670d3e059c0de802100a2188c1c54051967e444458a402180be029c02387030d021d9446487dd118a219440788c710ce4b6c0108b3f16564fa41dc85c1001e01cc97281af077e097c57e403f808e1c0c3408765117e4074b3884fb118a00fc128808d037a0cf40288b3e811b011c12d85ec807f59c487385a10bda00fc02f4047808e029c04680090016058402380a7011a002c004859b171216343408b9f001e0eec1d98b0116aa4a741e38d551dae2e42046c0471712029c2c6808d012e2e7c6aa89a10e122e4204bc0a7008e2e242c68097160202fc0888b18817f2d0c05380471712163404b8b01269222fc82b88c707764abc3988b970bc61a7405f8b2f25b62d5412096f527ee407a05fd2af0e622e5c05380471712163404b8b012692231c43e815c812f02340538681008e2e2404b92af07ae0b844cb82450e62465c3e18b97051e1a741d383c3165e286c7b0409796862c640a28b55255a0f541df92a7165e4eb486a83b9172e0b047cc408d811a2e7c0538b43012e2cbc1dc89cf118e459c0b48b5507aa4eb45cb80bf077e4a9c825912701ee435458c82c10d7e067c5b9924b094a393205fc08d173e029c5a1809702d22d541ea8b2f139e231c4338b0101961ccca7a92af017d032e5a18097165e0bfc05389cf118a1c2c0468b9f02d22d541ea93ad172e4b842f1804717122dfc188859d0a26148c5b9902508e215f40c18597222e032c85d8dd282d32cbc4e788c722ce231417f870b0d02011c5c4814516324abc38a87310e662e5c5bf869d2be6148450d85fa812f2d0c0468b9f008e2e24053858d0e26025c65c88bf20ae05a41e183bd16022d54120901f02fa08544878b7f204a16745b94169814e02345cf8161801e025e1dd83b32e85023605380471712025cbc8903b037a05f45cb8b4302c22cbc046800f07662d5496d8b1914363f2a046c3a7077a02345aa4161968606f45cb80a70772273c72b800f118e2d5443e83bf160205766fe8b90808f05745978047060e054c5cf83bd25b6003c5a1967d1632504c46a88d122ce1e4405383bb1602578c5c887092b3225b45cb8b65102e01dc890818103d620240afc60b0751011e5aa815d165e) (ReplayFast.packedGroup 6 0x16682f84db0036069445f901d21ce01620d2c4db0e0606945598af3001e0efca3441a5814e0ecc1dc8b4700a62c82098c13109b62d92098c1a5035a2e7c0e38b55014e163c09841c7835a003c1df83bd16022cbc05396bb0b1e231c42781b589a2438400d41ad82ea2d5405383b900a62cba0d2d735021a2d540ba8b432e6a04345aa83050e622e5c2d5868d08f2164c2bf921f27da5a2c0be846128da2c62089cb030da6121a073c2e901ba0242069c2ad1365030e404923709360022060c5b32c9a4a542b2407d8b6a030a03ac42300e901c6011801b0d421b1c019807100fa030466a80d32e322354468879104ae038c0e68867165218a437c40d38d022c941ec870b00a2501a060c07d0046425c010407d80e2008c01985990d021b1c03e8b7b16f2186c9b59207074e0144592841301c63354069407d80e2006c87388d10f2223548b380230066166435080e7171a337c211965d143607e4387856926ae10f405389cf16525cc4471926500fa047459e89f903ce030457d8fdb25b62d3a060c48d2b62030420b82df066a326a073d741240e029c1d386c70766273c5a88b2b08260c72038c071170200cc00d8b930d021a8438480e717325d0430d888321a221ac3c8889d2b7a5e0c36581db04ba0b3c58186971759039e05a802080e32e04011803300362d5c05383b31726481c46391672e822e6412b8020806700cc5b380a70046006c2c9858f0d021a84363807f118e213c43395470d9210345c9862900e2038a03fd2a1172500ce01980230036029c2c990e711a21e444e7807f16421c4c0738cdf16c200842b4872d272a20243aa952917c1039e03f8b5f21ce23443c889cf00fe2c8446a91670d8e5d043148b61212e038a03fd0e711a21e4446a886710aa213c2d186812f6221fc54b86830b1e25b420d8421044a551c95087030822222c31a40338d02008c00d8b8116b601fc2cd80a70b1e00cc054c463118e22fc427885510ce4074aa3848701ce21fc54b911d22b20a844dd87bd084d01fe00d86c721de487c335867927e6029c5ad858f1d0201fc57b90e5269101fe2c986810d8e01fc44d86f9152e0b3c14a83a70ed6231c4279547081a54fc2b48b790c52038a03fc79100674a845bc40238d8e16e49f8401b800a017c03f80a902262da400d8b750b7225dc91b858916b1006e0898b69015201fc00d800500660c440d2870f07aa41b469f9175161a2c8c41780b30eaa2cdc5b7823b00450696053801b000a00cc1ea880902262da402f80a90d8e05dc5b9858d00125cbc9d68b6e822702a400d800500be044c0d285b316e648dc5ac858924fa4fec5b7411381522dd434f802101521a0403f801b000a017c397870f0ab6126c3aa81ad16b103a6389830715a2243c01040a9822603a43978b710036156c23989df0ac612e42a2849b015103a60898b7100fe006c00281b5164605fc5ba80a700120ee491b8b590d1a2cdc0748b0d07a609320dac01b0e260c1c4878b3716ea006c1bf800500be5d4c05391110b1a23443c881ce82272dc45b4807f00360dfc002805f02fe2dd42dc8e5d0e4248dc0538b590b1a00bc4b6868d25fe22fc1e3901d101a1a6c3568b0d2ea629b4021936f1b7a06d47bd8af480372d24002805f166e006c5ba80bd814e016e2c683b30179006e0938b0d166e006c02d807f8e122db202dcb49000a017c0978186803705d45a4400583922dc4002815316e90016053801b000a072402d400596d21c840e496bf0ede2dc43408b230e160ee4a03859b000a008200dc1c90ede155c2d389b3038e00745b9805b0036161c2cc811316b1016e03f8b708037029c2d3801b0aae07245b88b2300b6273c28488c72bae2db20e4c1c909b62d62089cb7516e61c0c59b825112fa044c1e98b0c839307245b9870303a22dd459b82510226029c1e9858f12fa2c320e8c1d1028d072626d820503922da20e9c20509b607262b4870f01ca07243ac41d1966e049c00c83d5161a2d242d5929516de43bc90f817d052e5b3a093c3d70d82013203fc0a7024e01fcba941278ede049c010407f8d3e2cdc7ed83b300fe2bd2093cb37222223443c8812700be029c2c681cfa5422db2093cb3706e6425c91d91e916dd044e0c68b7506fe2cdc5b9870302265d4c94e911115ea23443c8813f014d044e5b9818d16ea2cdc591867706be073c58691110d5a0f3c46988d10226468c432879115ea39bc093958d263607e45b786190df647240e68b70839f2dcc59b8b2306be19dc0c681cf00422dc20e7c4db14ea2d6457a8b6d014e163c4f041cd939e029a0e5c4ff014d0276149845f01390726379859320be15a401581b90a0e180c0428aa0838b4564468879125b2029a0ddc02f05f506be1a38b450b3e2ce20d6c6190331069e37192d683334fd49174193821a10aa0c8c10d27c9063e1d9800e831b0f540a3417f821a5022078c019028d015e07193e92b4205dc5bc404d828e017c8ba87850e2a1ccc3958033009a015c071c0471735015e02a8b7b16fa2da459c8b4b0d4e00ec311816b0b12038c5878b5b11b6274202ac54d00aa2dc45b7812f2e5d01562a6870300aa2e54a888b8c80ab49c44f28b8e809b1e243c2872b028e03c40a387850e561e240068055258a447c02b804d001105d61d980a682df06ac1fc41478b2616ac918410d87aa)))) (q (q (ReplayFast.packedGroup 6 0x45d48cd87850d7e24cc00d80750249034e0a38c8501aa1cac1b9875302f21e1435f8013001e15b40a48ac3024902ceb16814701a63214059813501ab018400983f8816758b4069872b22ea48041888549016601bc97e859b12e630c4385928118de25cc6188c81189e1a1c367849b16a1034e395870f0eaa5ca4065806f2c5a1e1435f973322ea051c06a89c501a60a74306800681ab1d3c4e289f504f5032eb1692fd22ea22a2059c14700bd01be037872b028e02ccb99878522ea302435f8bff019622b434d86812655032e30d8c06816758b403783110e561e1434d92fd0b365ccc8ba80b31612032c07280fb251a035207dcbdf075a4a347b040e5ac5a2b6c03740d5940e195445640cb8e565ccc0598b092c5a01bc3c286bf0d3645d460180cb15b62f5a069d2431fed032e18880cb0e4a178c340872b2a46479c46391670bf61c3c41785148197186c60040b3819601bc340872b25fa2024b1683110f0a1afc33886732e6648048ba814701a615dc1d083a5074e1bdc4c9876b016608ec4628b05162a4bbc58340d39fd222a4a978aa0819716340c9406f8e565ccc9008b1680db0654214872d00da442c037408fa7f25e52025c77d011d00e688b9024805b2d5c5988b030e16069200bc3f9190a0a4a009c0f3002600b42cd83a700be012c05f86810072032c44d8791002d032e0098b99259a1a041678a7b0d9500e601c80e3074e00b42cd801300be012c05f868107d20b3c06588c7117e219c80e894b04ea456430c8b7b0ab61d72065c68100be0e9c00b40bf972a2e748ac88d10f2202ae9038b8e8097012c34080658d0e2e3a025c04b0072038c396801300be00b42cd83e9059e0e9c03283bf05c2029c2c68097015611fc58b869f00b2156c20440ab817e2d4a032c04b00be00b42cd82cf074e019405580bf002f025c00b40bf918e22fc433901d2bc2252c88a971b00361864bb940ab874e2d4c57f8b8f077a481c0538b2d1682231c2c681df0e461fe4889865d25d5019602583a700ca1c246e08afa80cb0e9c025837f005a166c3b388bf203a415c8af804b0072038c396805f059e0e9c05383c50b1a25cc30c82b91a5d012e01c80e300260b3c1d38b9d17262f8c90388c710ce578400d8429074e2e4c90388bf20ae2d1402583bf05c20f0c5ab8adf01a9012e1d383e91726481c462880f118e1fe438483df001a0b3c581804b16ae0ef40538b310692486c17f8f230642066c132404b96060e9c5c99207117e415c46387f90e1206fc56f8241203e0d2458d826902fa029c97a816f015605cc3724039805a1ce408f4013805a004c39c8170802700b4009906d023d004e1ef9175059e0e9c01c801302fe2c645a18b97054e2d5201cc0e307be45d401683e915823d44497906f02b100b61ef83a7005a03fc3c3871522ea537497e93fd059e017c071805516fa2b645bd402d81e601940169117029a40947f4402d80be01941f483df001a0b3c05f802d00962d045a28b390d021c84143402d874e398c07685bf018a00e401682ab08e20b3c1d392e50d3619ec4c28495106d03165a28d3d167102fe7a28ed31e7a06bc7a7408989621612032c08905d6019460c858480cb022417080d300c9022605f800d0112017c065811d018a4d4c123941d077a4b9a062c089017e032c08e84f90a8212a4062810b014e00bc7f884ef092a03f2065c57f09f2032c451408981ca02fc0658149017e03940658089246e2ae2072c3e9001a02fc16b40d3817e0fa400680e505ae02fc06940e5817e04ec069c1ab01971564062c44f0a81019605f971100ca0f141bf80c505d6029c065909b246e367a065c2eb07d2003475f9041118205ec2a0844f035503161e2837f2e220034053802f1eae426c75f8021208102fe00680bf0b0a11dc0628393014d02fe02f83df246e00349cb8085017e00bc29d40859b3e478a032c3e913bd016658d8315161d00f682e97a7173900ae01e82050e7233c42c9803d005615a438781b901ca043c103835503a63f6430c83c71dea2e045bd836b2f1d00f601e905f003500f60b38059026212843818593007a029c2c7896d117e4074b8b859b243e56dc8f784e11cf210d409e40418e06048a01ec5930d1a1c0c01e8b81028e5cd408083c7021a2ce40be8b4b060a019201ec03d100200f4231868d0e06029c2c7896d118e213c0da8112807b164c23184a10d1a1c0c23c80fb16ae00f458d808502fa065c59887130082142c28380a72b2e4a0c2c78aa0808311f42a4856b0bba174424980411406487cb67863b16062e640658b92810b164c2c184750afe11e42e895031e4e50b40908aa0807b164c35b82eb007a05f42bf85830b3619e423a96cf09c647bc2e88619058e3c9c5038133026e2e640e183c0807b0bac35b8b570b2612845a28085060a0694a3e869514ea092c271824510de5b6c1e3847524fe0e9c55b80d302c200f2069c92514020b1c11781330ad6034a0d2c3b1261d03ee0d285930b5604040be97350e62051c1e38fab08f248cc07d83a71d02597a07dc68d01f506962c985ab020205f4b9a8731028e0f1c3469233039603ee3b381a5118e03ec5a8888d16650696346876724fe22fc37783052d0a2c1a02cc13109b601645b386b3028e5cd42d5810d0e622cd45a38b610b2643bc9f6817d01e20f5c36f82971615) (q (ReplayFast.packedGroup 6 0x14e029800481df03bc002407b80f60012078c4590009018e031800481db0ebc00240e594060012071d1330009038607980048003000400240ad815a001206fd11b0009035e536800481ab26a400240d3a2f60012065c9a30009031e257800481875bbc00240c18502001205fc8f7000902e64378004816b54dc00240b389be0012055cc0b0009027e8f28004813b13240024099910a0012046d1370009022e3d08004810b18dc00240838d6e0012040c6b3000901d6358800480cb1a5400240498d260012020c4d9000900fe3638698805f1c0c3858b2e801b00bc006818d021a0f5405d8786807b1bec046403781e64792013c6e1009100963878ac8803340bc9ff88be800b001402f803d003248dc0028025014e00242c680c3021a00da012cb53014e006491b8005007a002e005818e80330194002803d17361c0c0138b41007e0104053808300321d9446288bf10ca415c5be8b5309960094661830507660514b5a85b5162e05f4957901f070a1cc432e8345172a49bc5c74041807e00f47d3403f80ca00f45cd8703004e2d0400c803f014e16343b288c5117e219480e8b7d173a37cc33a92db165900fe00c8191004b00f45cd802701022d8a00cc00500bd00360868808800b029c00c818d06fe410482f8593007a2e6c3818027000a2df45ce80410cde2d8c46880250f222e3c09f920715fe0e9c1dc931b165a003447880b8803300f47d3803f0b56487c2308593020205f45a089d70e6259fc078923300ea00641d38b5316c62e5458b83050d1a51b200ccde900322bfc5a98b95162e0d6408b4075948e164c6428138807f164c0808a472cfe417ca448d951a2500f601e802716822df40178b9d014e00fc96d8809162e1cb41e78b9513f2006c82f805f0b1a4d345c7403f805e2e74596803f0b2615a482f80050632238c5ca89f9162e0f4c641909b2e1611349f9403f814e0ee4385802f173a1c3c1bf904100be02fc2c692d90e5a02d445f83430f562d8c80e830d2d2a19d400d824f006a1a640e0403d807a2d04836806f001a0f1c3958b53162e1eac121803f052632141fd83a7219245bc46580aa807f0dcc1ee809f165900f60138b41056200fc5be8b9d16a6164c82f856911c61ca4182803d2d7e0014094877b11aa234c8b3880f010a0d641b9807516590216b95923b0e5a18644568b9480eb1c2c1d6831e807f2d4c5ce805f017a2d02013cb41007e01d40138085004a029c0b38ad12296060c0c0846b0b2e16c4061800b00121bcc39a852d0a6e003c9268437172a19141dd86c524b2052c981858d1789021603a85b1007e059c0428b9b0116020c01b800881172afc5738a59134a2b1a042c72f101201d42d8859b007e297c5ce8b63165a5afc391868d0e165e72013cb41004e029c1d98b52804f009c01f8b9c804f02142ad872f0e1e1d5430c803f056201d42cd887311a2009c5c74085807e3e9a03ac03f00ea3e9c0b392370e1e1fa46cf88fc80eb02140de9237007e022c39780750f55022e1bf9041172a2e6c3818b9d014e2d8c2819158810b48dc0b384e4807f594c0b385b3246e40cc045903b007e02144e1403fa066059c0308b9b011640ec0be86bf08e2161c02f85b30e061ccc95782bf0a9213dc487803f05fa267433e8765117e232482b87950b8a410493f83b30939022e2d9913081071634635408196fa068c00d4079822a020445388bf034d01d6187872f0b6243148918acd00f1018603783d517aa1cac06085b313864a542a385e908a1006600c83fa806f2e7496d97b30ce900d61df80d6805f0f54037401980c2003605383df001a020c6f2851b001e006401a803705c20f6c1ef800d01063794007851b006a00dc01780b300320f1c16795e301c63d641938bfb07722ca201bc103005e00641ef83c7059e4a6c01b83d3074606ec1838ba6806b0f7c00680831bca040c28d802f001e0f8c045803504fa01d489684fe81170f7c1f18ac312360bb412483a3002a0a4a01ac70f02760ce48218293013a00d201bd82f006e18fc5fd8bae8107032c01780b307be00641f1800d0106164c2d389b5033a040c04c956f1316031ca4485a905c2037c40b86c5016a01c47ac408381960f7c00689b301a60e64041808b098a5072041c00d07be032c4d9820b010655ba069c00d07be032c4d9800f09fe0bb4045820b033a1654ba640cb87be0034065820b033a5d342bb9236819700bc00c83df07c60f1c00680cb01a603542bb89b504ee55bc4c580df2839035600782cf01aa26d40818f330af90356acb84f92ace0384bb181a11da63d3c28e80ed17022ce434084d281a7565c065811d005e0f7c0078019001a3414535857709f20384bb184ff03420b847698f4f0a3a03b45c08b4b1d962c3a065c00d07c60f7c065800f14d613e401795970aee1d7c2a080e101c655740d0924681970f8cab7898b013204740c280df0212277c00440b387be003c1f1800d1e7a029c7c9818b03423c34ab38e1080eb08c40ad406fa40201d4b16806f16f901d6395973322ea01bcb168b7b161e2ce45bc826111325662037c0b30e561e1435f806f0846006a037c0750e565ccc8ba89f500de1e1435f866701963fdc7d1829d054a001c1f88e7480eb58b4059806f0e565ccc8ba8147190a03543a8875306f20dcc10780d31ee252143c286bf190a) (ReplayFast.packedGroup 6 0x2d2c2a6859f0e062ccc391886d0b8900468ac88d10f224a845a7400180be00740008011006200e401a80270e161da44628865007e2bc43478b330e46339400d81bd1696167c6f992ff16aa0f1c1e280a4807f017c00e8001002200c401c8035004e1c2c3b488bf203a395c01f801b0b421aac3b9807501c21dbc5778d55009e02140618b34807f0074180805f1cae00040088031007200d4013870b0ed222fc82b901d08e206f459c8721101a473432e83c701fe05f42c280a7078a029400440278ede34f40138b4b1cae0312013c6810e161da445f901d037a006c2d08ce5222a24ac5998aef004e2cf201ac01d0e1600c402f80390ed223243ca88c5101e231c43380110ede096401a8e57133e334c01f86811a7a03140de804b00361d8c2d096d92532578405389210896171c0db81630659012e34081bd003616840548b34807f017c018801d0e1600e43b488bf203a00440008065006e00fc0de801b0b424e9c17796f2807f007401a8e5716720194008803700be00c400e803506021c2c01c8769117e415c80e90e7101a006c32e838902fa02ec812403584b20074385803100be00e43b488bf203a00442fb8001007e2d1c01a804b00ca00dc5aa815f003611c40de80b916962c24356880c80971a3446388671a7a2ea45a5861928c61684054403f80020074385803100721da445f901d00221d8c07b8b088073014400e4035a45e036445f801b203a11c40de8b4b2e36203405c86ad161100460008011010d00c6097805e8023017c0978011003a017c0e2805f0b36168400d902502fa017c2d0801b08e2167c0088001003a1dbc05392d9117e40748848031169640fc01c8597006a2d1a01cc0b9009500d60b28b4e8063007402f80a725b222fc82b901d118a231c000891b0b42006c238859b0e3e178c3858e570602596c1c488a7047a195c33180cb246e017c12c8b3510ce213c3528a67175205942438485044a189407a840126861042008c001003a2d4472b8b3e800703e40534001803a029c1dc8001077e003a000c01d00be029c96c88c710fa0004001859f0b42006c008803500622c1c577823f013a00e2008c05f0006168400d859f0002004401ac1bd1671004602f80030002007405392d9118e21f4008803195de2cfc6fe8b3c8023168400d824f08e2244433e812f01aa2bbc59a92d9118e213c05b84870cc600e2001c001003a017c05392d911921e5445f901d118e219c42a884f07724564018824f0006035c06a80cf0022006c01a865d00732bbc59a9411167900d68ac880d020a2ce2008d1590d565c5c01c84ab16c9000e14d812f06fe1c2c3408d3d0c5e27c459c86eb07a220cc3f88821167e06f4495801b2db24a64af0844b0006171c1128011250900c600e805f014e4b6445f901d22b200041dc812f006a34f401f801b0062044457e81bd15ed00fe34092d9118e219c7ae95e0806b007402f80a725b222fc80e91590002231c427803500365bccb8b967d007303845778b3f013e453c0248b34806b00d400e805f014e4b6445f901d22b2000401886ad263a1dcc38b967d167e49dc59c4035803a017c05392d9117e4074000880d0d5a2c1a000c01d00be029c96c88bf203a0ee4097870b05fe1c8c8888001007e18bc8ac877300f21aac00d80e1078e017c96c88c5101e04bc033824f01ce0354071808b007200d41878181074900e617f805f25b22314432870b1be600e404789e1171a01b45c8408f960201b457e40398a220f1c1ac8347011e002485d80391ba9023e28880e101de023c642911f258a08ec05a908a80cf0bfc96c88c510ca1c2c5758031162a2c4c6f989e116320d64078403f80be007405392d9117e407488882ff118a203c463887d077204bc2cf803f15d62c3c589841f13c24c8458c835902a100fe02f85a1003611c400083c70b360b740be87710b3e007405392d9117e4074888872311921f7446288c722ce0ee4097824f1222019c977803f01c2038c0fc9107113e11142028425108a2124279880b000e04ac11281070361019e2d0801b01ce0f1c2cd82dd03061b0c3a384711222093c0c0859f25b223144078035007f48dc01f403580360f1c07080d501c650a401a81bd16c22e3442d8afc806b0bfc5ad814f15ee2de405b870d03be24f2000c05f003a029c96c88bf203a444439182ff118a468c1dc812f0e161dd4b79877725464424329869b0036166c2cf8471204a00c41e9800f072a0002018cb15037a2c3a000c0e10e460bfc000811b03f20d5c737815702320d7c0a187cd09e60ff403395ef16f62b445cb401d80be04bc00e8b05163a4444468879125422ca200ec01d006200740538035158500765948709003a2c7cb9d8b1c803b017c59487090d0e007400d8ce50e462c7200ec05f1652481c45f901d01222cbc08187090d0e039c0368b2b0d4a45644b7859b003a2c92081cb05163a44444688791240e2ca2048c2d100be029c2c69335117e40740818aed02be006c39c8009163a444458283d30d86003c0098043012250a4a598f7b0b3e2c940de8b2913fa2caa081c035163a44445824061848a0182080d547081a5fec2e540ff86020a641c440fd837a006a030c8b5003500ae3638060800b00ac00240578d8e015a07dc6c702ed03ce0b4800480ab1b1c02a4037806e0012052c0a50009))) (q (ReplayFast.packedGroup 6 0x2d9c99887f908e21614004801516361b0c005824f168a5de40088013003a010ca17801707490076073806c802b0ed45c94011a0764f9c89692d528420e84b51839f02da19ccb3d861f0079002e00380870007000c003800116622d1417f870b00be0e9c1df8b57014e163496c8187118e23144648b1b109e203c3ca82450016076c1448073064222d45cf812900361c3c0088b670d1a41440cd81008023091445a83bf017e452c3b18597004657a4aa080248017001c0008b3100be029c96c88c710ce2d141df8b57074e1c2c2c681871636002c04186bd173209845c9400b80022d141df8b57074e001c598870b00be029c2c681871636091496c88c90f2a231c427801305fe236c5b3868d00160b241e383dd24fe1964079865d0cc600840cc84870c320624bd7875c801700045b38b45077e2d5c1d3800716621c2c02f80a70b1a061c58d92d9118e219c42a884f0f8603b40108b9304c22e64005803301ba01b2005c0af01f9000e000800700062cc2003c00700220004005805316ad002e0008007168a0044070805f014e16341d9800f07862c0c34782412692051446388bf1636213c82b90c9203e0f1c0be800b0cd6012402e8b670052161499880452a15002e053801101c2026422e800b018e034c01b82bc8017028425d8088800f002c0068011000e4a545a780a70b3601ec02f858d015a4a840d988c90f2a171a005c01100f6001c94a800b014d001e00880812c4e0054008800d00be007400d8127004e001c34692cf08c6068c4638b4b16f639a458740078036049c040804d078e009c38e80e1000e00340188b4b127624fc5bd8b5b161e0c143538049018607f40518619274259d42fe8e5322d23e8c44180d106c20d8c20e938d23b500c62a6803116c227945af40318b3a153438183c70102003407080c30c3201048a980c1116e22c445c91670f2a22b42e48b5103664e340728afc804f01ec0068b5516fe2e5c58c8881110640c40ba8ade803b003403e4015802201ec02f8b3f16861c0c00e8027167200548a9801b116202743c892cf1669009e00880812c4d007630e8b3c802b01ec5a18703010203840d18b35282a030a008c05f0022011c00a801d004e311c018801f00aa2ce2018c01d0022011c0138c47002a017c01880fb006a04bc5d84035808e23144328a1b279d00c6023800d0e061a045a5893b127e2dec182869d02d6188c0538b0f033216341d98a7f024e2d6c01d88c7118a22fc45d806915ed009e00e8015001a0044023805f0d0245d41eb80270036029c2c68bb111921e54a188b4b167205145874027a0f6005200ec0150022017cbb7800d008e009c00d8127006a00c400e4035801a2cfc018c1550b0e00ea013c00d008e1c0c3408a11003e477c00e816b0c4606645468b0a803b1a0458a815d16a10056010801180222b6c000801d16ae2d141b9805f0d020c4c03880a7028a01643618027002a2e6401a88db006100d602f80a70b1a000403f88c90f2a22fc82b88c710ce1fe41d98b45060a25744b08681160609040a0901f078e05f48a5902516ce00a42cd8d9b2eb2171c0d48acb1f090056013800100222b6c02f80a7003a2d5c2c68b45060a0dcc389872d15ba1bf400a801307862c0c0a083c7002d0056389800115b6017c0538b571702163403f88bf0e5a1bf41858681028a01640ca9057118a468c463886700e21b0c1d983050e520dcc39c8313066e076c01a875b2ba600f421d8c85002a07e406d80cd1cfe03ac1e38597028243241a88b670cba38fc53340358c325c0c5c9402780222b6c00080a7003a2d5c1d980270e5a04b400740278002004456d805f014e00745ab858d00fe22fc82b83b3168a2e6401383c31606090480f817d229600c65b381651725009e000801115b6029c00e818f16ad0076000801115b62d145c0872900be0c1c96d8b1b025e1eac396807f1732231c0fe916721da2e4a008c05f0d02000401585cd014e18642c6807f118e219cafc801b207e06f42cb8b991b362d9a000c01102ea0004340801100be1dbc00e80210b9a029c30c805b14fe231c4338ba92bf22cd4bbb801a803b017c0088001003a029c02d8b38803b04bc69e4001803a0044000805f004e4bc45a1876f1aaa0dfc59e86870e1200c4a3e809b1566339446288bf1192006c432901d0fba40fc0de903b0b0e165c59f817d014e2cd40359159016e372a018c76f25e235540328030804f0074008805f004e019459c8721006305d459e87090d0e11fc6728061160d009e02f800100220dfc00e8027056e4ba459c809b15de2d0c59e859f240e09040648703118e231432d86ab109e219400d9153013a2cd40538589016e11ec2f78488804f0dcc59c809b15de2cf407887210b3e03243528b3e803b004405e805e8023017c000801100a604bc074801d167225dc3848b3c803b029c3b792db01d2016440480210e5a1c54097911111aa459c1e792a30e121b9c46991a316f22e342cf81fd033e0d5c28f93d88023017c3b78b330e460044340869f0042029c2c6801d0b9a18645a78709134206642cd9237168d00762c68b4b12ee1c245a7401180be000400e837301e2277c5a88b4b0b3e04bc008401d80be00045998b55003a029c0138b47246e165c05692c50166218c1614027934a006c04a8b4e803b017c0978b5500be) (q (ReplayFast.packedGroup 4 0x2194005801f0e01002e023958d1be656840054013808e029c2c68bb1118a21940938a1100ae007a008cbb1118e459c0068b1d163e061c58283d7137a4eb40fc960f1655003e017800d00c6037c055808d246618641e387150ed2231445f886520ae003c8c1874122a60e1c1af8b24801f2cbc5aa931f1631002e340800d169e263c36784a1024e2c4a001c05f000201ec340806f001a001c0158bd50622006c053891b012e003c46383dd10ce50143ae4001800e00045988b4505fe017c0018b03012640bc463884f0ff200440ed942900262d9c053800b266202dc23d817d002a099411e802d16360b3c62f88b4802700045a280071662000c0498b03205e2314407801103b601cc5cf82ff0e16165c387807717250046003800100062c0c5a2805f014e16340088479002602c45c98b31160640bc462880f118e21f404982ff0e1625842f09321083e0d244f08945173e204c1ad835d081a112486d8129293e100400c8b808027017c2c6800116622c0c81788c5101e231c3fc809305fe2e4c20f8349128a09ac5cf8813081a09040948b570936165c6504011814e001c000800316062d9c05b800b2b8e37ec1a48b928017029c00380011662000c581902f118e2d9c3fc800b002a2c6c1e980a7000e00045988003160640bc463884f00be) (ReplayFast.packedGroup 2 0x200140a98002800b0004001800502ce01c2002d05f0001000e00280018002000c003800d010d000e000800d000e017c001802f014e163448d8009001e011c5d888c50022004c00593ad078e221c5999781160d002e0238bb1118a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39325 : (runProg 6 (evenMask 217) (s39325,get4 s39325 0) p39325).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z199 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h62 h64 h78 h79 h91 h96 h104 h106 h109 h114 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u126 := (R u62 Z3158 62)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s39325 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3540,Z7799,(R u1 Z5 1)⟩,⟨Z940,Z4504,Z940,Z940⟩,⟨(R u1 Z1668 1),(R Z5262 u114 114),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2645,Z6814,Z2645,Z2645⟩⟩,⟨⟨(R u68 Z170 68),Z3784,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1116,(R Z4770 u78 78),Z1116,Z1116⟩,⟨Z1942,(R Z5853 u114 114),Z1942,Z1942⟩,⟨(R u62 (R u53 Z2755 53) 62),Z7042,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4016 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1242 57),(R (R Z4918 u15 15) u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2180 106),(R (R Z6230 u64 64) u128 128),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2946,(R (R Z7319 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u109 Z644 109),Z4190,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1450,(R (R Z5028 u15 15) u79 79),Z1450,Z1450⟩,⟨(R (R u109 Z2345 109) u125 125),Z6558,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3257,Z7569,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3583,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z986 4),Z4618,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1776,Z5336,Z1776,Z1776⟩,⟨Z2670,Z6865,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z213 65),Z3830,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1137,(R Z4796 u78 78),Z1137,Z1137⟩,⟨Z1977,Z5994,Z1977,Z1977⟩,⟨(R u53 Z2809 53),Z7099,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4055 u15 15) u79 79),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1313,(R (R Z4940 u15 15) u79 79),Z1313,Z1313⟩,⟨Z2200,Z6306,Z2200,Z2200⟩,⟨(R u57 Z3011 57),Z7400,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z666,Z4258,Z666,Z666⟩,⟨(R Z1497 u125 125),Z5057,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2409,(R (R Z6686 u64 64) u128 128),Z2409,Z2409⟩,⟨Z3355,(R (R Z7604 u64 64) u128 128),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3641,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1032 53),Z4708,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1822 4),(R Z5430 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2709,Z6942,Z2709,Z2709⟩⟩,⟨⟨Z264,Z3874,Z264,Z264⟩,⟨Z1172,(R Z4846 u78 78),Z1172,Z1172⟩,⟨Z2021,Z6074,Z2021,Z2021⟩,⟨(R u117 Z2847 117),(R (R Z7172 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4088 u15 15) u79 79),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1340,(R (R (R Z4962 u15 15) u79 79) u91 91),Z1340,Z1340⟩,⟨(R Z2237 u105 105),Z6390,(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨(R Z3074 u64 64),Z7451,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4326 u91 91),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1531,Z5112,Z1531,Z1531⟩,⟨Z2461,Z6740,Z2461,Z2461⟩,⟨Z3413,(R (R Z7681 u64 64) u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3727,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1090,(R (R (R Z4748 u15 15) u78 78) u79 79),Z1090,Z1090⟩,⟨Z1871,(R Z5576 u114 114),Z1871,Z1871⟩,⟨(R u53 Z2732 53),Z6988,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z328 u79 79),(R (R (R Z3976 u15 15) u78 78) u79 79),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u96 Z1210 96),(R Z4895 u78 78),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u104 Z2073 104),Z6154,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u57 Z2914 57),(R (R Z7226 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4119 u15 15) u79 79),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1403,(R (R Z4997 u15 15) u79 79),Z1403,Z1403⟩,⟨Z2274,Z6482,Z2274,Z2274⟩,⟨(R u62 Z3177 62),Z7510,(R u62 Z3177 62),(R u62 Z3177 62)⟩⟩,⟨⟨Z885,(R Z4398 u114 114),Z885,Z885⟩,⟨(R u96 Z1635 96),Z5205,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6775,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3470,Z7745,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3547,(R (R Z7826 u64 64) u128 128),(R u1 Z10 1)⟩,⟨(R Z964 u91 91),(R Z4530 u114 114),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u65 Z1698 65),Z5293,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2649,Z6825,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z174 68),Z3792,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1120,(R Z4777 u78 78),Z1120,Z1120⟩,⟨Z1949,Z5865,Z1949,Z1949⟩,⟨(R u53 Z2759 53),Z7058,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),(R (R Z4027 u78 78) u114 114),(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨(R u121 Z1270 121),(R (R Z4923 u15 15) u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 (R Z2184 u105 105) 106),Z6246,(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,⟨(R u62 (R u57 Z2951 57) 62),(R (R Z7342 u64 64) u128 128),(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨Z654,Z4198,Z654,Z654⟩,⟨(R Z1472 u61 61),(R (R Z5039 u15 15) u79 79),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u62 Z2362 62),Z6594,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7578,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3591,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z999 68),Z4656,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1797,(R Z5403 u114 114),Z1797,Z1797⟩,⟨Z2677,(R (R Z6880 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨Z225,Z3839,Z225,Z225⟩,⟨Z1155,(R (R Z4806 u78 78) u91 91),Z1155,Z1155⟩,⟨(R Z2000 u40 40),Z6018,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u53 Z2819 53),Z7119,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z440,(R (R (R Z4062 u15 15) u79 79) u91 91),Z440,Z440⟩,⟨Z1320,(R (R (R Z4946 u15 15) u79 79) u114 114),Z1320,Z1320⟩,⟨Z2210,Z6330,Z2210,Z2210⟩,⟨(R u57 Z3015 57),Z7419,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z670,(R Z4290 u114 114),Z670,Z670⟩,⟨Z1505,Z5070,Z1505,Z1505⟩,⟨(R u109 Z2429 109),Z6702,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3372,(R (R Z7632 u64 64) u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3649,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1058 117),(R (R (R Z4733 u15 15) u78 78) u79 79),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1834 4),(R Z5480 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2715 u114 114),Z6957,(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨Z277,Z3878,Z277,Z277⟩,⟨Z1179,(R Z4871 u78 78),Z1179,Z1179⟩,⟨(R u104 Z2059 104),Z6094,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R (R Z2880 u40 40) u64 64),Z7189,(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4096 u15 15) u79 79),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1348,(R (R Z4968 u15 15) u79 79),Z1348,Z1348⟩,⟨Z2242,Z6410,Z2242,Z2242⟩,⟨Z3087,(R (R Z7482 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4346 u91 91) u114 114),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1564,(R Z5182 u114 114),Z1564,Z1564⟩,⟨(R (R Z2479 u40 40) u64 64),Z6748,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3420,Z7688,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3750,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1100,(R (R Z4753 u78 78) u91 91),Z1100,Z1100⟩,⟨(R u117 Z1903 117),Z5688,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2738 117),Z6999,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z333 u79 79),(R Z3982 u78 78),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u96 Z1216 96),(R Z4902 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u104 Z2079 104),Z6170,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u57 Z2920 57),Z7248,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4126,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1418,(R (R Z5003 u15 15) u79 79),Z1418,Z1418⟩,⟨(R u106 Z2280 106),Z6493,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7518,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z892,Z4418,Z892,Z892⟩,⟨(R u96 Z1643 96),(R Z5219 u91 91),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6783,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3489,Z7759,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3568,(R (R Z7845 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R Z969 u91 91),Z4594,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1736 u42 42),(R Z5302 u114 114),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2660,(R (R Z6838 u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨(R u1 Z186 1),Z3806,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1124,(R Z4781 u78 78),Z1124,Z1124⟩,⟨(R u104 Z1962 104),Z5962,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u53 Z2763 53),Z7071,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4034 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1282 u91 91),(R (R Z4930 u15 15) u79 79),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2189,Z6266,Z2189,Z2189⟩,⟨(R u121 Z2976 121),(R (R Z7361 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z658,(R Z4230 u114 114),Z658,Z658⟩,⟨Z1476,(R (R (R Z5044 u15 15) u79 79) u114 114),Z1476,Z1476⟩,⟨(R (R Z2370 u42 42) u45 45),Z6634,(R (R Z2370 u42 42) u45 45),(R (R Z2370 u42 42) u45 45)⟩,⟨Z3331,(R (R Z7587 u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3606,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1008 68),(R Z4678 u114 114),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1805,Z5408,Z1805,Z1805⟩,⟨Z2681,Z6899,Z2681,Z2681⟩⟩,⟨⟨Z242,Z3859,Z242,Z242⟩,⟨Z1160,(R (R Z4820 u78 78) u114 114),Z1160,Z1160⟩,⟨(R u104 Z2007 104),Z6030,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u117 Z2833 117),(R (R Z7136 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4068 u15 15) u79 79),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1328,(R (R Z4951 u15 15) u79 79),Z1328,Z1328⟩,⟨Z2223,(R (R Z6346 u64 64) u128 128),Z2223,Z2223⟩,⟨(R u121 Z3036 121),Z7429,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z677,Z4302,Z677,Z677⟩,⟨(R u62 Z1509 62),Z5079,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u109 Z2438 109),Z6716,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3378,(R (R Z7642 u64 64) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3682,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1065 117),(R (R (R Z4737 u15 15) u78 78) u79 79),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1853 68),(R Z5502 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2721 53),Z6969,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z291,Z3882,Z291,Z291⟩,⟨Z1186,(R Z4885 u78 78),Z1186,Z1186⟩,⟨(R u104 Z2064 104),Z6110,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u104 Z2891 104),Z7198,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z546,(R (R Z4102 u15 15) u79 79),Z546,Z546⟩,⟨Z1363,(R (R Z4974 u15 15) u79 79),Z1363,Z1363⟩,⟨(R Z2266 u42 42),Z6434,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3094,(R (R Z7488 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z843 65),(R Z4365 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z5193 u91 91),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u104 Z2485 104),Z6755,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3427,(R (R Z7696 u64 64) u128 128),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3761,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1104,(R Z4761 u78 78),Z1104,Z1104⟩,⟨(R u117 (R u109 Z1911 109) 117),Z5701,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u117 Z2744 117),(R (R Z7008 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z3990 u78 78) u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1222 96),(R (R Z4907 u15 15) u79 79),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u57 Z2097 57),Z6194,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R u57 Z2929 57) u61 61),(R (R Z7277 u64 64) u128 128),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u68 Z586 68),Z4146,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1432 96),(R (R Z5008 u15 15) u79 79),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2287,Z6518,Z2287,Z2287⟩,⟨Z3231,Z7528,Z3231,Z3231⟩⟩,⟨⟨(R Z913 u114 114),Z4486,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u96 Z1653 96),Z5228,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2581,Z6793,Z2581,Z2581⟩,⟨Z3498,Z7766,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,(R (R Z7851 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u4 Z978 4),Z4604,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1765,(R Z5313 u91 91),Z1765,Z1765⟩,⟨Z2666,Z6846,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z206 65),Z3826,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1128,(R Z4792 u78 78),Z1128,Z1128⟩,⟨(R u104 Z1966 104),Z5978,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R Z2805 u114 114) u126 126),Z7082,(R (R Z2805 u114 114) u126 126),(R (R Z2805 u114 114) u126 126)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4046 u78 78),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1302,(R (R Z4934 u15 15) u79 79),Z1302,Z1302⟩,⟨Z2194,(R (R Z6290 u64 64) u128 128),Z2194,Z2194⟩,⟨(R u57 Z3001 57),(R (R Z7396 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z662,Z4242,Z662,Z662⟩,⟨Z1485,(R (R Z5050 u15 15) u79 79),Z1485,Z1485⟩,⟨(R u106 Z2385 106),(R (R Z6650 u64 64) u128 128),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3341,Z7594,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3632,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4692 u114 114),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1815,Z5414,Z1815,Z1815⟩,⟨Z2698,(R (R Z6916 u64 64) u128 128),Z2698,Z2698⟩⟩,⟨⟨Z249,Z3863,Z249,Z249⟩,⟨Z1164,(R Z4840 u78 78),Z1164,Z1164⟩,⟨(R u104 Z2011 104),Z6046,(R u104 Z2011 104),(R u104 Z2011 104)⟩,⟨(R u117 Z2843 117),(R (R Z7157 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4080 u15 15) u79 79),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1336,(R (R (R Z4957 u15 15) u79 79) u91 91),Z1336,Z1336⟩,⟨Z2233,Z6362,Z2233,Z2233⟩,⟨Z3052,Z7439,Z3052,Z3052⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4312,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u62 Z1519 62),(R Z5101 u91 91),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2452 u79 79),Z6733,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3386,Z7656,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3699,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1076,(R (R (R Z4744 u15 15) u78 78) u79 79),Z1076,Z1076⟩,⟨(R u68 Z1860 68),(R Z5526 u114 114),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2726 53),Z6980,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z306 u15 15),Z3886,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R Z1206 u32 32),(R (R Z4890 u78 78) u114 114),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u104 Z2068 104),Z6126,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z2898,Z7205,Z2898,Z2898⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4110 u15 15) u79 79),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1394,(R (R Z4991 u15 15) u79 79),Z1394,Z1394⟩,⟨(R u106 Z2270 106),Z6450,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3101 u128 128),Z7499,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z859,Z4374,Z859,Z859⟩,⟨Z1594,Z5199,Z1594,Z1594⟩,⟨Z2493,Z6764,Z2493,Z2493⟩,⟨Z3445,(R (R Z7729 u64 64) u128 128),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3776,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1110,(R Z4765 u78 78),Z1110,Z1110⟩,⟨Z1924,Z5811,Z1924,Z1924⟩,⟨(R u117 Z2751 117),(R (R Z7033 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4002 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1228 96),(R (R Z4914 u15 15) u79 79),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u106 Z2175 106),Z6217,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2936 121),(R (R Z7292 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4174,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1438 96),(R (R (R Z5023 u15 15) u79 79) u114 114),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u109 Z2330 109),Z6542,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7563 u64 64) u128 128),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z917,Z4494,Z917,Z917⟩,⟨(R (R u96 Z1657 96) u128 128),Z5251,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2623,Z6801,Z2623,Z2623⟩,⟨Z3531,(R (R Z7790 u64 64) u128 128),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3543,(R (R Z7814 u64 64) u128 128),(R u1 Z7 1)⟩,⟨Z947,Z4510,Z947,Z947⟩,⟨(R u1 Z1672 1),Z5263,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2646,Z6816,Z2646,Z2646⟩⟩,⟨⟨(R u68 Z171 68),Z3786,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1117,(R Z4772 u78 78),Z1117,Z1117⟩,⟨Z1944,(R Z5856 u114 114),Z1944,Z1944⟩,⟨(R u53 Z2756 53),(R (R Z7052 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4022 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1245 57),(R (R Z4920 u15 15) u79 79),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u106 Z2181 106),Z6234,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u62 (R u57 Z2947 57) 62),Z7323,(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨(R u109 Z645 109),Z4192,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R Z1469 u61 61),(R (R (R Z5036 u15 15) u79 79) u114 114),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),Z6562,(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7574,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3585,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z987 4),Z4620,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1782,Z5339,Z1782,Z1782⟩,⟨Z2671,(R (R Z6868 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z214 65),Z3833,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1143,(R Z4798 u78 78),Z1143,Z1143⟩,⟨Z1990,Z6002,Z1990,Z1990⟩,⟨(R u53 Z2810 53),(R (R Z7106 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4056 u15 15) u79 79),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1316,(R (R Z4941 u15 15) u79 79),Z1316,Z1316⟩,⟨Z2202,Z6310,Z2202,Z2202⟩,⟨(R u57 Z3012 57),(R (R Z7410 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z667,Z4266,Z667,Z667⟩,⟨(R Z1498 u125 125),Z5061,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2418,Z6690,Z2418,Z2418⟩,⟨Z3357,(R (R Z7617 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3642,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1038 53),Z4718,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1827 4),(R Z5453 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2710,(R (R Z6945 u64 64) u128 128),Z2710,Z2710⟩⟩,⟨⟨Z270,Z3875,Z270,Z270⟩,⟨Z1176,(R Z4848 u78 78),Z1176,Z1176⟩,⟨Z2029,Z6082,Z2029,Z2029⟩,⟨(R u117 Z2848 117),Z7175,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4093 u15 15) u79 79),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1343,(R (R (R Z4963 u15 15) u79 79) u91 91),Z1343,Z1343⟩,⟨(R Z2238 u105 105),Z6394,(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨(R Z3075 u64 64),(R (R Z7452 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z784 u32 32),(R Z4334 u91 91),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u96 Z1537 96),Z5114,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2467,Z6744,Z2467,Z2467⟩,⟨Z3415,(R (R Z7684 u64 64) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3729,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1093,(R (R (R Z4750 u15 15) u78 78) u79 79),Z1093,Z1093⟩,⟨(R u53 Z1874 53),Z5583,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2735 53),Z6990,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z329 u79 79),(R Z3978 u78 78),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1211,(R Z4897 u78 78),Z1211,Z1211⟩,⟨(R u104 Z2076 104),Z6158,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u57 Z2916 57),(R (R Z7237 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4120 u15 15) u79 79),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1404,(R (R Z4998 u15 15) u79 79),Z1404,Z1404⟩,⟨Z2276,Z6486,Z2276,Z2276⟩,⟨(R u62 Z3178 62),(R (R Z7511 u64 64) u128 128),(R u62 Z3178 62),(R u62 Z3178 62)⟩⟩,⟨⟨Z887,Z4402,Z887,Z887⟩,⟨(R u96 Z1637 96),Z5207,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6777,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3471,(R (R Z7747 u64 64) u128 128),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3550,(R (R Z7829 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z966,(R Z4532 u114 114),Z966,Z966⟩,⟨(R Z1706 u105 105),Z5295,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2656,(R (R Z6828 u64 64) u128 128),Z2656,Z2656⟩⟩,⟨⟨Z175,Z3794,Z175,Z175⟩,⟨Z1121,(R (R Z4778 u78 78) u114 114),Z1121,Z1121⟩,⟨(R u104 Z1954 104),Z5867,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u53 Z2760 53),Z7064,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),(R (R Z4028 u78 78) u114 114),(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨(R u121 Z1271 121),(R (R Z4925 u15 15) u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 (R Z2185 u105 105) 106),Z6250,(R u106 (R Z2185 u105 105) 106),(R u106 (R Z2185 u105 105) 106)⟩,⟨(R u62 (R u57 Z2953 57) 62),Z7343,(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨Z655,Z4206,Z655,Z655⟩,⟨(R Z1473 u61 61),(R (R Z5041 u15 15) u79 79),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2363,(R (R Z6597 u64 64) u128 128),Z2363,Z2363⟩,⟨(R Z3263 u125 125),Z7579,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3593,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1002 68),Z4658,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1799,(R Z5404 u114 114),Z1799,Z1799⟩,⟨Z2678,(R (R Z6882 u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨Z228,Z3841,Z228,Z228⟩,⟨Z1156,(R (R Z4808 u78 78) u91 91),Z1156,Z1156⟩,⟨(R Z2001 u40 40),Z6022,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u53 Z2820 53),(R (R Z7127 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z446,(R (R (R Z4063 u15 15) u79 79) u91 91),Z446,Z446⟩,⟨Z1322,(R (R Z4947 u15 15) u79 79),Z1322,Z1322⟩,⟨Z2220,Z6334,Z2220,Z2220⟩,⟨(R u121 Z3026 121),(R (R Z7422 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z671,(R Z4291 u114 114),Z671,Z671⟩,⟨Z1506,Z5072,Z1506,Z1506⟩,⟨(R u109 Z2430 109),(R (R Z6706 u64 64) u128 128),(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3373,Z7633,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3651,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1059 117),(R (R (R Z4734 u15 15) u78 78) u79 79),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1838 4),(R Z5493 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2716 u114 114),(R (R Z6958 u64 64) u128 128),(R Z2716 u114 114),(R Z2716 u114 114)⟩⟩,⟨⟨(R Z279 u78 78),Z3879,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1180,(R Z4875 u78 78),Z1180,Z1180⟩,⟨(R u104 Z2060 104),(R (R Z6098 u64 64) u128 128),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R Z2881 u64 64),Z7191,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z543 u91 91),(R (R (R Z4098 u15 15) u79 79) u114 114),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1349,(R (R Z4970 u15 15) u79 79),Z1349,Z1349⟩,⟨Z2247,Z6414,Z2247,Z2247⟩,⟨Z3088,Z7484,Z3088,Z3088⟩⟩,⟨⟨Z811,(R Z4350 u91 91),Z811,Z811⟩,⟨Z1566,Z5186,Z1566,Z1566⟩,⟨(R (R Z2480 u40 40) u64 64),Z6750,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3422,Z7689,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3756,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1101,(R Z4754 u78 78),Z1101,Z1101⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5689,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u117 Z2740 117),(R (R Z7000 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z334,(R Z3984 u78 78),Z334,Z334⟩,⟨(R u96 Z1217 96),(R (R Z4904 u15 15) u79 79),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u104 Z2080 104),Z6174,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u57 Z2922 57),Z7253,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4130 u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1419 u32 32),(R (R Z5005 u15 15) u79 79),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u106 Z2281 106),Z6494,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7520,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z895,Z4420,Z895,Z895⟩,⟨(R u96 Z1644 96),(R Z5221 u91 91),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6789,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3491,(R (R Z7762 u64 64) u128 128),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3570,(R (R Z7847 u64 64) u128 128),(R u1 Z16 1)⟩,⟨Z970,Z4596,Z970,Z970⟩,⟨(R u106 Z1743 106),Z5306,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2661,Z6839,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z193 1),Z3808,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1125,(R Z4783 u78 78),Z1125,Z1125⟩,⟨(R u104 Z1963 104),Z5966,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u117 Z2782 117),Z7072,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4035 u78 78),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1288,(R (R (R Z4931 u15 15) u79 79) u114 114),Z1288,Z1288⟩,⟨Z2190,Z6274,Z2190,Z2190⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R Z7369 u64 64) u128 128),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z659,(R Z4232 u114 114),Z659,Z659⟩,⟨Z1478,(R (R (R Z5046 u15 15) u79 79) u114 114),Z1478,Z1478⟩,⟨(R u109 (R u106 Z2375 106) 109),Z6638,(R u109 (R u106 Z2375 106) 109),(R u109 (R u106 Z2375 106) 109)⟩,⟨Z3335,Z7588,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3609,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1010 68),(R Z4682 u114 114),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1808,Z5409,Z1808,Z1808⟩,⟨Z2684,(R (R Z6900 u64 64) u128 128),Z2684,Z2684⟩⟩,⟨⟨Z243,Z3860,Z243,Z243⟩,⟨Z1161,(R Z4822 u78 78),Z1161,Z1161⟩,⟨(R u104 Z2008 104),Z6034,(R u104 Z2008 104),(R u104 Z2008 104)⟩,⟨(R u117 Z2834 117),(R (R Z7144 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z466 u42 42),(R (R Z4074 u15 15) u79 79),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1329,(R (R (R Z4952 u15 15) u79 79) u91 91),Z1329,Z1329⟩,⟨Z2224,Z6350,Z2224,Z2224⟩,⟨(R u121 Z3037 121),Z7430,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z758,Z4303,Z758,Z758⟩,⟨(R u62 Z1510 62),Z5081,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u109 Z2439 109),Z6719,(R u109 Z2439 109),(R u109 Z2439 109)⟩,⟨Z3382,Z7648,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3683,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1067 117),(R (R (R Z4739 u15 15) u78 78) u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1854 68),(R Z5505 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2722 53),(R (R Z6970 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3883,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1195,(R Z4886 u78 78),Z1195,Z1195⟩,⟨(R u104 Z2065 104),Z6114,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2892,(R (R Z7201 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4104 u15 15) u79 79),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1364,(R (R Z4975 u15 15) u79 79),Z1364,Z1364⟩,⟨Z2267,Z6438,Z2267,Z2267⟩,⟨Z3098,Z7491,Z3098,Z3098⟩⟩,⟨⟨(R u65 Z845 65),(R Z4366 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1581 96),Z5194,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2487,Z6759,Z2487,Z2487⟩,⟨Z3428,(R (R Z7704 u64 64) u128 128),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3762,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1105,(R (R Z4762 u78 78) u114 114),Z1105,Z1105⟩,⟨(R u117 Z1913 117),Z5706,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2745 117),(R (R Z7015 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z3992 u78 78) u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1223 96),(R (R Z4909 u15 15) u79 79),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R (R Z2105 u42 42) u45 45),Z6198,(R (R Z2105 u42 42) u45 45),(R (R Z2105 u42 42) u45 45)⟩,⟨(R u121 Z2930 121),(R (R Z7286 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4154,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1433 96),(R (R Z5009 u15 15) u79 79),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2293,Z6522,Z2293,Z2293⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7530 u64 64) u128 128),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z914 u114 114),Z4488,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5229 u114 114),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2582,Z6795,Z2582,Z2582⟩,⟨Z3501,(R (R Z7767 u64 64) u128 128),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3577,(R (R Z7852 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u4 Z980 4),Z4606,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1770,(R Z5322 u91 91),Z1770,Z1770⟩,⟨Z2667,(R (R Z6847 u64 64) u128 128),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z207 65),Z3827,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1129,(R (R Z4793 u78 78) u114 114),Z1129,Z1129⟩,⟨Z1968,Z5982,Z1968,Z1968⟩,⟨Z2806,Z7084,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4050 u15 15) u79 79),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1305,(R (R Z4936 u15 15) u79 79),Z1305,Z1305⟩,⟨Z2195,Z6294,Z2195,Z2195⟩,⟨(R u57 Z3002 57),(R (R Z7397 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z663,Z4250,Z663,Z663⟩,⟨Z1487,(R (R Z5051 u15 15) u79 79),Z1487,Z1487⟩,⟨Z2401,Z6674,Z2401,Z2401⟩,⟨Z3351,(R (R Z7596 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3633,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1016 68),Z4694,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1816,(R Z5419 u91 91),Z1816,Z1816⟩,⟨Z2699,(R (R Z6931 u64 64) u128 128),Z2699,Z2699⟩⟩,⟨⟨Z250,Z3866,Z250,Z250⟩,⟨Z1165,(R (R Z4843 u78 78) u114 114),Z1165,Z1165⟩,⟨(R u104 Z2012 104),Z6050,(R u104 Z2012 104),(R u104 Z2012 104)⟩,⟨(R u117 Z2844 117),(R (R Z7166 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4085 u15 15) u79 79),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1337,(R (R (R Z4959 u15 15) u79 79) u91 91),Z1337,Z1337⟩,⟨Z2234,Z6366,Z2234,Z2234⟩,⟨Z3068,Z7440,Z3068,Z3068⟩⟩,⟨⟨(R Z780 u15 15),(R Z4314 u91 91),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u62 Z1520 62),Z5103,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2454,Z6734,Z2454,Z2454⟩,⟨Z3388,(R (R Z7659 u64 64) u128 128),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3719,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1079,(R (R (R (R Z4745 u15 15) u78 78) u79 79) u114 114),Z1079,Z1079⟩,⟨(R u104 (R u68 Z1862 68) 104),Z5535,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u53 Z2728 53),(R (R Z6981 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z310,Z3963,Z310,Z310⟩,⟨(R Z1207 u32 32),(R (R Z4891 u78 78) u114 114),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u104 Z2070 104),Z6130,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u104 Z2901 104),(R (R Z7214 u64 64) u128 128),(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4112 u15 15) u79 79),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1396,(R (R Z4993 u15 15) u79 79),Z1396,Z1396⟩,⟨(R u106 Z2271 106),Z6454,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3102,(R (R Z7500 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨Z864,Z4378,Z864,Z864⟩,⟨(R (R Z1605 u79 79) u91 91),Z5201,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u104 Z2495 104),Z6767,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3446,(R (R Z7731 u64 64) u128 128),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3778,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1113,(R Z4767 u78 78),Z1113,Z1113⟩,⟨Z1929,(R Z5838 u114 114),Z1929,Z1929⟩,⟨(R (R u117 Z2752 117) u125 125),(R (R Z7035 u64 64) u128 128),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4004 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1231,(R (R (R Z4915 u15 15) u79 79) u114 114),Z1231,Z1231⟩,⟨(R u106 Z2176 106),Z6218,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2938 121),Z7295,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z595,Z4178,Z595,Z595⟩,⟨(R u96 Z1439 96),(R (R Z5024 u15 15) u79 79),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u109 Z2336 109),Z6550,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨(R Z3237 u61 61),(R (R Z7565 u64 64) u128 128),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z926,Z4496,Z926,Z926⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5252 u114 114),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2634,(R (R Z6805 u64 64) u128 128),Z2634,Z2634⟩,⟨Z3534,(R (R Z7793 u64 64) u128 128),Z3534,Z3534⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3545,(R (R Z7816 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z950,Z4518,Z950,Z950⟩,⟨(R u1 Z1674 1),(R Z5279 u114 114),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2647,(R (R Z6817 u64 64) u128 128),Z2647,Z2647⟩⟩,⟨⟨(R u68 Z172 68),Z3787,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1118,(R Z4773 u78 78),Z1118,Z1118⟩,⟨(R Z1945 u40 40),(R Z5859 u114 114),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u53 Z2757 53),Z7053,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),(R Z4024 u78 78),(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨(R u57 Z1248 57),(R (R Z4921 u15 15) u79 79),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2182 106),Z6238,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z2948 57),(R (R Z7331 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4194 u91 91),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1470 u61 61),(R (R Z5037 u15 15) u79 79),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R Z6565 u64 64) u128 128),(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7576,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3586,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z989 4),(R Z4650 u114 114),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1787,Z5398,Z1787,Z1787⟩,⟨Z2672,(R (R Z6877 u64 64) u128 128),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z218 65),Z3835,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1146,(R (R Z4799 u78 78) u91 91),Z1146,Z1146⟩,⟨Z1995,Z6010,Z1995,Z1995⟩,⟨(R u53 Z2817 53),(R (R Z7117 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4058 u15 15) u79 79),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1317,(R (R Z4943 u15 15) u79 79),Z1317,Z1317⟩,⟨Z2204,Z6314,Z2204,Z2204⟩,⟨(R u57 Z3013 57),Z7414,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z668,Z4270,Z668,Z668⟩,⟨(R Z1499 u125 125),Z5066,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2423 u15 15) u45 45),Z6694,(R (R Z2423 u15 15) u45 45),(R (R Z2423 u15 15) u45 45)⟩,⟨Z3359,(R (R Z7626 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3644,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1053 117),Z4726,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1828 4),(R Z5463 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2713 u114 114),Z6946,(R Z2713 u114 114),(R Z2713 u114 114)⟩⟩,⟨⟨(R Z275 u78 78),Z3876,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1177,(R Z4852 u78 78),Z1177,Z1177⟩,⟨(R u104 Z2057 104),Z6086,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨Z2857,Z7179,Z2857,Z2857⟩⟩,⟨⟨Z517,(R (R Z4094 u15 15) u79 79),Z517,Z517⟩,⟨Z1346,(R (R (R Z4965 u15 15) u79 79) u91 91),Z1346,Z1346⟩,⟨(R Z2239 u105 105),(R (R Z6398 u64 64) u128 128),(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨Z3076,(R (R Z7460 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R u96 Z803 96),(R Z4342 u91 91),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R (R Z1551 u78 78) u126 126),Z5174,(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨(R (R Z2475 u40 40) u64 64),Z6746,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3417,(R (R Z7686 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3732,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1097,(R Z4751 u78 78),Z1097,Z1097⟩,⟨(R Z1893 u45 45),Z5585,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z6991 u64 64) u128 128),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨Z330,(R Z3980 u78 78),Z330,Z330⟩,⟨Z1212,(R Z4898 u78 78),Z1212,Z1212⟩,⟨(R u104 Z2077 104),Z6162,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u57 Z2917 57),Z7238,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4122,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1409,(R (R Z4999 u15 15) u79 79),Z1409,Z1409⟩,⟨Z2278,(R (R Z6489 u64 64) u128 128),Z2278,Z2278⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7512,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z888,Z4406,Z888,Z888⟩,⟨(R u96 Z1638 96),(R Z5215 u91 91),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6778 u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3472,Z7750,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3563,(R (R Z7831 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R Z967 u91 91),Z4538,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1712,Z5297,Z1712,Z1712⟩,⟨Z2658,Z6829,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z176 1),Z3801,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1122,(R Z4779 u78 78),Z1122,Z1122⟩,⟨Z1959,Z5954,Z1959,Z1959⟩,⟨(R u62 (R u53 Z2761 53) 62),Z7066,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨Z387,(R Z4031 u78 78),Z387,Z387⟩,⟨(R u121 Z1279 121),(R (R Z4926 u15 15) u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 (R Z2186 u105 105) 106),Z6254,(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨(R u57 Z2955 57),(R (R Z7352 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z656,Z4226,Z656,Z656⟩,⟨Z1474,(R (R (R Z5042 u15 15) u79 79) u114 114),Z1474,Z1474⟩,⟨(R u62 Z2364 62),(R (R Z6598 u64 64) u128 128),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3317,Z7584,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3594,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1004 68),(R Z4674 u114 114),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1802,(R Z5405 u114 114),Z1802,Z1802⟩,⟨Z2679,(R (R Z6883 u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨Z236,Z3854,Z236,Z236⟩,⟨Z1157,(R (R Z4810 u78 78) u91 91),Z1157,Z1157⟩,⟨(R u104 Z2004 104),(R (R Z6025 u64 64) u128 128),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u53 Z2821 53),Z7128,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z461,(R (R (R Z4064 u15 15) u79 79) u91 91),Z461,Z461⟩,⟨Z1325,(R (R Z4948 u15 15) u79 79),Z1325,Z1325⟩,⟨Z2221,Z6338,Z2221,Z2221⟩,⟨(R u121 Z3027 121),Z7423,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z672,Z4294,Z672,Z672⟩,⟨(R u62 Z1507 62),Z5074,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2433,(R (R Z6710 u64 64) u128 128),Z2433,Z2433⟩,⟨Z3375,Z7639,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3670,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1062 117),(R (R (R Z4735 u15 15) u78 78) u79 79),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1848 68),(R (R Z5498 u91 91) u114 114),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2717,Z6961,Z2717,Z2717⟩⟩,⟨⟨(R Z280 u78 78),Z3880,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1181,(R (R Z4883 u78 78) u114 114),Z1181,Z1181⟩,⟨(R u104 Z2061 104),Z6102,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R (R Z2883 u40 40) u64 64),Z7193,(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R (R Z4100 u15 15) u79 79) u114 114),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1358,(R (R Z4972 u15 15) u79 79),Z1358,Z1358⟩,⟨Z2248,Z6422,Z2248,Z2248⟩,⟨Z3092,(R (R Z7485 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u1 Z814 1),(R Z4354 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1568,Z5189,Z1568,Z1568⟩,⟨Z2481,Z6751,Z2481,Z2481⟩,⟨Z3424,Z7690,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3758,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1102,(R Z4756 u78 78),Z1102,Z1102⟩,⟨(R u117 Z1907 117),(R Z5697 u114 114),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2741 117),Z7005,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z3986 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1219 96),(R (R Z4905 u15 15) u79 79),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u104 Z2081 104),Z6182,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u57 Z2926 57),(R (R Z7256 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4134,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1420 u32 32),(R (R (R Z5006 u15 15) u79 79) u114 114),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u106 Z2282 106),Z6498,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7521 u64 64) u128 128),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z901,Z4470,Z901,Z901⟩,⟨(R u96 Z1646 96),Z5223,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6791,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3493,Z7764,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3572,(R (R Z7848 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u4 Z973 4),(R Z4598 u114 114),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u106 Z1749 106),Z5309,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2662,Z6844,Z2662,Z2662⟩⟩,⟨⟨Z199,Z3809,Z199,Z199⟩,⟨Z1126,(R (R Z4784 u78 78) u91 91),Z1126,Z1126⟩,⟨(R u104 Z1964 104),Z5970,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u117 Z2783 117),Z7078,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4038 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1299,(R (R Z4932 u15 15) u79 79),Z1299,Z1299⟩,⟨Z2191,Z6278,Z2191,Z2191⟩,⟨Z2999,(R (R Z7391 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z660,Z4234,Z660,Z660⟩,⟨Z1479,(R (R Z5047 u15 15) u79 79),Z1479,Z1479⟩,⟨(R u109 Z2376 109),Z6642,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨Z3337,Z7589,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z35,Z3613,Z35,Z35⟩,⟨(R u68 Z1012 68),(R Z4683 u114 114),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1813,Z5411,Z1813,Z1813⟩,⟨Z2690,Z6903,Z2690,Z2690⟩⟩,⟨⟨Z244,Z3861,Z244,Z244⟩,⟨Z1162,(R Z4823 u78 78),Z1162,Z1162⟩,⟨(R u104 Z2009 104),Z6038,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u117 Z2835 117),Z7145,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z469,(R (R Z4076 u15 15) u79 79),Z469,Z469⟩,⟨Z1331,(R (R (R Z4954 u15 15) u79 79) u91 91),Z1331,Z1331⟩,⟨Z2225,Z6354,Z2225,Z2225⟩,⟨(R u121 Z3039 121),(R (R Z7433 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z771,Z4309,Z771,Z771⟩,⟨Z1517,Z5087,Z1517,Z1517⟩,⟨(R u109 Z2441 109),(R (R Z6730 u64 64) u128 128),(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3384,Z7649,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3684,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1069 117),(R (R (R Z4740 u15 15) u78 78) u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u104 (R u68 Z1857 68) 104),(R Z5507 u91 91),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u53 Z2724 53),Z6977,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3884,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1198,(R Z4888 u78 78),Z1198,Z1198⟩,⟨(R u104 Z2066 104),Z6118,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u104 Z2895 104),Z7202,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4106 u15 15) u79 79),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1365,(R (R Z4976 u15 15) u79 79),Z1365,Z1365⟩,⟨(R Z2268 u42 42),Z6442,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R Z3099 u128 128),Z7492,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4367 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 Z1583 96),Z5196,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u104 Z2489 104),Z6761,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3430,(R (R Z7726 u64 64) u128 128),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3763,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1107,(R Z4763 u78 78),Z1107,Z1107⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5804 u114 114),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u117 Z2747 117),(R (R Z7021 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z3994 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1224,(R (R Z4910 u15 15) u79 79),Z1224,Z1224⟩,⟨(R u106 Z2173 106),Z6206,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2932 121),(R (R Z7289 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4166 u114 114),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1435,(R (R Z5011 u15 15) u79 79),Z1435,Z1435⟩,⟨(R u109 Z2323 109),(R (R Z6530 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7538 u64 64) u128 128),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z915 u114 114),(R Z4490 u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R u96 Z1655 96) u128 128),Z5232,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2585,Z6796,Z2585,Z2585⟩,⟨Z3503,(R (R Z7768 u64 64) u128 128),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3579,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z982 4),Z4610,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1771,(R Z5326 u91 91),Z1771,Z1771⟩,⟨Z2668,(R (R Z6855 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z208 65),Z3828,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1134,(R Z4794 u78 78),Z1134,Z1134⟩,⟨Z1970,Z5986,Z1970,Z1970⟩,⟨(R u53 Z2807 53),Z7086,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4052 u15 15) u79 79),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1310,(R (R (R Z4937 u15 15) u79 79) u91 91),Z1310,Z1310⟩,⟨Z2196,Z6298,Z2196,Z2196⟩,⟨(R u57 Z3003 57),Z7398,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z664,Z4252,Z664,Z664⟩,⟨(R Z1495 u125 125),(R (R Z5053 u15 15) u79 79),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2406,Z6678,Z2406,Z2406⟩,⟨Z3352,Z7597,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3637,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1023,Z4698,Z1023,Z1023⟩,⟨Z1817,(R Z5424 u91 91),Z1817,Z1817⟩,⟨Z2700,Z6934,Z2700,Z2700⟩⟩,⟨⟨Z251,Z3868,Z251,Z251⟩,⟨Z1166,(R Z4844 u78 78),Z1166,Z1166⟩,⟨(R u104 Z2013 104),Z6058,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u117 Z2845 117),(R (R Z7169 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4086 u15 15) u79 79),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1338,(R (R (R (R Z4960 u15 15) u79 79) u91 91) u114 114),Z1338,Z1338⟩,⟨Z2235,Z6382,Z2235,Z2235⟩,⟨Z3072,(R (R Z7443 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z4322 u91 91),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u96 Z1527 96),Z5108,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2455,Z6737,Z2455,Z2455⟩,⟨Z3390,(R (R Z7666 u64 64) u128 128),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3725,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1087,(R (R (R Z4746 u15 15) u78 78) u79 79),Z1087,Z1087⟩,⟨(R u104 (R u68 Z1863 68) 104),Z5568,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u53 Z2729 53),Z6982,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z317,(R (R (R Z3974 u15 15) u78 78) u79 79),Z317,Z317⟩,⟨(R Z1208 u32 32),(R (R Z4893 u78 78) u114 114),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u104 Z2071 104),Z6142,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u104 Z2904 104),Z7217,(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4117 u15 15) u79 79),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1397,(R (R Z4995 u15 15) u79 79),Z1397,Z1397⟩,⟨(R u106 Z2272 106),Z6474,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3103 u128 128),Z7501,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z869,Z4386,Z869,Z869⟩,⟨(R u96 Z1633 96),(R Z5202 u114 114),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u104 Z2498 104),Z6768,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3456,(R (R Z7732 u64 64) u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3780,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1114,(R Z4768 u78 78),Z1114,Z1114⟩,⟨Z1931,(R Z5839 u114 114),Z1931,Z1931⟩,⟨Z2753,(R (R Z7036 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z366 68),(R Z4006 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1235,(R (R Z4916 u15 15) u79 79),Z1235,Z1235⟩,⟨(R u106 Z2177 106),Z6222,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2943 121),Z7297,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z599,Z4186,Z599,Z599⟩,⟨(R Z1444 u91 91),(R (R Z5025 u15 15) u79 79),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R (R u109 (R Z2342 u105 105) 109) u125 125),Z6553,(R (R u109 (R Z2342 u105 105) 109) u125 125),(R (R u109 (R Z2342 u105 105) 109) u125 125)⟩,⟨Z3254,(R (R Z7566 u64 64) u128 128),Z3254,Z3254⟩⟩,⟨⟨Z935,Z4498,Z935,Z935⟩,⟨Z1659,Z5259,Z1659,Z1659⟩,⟨Z2635,Z6808,Z2635,Z2635⟩,⟨Z3538,(R (R Z7795 u64 64) u128 128),Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3546,Z7824,(R u1 Z9 1)⟩,⟨Z956,Z4526,Z956,Z956⟩,⟨(R u65 Z1689 65),(R Z5292 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2648,Z6819,Z2648,Z2648⟩⟩,⟨⟨(R u68 Z173 68),Z3789,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1119,(R Z4775 u78 78),Z1119,Z1119⟩,⟨(R Z1948 u40 40),(R Z5861 u114 114),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u62 (R u53 Z2758 53) 62),Z7057,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4026 u78 78) u114 114),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1268 121),(R (R (R Z4922 u15 15) u79 79) u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 (R Z2183 u105 105) 106),Z6242,(R u106 (R Z2183 u105 105) 106),(R u106 (R Z2183 u105 105) 106)⟩,⟨(R u57 Z2950 57),Z7333,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z653,(R Z4196 u91 91),Z653,Z653⟩,⟨(R Z1471 u61 61),(R (R Z5038 u15 15) u79 79),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2348,(R (R Z6566 u64 64) u128 128),Z2348,Z2348⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7577 u64 64) u128 128),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3589,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z990 4),(R Z4652 u114 114),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1789,Z5402,Z1789,Z1789⟩,⟨Z2675,Z6879,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z219 65),Z3837,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1151,(R (R Z4804 u78 78) u91 91),Z1151,Z1151⟩,⟨(R Z1998 u40 40),Z6014,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u53 Z2818 53),Z7118,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z436 u105 105),(R (R Z4060 u15 15) u79 79),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨Z1319,(R (R Z4945 u15 15) u79 79),Z1319,Z1319⟩,⟨Z2207,Z6322,Z2207,Z2207⟩,⟨(R u57 Z3014 57),Z7418,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z669,Z4278,Z669,Z669⟩,⟨Z1500,(R Z5067 u114 114),Z1500,Z1500⟩,⟨(R u109 Z2428 109),(R (R Z6698 u64 64) u128 128),(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3368,(R (R Z7629 u64 64) u128 128),Z3368,Z3368⟩⟩⟩,⟨⟨⟨Z88,Z3647,Z88,Z88⟩,⟨(R u117 Z1056 117),Z4728,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1833 4),(R Z5476 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2714 u114 114),Z6952,(R Z2714 u114 114),(R Z2714 u114 114)⟩⟩,⟨⟨(R Z276 u78 78),Z3877,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1178,(R Z4855 u78 78),Z1178,Z1178⟩,⟨(R u104 Z2058 104),Z6090,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z2859,(R (R Z7187 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4095 u15 15) u79 79),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1347,(R (R Z4967 u15 15) u79 79),Z1347,Z1347⟩,⟨(R Z2241 u105 105),Z6402,(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨Z3086,(R (R Z7473 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R u96 Z804 96),(R Z4344 u91 91),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1553,Z5177,Z1553,Z1553⟩,⟨(R (R Z2478 u40 40) u64 64),(R (R Z6747 u64 64) u128 128),(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3418,(R (R Z7687 u64 64) u128 128),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3749,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1098,(R Z4752 u78 78),Z1098,Z1098⟩,⟨(R u117 Z1900 117),(R Z5687 u114 114),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2737 117),Z6997,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z332 u79 79),(R Z3981 u78 78),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u96 Z1213 96),(R Z4900 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u104 Z2078 104),(R (R Z6166 u64 64) u128 128),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u57 Z2918 57),(R (R Z7247 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4124,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1415 u32 32),(R (R Z5001 u15 15) u79 79),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u106 Z2279 106),(R (R Z6490 u64 64) u128 128),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z7513,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z891,Z4410,Z891,Z891⟩,⟨(R u96 Z1640 96),(R (R Z5216 u91 91) u114 114),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6781,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3488,(R (R Z7753 u64 64) u128 128),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3566,(R (R Z7832 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R Z968 u91 91),Z4542,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z1734 u42 42),(R Z5300 u114 114),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2659,Z6835,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z180 1),Z3803,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1123,(R Z4780 u78 78),Z1123,Z1123⟩,⟨(R u104 Z1961 104),Z5958,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u62 (R u53 Z2762 53) 62),(R (R Z7067 u64 64) u128 128),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4032 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),(R (R Z4928 u15 15) u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 (R Z2187 u105 105) 106),Z6258,(R u106 (R Z2187 u105 105) 106),(R u106 (R Z2187 u105 105) 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7358,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z657,Z4228,Z657,Z657⟩,⟨Z1475,(R (R (R Z5043 u15 15) u79 79) u114 114),Z1475,Z1475⟩,⟨(R u62 Z2368 62),(R (R Z6626 u64 64) u128 128),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3319,Z7586,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3596,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1006 68),(R Z4676 u114 114),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1803,(R Z5407 u114 114),Z1803,Z1803⟩,⟨Z2680,Z6894,Z2680,Z2680⟩⟩,⟨⟨Z237,Z3858,Z237,Z237⟩,⟨Z1158,(R Z4819 u78 78),Z1158,Z1158⟩,⟨(R u104 Z2005 104),(R (R Z6026 u64 64) u128 128),(R u104 Z2005 104),(R u104 Z2005 104)⟩,⟨(R u53 Z2822 53),Z7133,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4066 u15 15) u79 79),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1326,(R (R Z4949 u15 15) u79 79),Z1326,Z1326⟩,⟨Z2222,Z6342,Z2222,Z2222⟩,⟨(R u121 Z3028 121),Z7424,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z676,Z4298,Z676,Z676⟩,⟨Z1508,Z5077,Z1508,Z1508⟩,⟨Z2435,Z6714,Z2435,Z2435⟩,⟨Z3376,Z7641,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3675,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1064 117),(R (R (R (R Z4736 u15 15) u78 78) u79 79) u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u104 (R u68 Z1851 68) 104),(R Z5499 u91 91),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R Z2718 u114 114),Z6967,(R Z2718 u114 114),(R Z2718 u114 114)⟩⟩,⟨⟨Z281,Z3881,Z281,Z281⟩,⟨Z1182,(R Z4884 u78 78),Z1182,Z1182⟩,⟨(R u104 Z2062 104),Z6106,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R (R Z2885 u40 40) u64 64),Z7197,(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4101 u15 15) u79 79),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1361,(R (R (R Z4973 u15 15) u79 79) u114 114),Z1361,Z1361⟩,⟨(R Z2264 u42 42),Z6430,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3093,(R (R Z7487 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z840 65),(R Z4358 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1571,Z5191,Z1571,Z1571⟩,⟨(R u104 Z2482 104),Z6754,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3425,Z7693,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3759,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1103,(R Z4757 u78 78),Z1103,Z1103⟩,⟨(R u117 Z1909 117),Z5698,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2742 117),Z7007,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z3988 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1221,(R (R (R Z4906 u15 15) u79 79) u91 91),Z1221,Z1221⟩,⟨(R u104 Z2082 104),Z6190,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u57 Z2927 57),(R (R Z7264 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4142,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1431 96),(R (R Z5007 u15 15) u79 79),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u106 Z2284 106),Z6514,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3211,Z7522,Z3211,Z3211⟩⟩,⟨⟨Z911,Z4478,Z911,Z911⟩,⟨(R u96 Z1649 96),Z5226,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2576,(R (R Z6792 u64 64) u128 128),Z2576,Z2576⟩,⟨Z3495,(R (R Z7765 u64 64) u128 128),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3574,(R (R Z7850 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u4 Z976 4),(R Z4600 u114 114),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1761 u114 114),Z5311,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2665,Z6845,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z202 65),Z3823,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1127,(R Z4787 u78 78),Z1127,Z1127⟩,⟨(R u104 Z1965 104),Z5974,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u117 Z2789 117),(R (R Z7081 u64 64) u128 128),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4040 u78 78),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1300,(R (R Z4933 u15 15) u79 79),Z1300,Z1300⟩,⟨Z2193,Z6286,Z2193,Z2193⟩,⟨(R u57 Z3000 57),(R (R Z7394 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z661,Z4238,Z661,Z661⟩,⟨Z1481,(R (R Z5048 u15 15) u79 79),Z1481,Z1481⟩,⟨(R u109 (R u106 Z2379 106) 109),Z6646,(R u109 (R u106 Z2379 106) 109),(R u109 (R u106 Z2379 106) 109)⟩,⟨Z3339,Z7593,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3620,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4690 u114 114),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1814,Z5412,Z1814,Z1814⟩,⟨Z2697,Z6910,Z2697,Z2697⟩⟩,⟨⟨Z248,Z3862,Z248,Z248⟩,⟨Z1163,(R Z4825 u78 78),Z1163,Z1163⟩,⟨(R u104 Z2010 104),Z6042,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u117 Z2836 117),Z7150,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u106 Z470 106),(R (R Z4078 u15 15) u79 79),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1335,(R (R (R Z4955 u15 15) u79 79) u91 91),Z1335,Z1335⟩,⟨Z2232,Z6358,Z2232,Z2232⟩,⟨(R Z3050 u91 91),Z7434,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨Z773,Z4310,Z773,Z773⟩,⟨(R u62 Z1518 62),(R Z5088 u91 91),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2444,Z6732,Z2444,Z2444⟩,⟨Z3385,(R (R Z7651 u64 64) u128 128),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3686,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1070,(R (R (R Z4742 u15 15) u78 78) u79 79),Z1070,Z1070⟩,⟨(R u68 Z1859 68),Z5525,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2725 53),Z6978,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z304,Z3885,Z304,Z304⟩,⟨(R Z1203 u32 32),(R (R Z4889 u78 78) u114 114),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u104 Z2067 104),Z6122,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u104 Z2897 104),Z7204,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4108 u15 15) u79 79),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1367,(R (R Z4978 u15 15) u79 79),Z1367,Z1367⟩,⟨(R u106 Z2269 106),(R (R Z6446 u64 64) u128 128),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z3100 u128 128),Z7494,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4368 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u96 Z1588 96),Z5197,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u104 Z2491 104),(R (R Z6763 u64 64) u128 128),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3441,Z7728,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3775,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1108,(R Z4764 u78 78),Z1108,Z1108⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5808,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u117 Z2748 117),(R (R Z7030 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z3996 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1226 96),(R (R Z4912 u15 15) u79 79),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u106 Z2174 106),Z6214,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2934 121),(R (R Z7291 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4170,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1436,(R (R Z5022 u15 15) u79 79),Z1436,Z1436⟩,⟨(R u109 Z2325 109),Z6534,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7562,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z916 u114 114),(R Z4492 u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R (R u96 Z1656 96) u128 128),Z5234,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2613,Z6798,Z2613,Z2613⟩,⟨Z3527,(R (R Z7781 u64 64) u128 128),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3582,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z984 4),Z4612,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1773,Z5333,Z1773,Z1773⟩,⟨Z2669,Z6858,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z212 65),Z3829,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1135,(R Z4795 u78 78),Z1135,Z1135⟩,⟨Z1975,Z5990,Z1975,Z1975⟩,⟨(R u53 Z2808 53),Z7098,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4054 u15 15) u79 79),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1311,(R (R Z4938 u15 15) u79 79),Z1311,Z1311⟩,⟨Z2198,Z6302,Z2198,Z2198⟩,⟨(R u57 Z3010 57),Z7399,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z665,(R Z4254 u91 91),Z665,Z665⟩,⟨(R Z1496 u125 125),(R (R Z5055 u15 15) u79 79),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2407,Z6682,Z2407,Z2407⟩,⟨Z3353,Z7601,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3639,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1027 53),Z4706,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1818,(R Z5428 u91 91),Z1818,Z1818⟩,⟨Z2701,Z6941,Z2701,Z2701⟩⟩,⟨⟨Z254,Z3873,Z254,Z254⟩,⟨Z1169,(R Z4845 u78 78),Z1169,Z1169⟩,⟨Z2014,Z6062,Z2014,Z2014⟩,⟨(R u117 Z2846 117),(R (R Z7171 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z493,(R (R Z4087 u15 15) u79 79),Z493,Z493⟩,⟨Z1339,(R (R (R Z4961 u15 15) u79 79) u91 91),Z1339,Z1339⟩,⟨(R Z2236 u105 105),Z6386,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨(R Z3073 u64 64),Z7449,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z4324 u91 91),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R u96 Z1528 96),Z5111,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2458,Z6738,Z2458,Z2458⟩,⟨Z3412,(R (R Z7672 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3726,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1088,(R (R (R Z4747 u15 15) u78 78) u79 79),Z1088,Z1088⟩,⟨(R u68 Z1864 68),Z5571,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2731 53),Z6985,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z323,(R (R (R Z3975 u15 15) u78 78) u79 79),Z323,Z323⟩,⟨Z1209,(R Z4894 u78 78),Z1209,Z1209⟩,⟨(R u104 Z2072 104),Z6150,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R Z2907 u128 128),Z7220,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4118 u15 15) u79 79),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1398,(R (R (R Z4996 u15 15) u79 79) u114 114),Z1398,Z1398⟩,⟨Z2273,Z6478,Z2273,Z2273⟩,⟨(R Z3104 u128 128),Z7508,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z882,Z4394,Z882,Z882⟩,⟨(R u96 Z1634 96),Z5203,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R Z2503 u128 128),Z6769,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3469,(R (R Z7740 u64 64) u128 128),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3783,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1115,(R (R Z4769 u78 78) u91 91),Z1115,Z1115⟩,⟨Z1933,Z5843,Z1933,Z1933⟩,⟨(R u53 Z2754 53),Z7038,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),(R Z4014 u78 78),(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨(R u57 Z1239 57),(R (R Z4917 u15 15) u79 79),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2178 106),Z6226,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R Z7306 u64 64) u128 128),(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩⟩,⟨⟨(R (R Z621 u15 15) u45 45),Z4188,(R (R Z621 u15 15) u45 45),(R (R Z621 u15 15) u45 45)⟩,⟨Z1447,(R (R Z5026 u15 15) u79 79),Z1447,Z1447⟩,⟨(R (R u109 (R Z2344 u105 105) 109) u125 125),Z6554,(R (R u109 (R Z2344 u105 105) 109) u125 125),(R (R u109 (R Z2344 u105 105) 109) u125 125)⟩,⟨Z3256,Z7567,Z3256,Z3256⟩⟩,⟨⟨Z938,Z4502,Z938,Z938⟩,⟨(R u1 Z1663 1),Z5261,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2639,Z6809,Z2639,Z2639⟩,⟨Z3539,(R (R Z7796 u64 64) u128 128),Z3539,Z3539⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39325 ok39325)
