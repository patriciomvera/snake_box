import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s37326 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178761) (lf 1153011674492731412) (lf 90117)) (node (lf 88859811120685952419553286) (lf 139646903238708) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 47834057990211) (lf 1144014369366392884) (lf 47834057990211) (lf 47834057990211)) (node (lf 1908841) (lf 140754333827084) (lf 1908841) (lf 1908841))) (node (node (lf 1646745) (lf 3473719) (lf 999895880608120864) (lf 1646745)) (node (lf 26941189349391) (lf 1035947767908483077) (lf 26941189349391) (lf 26941189349391)) (node (lf 1062962225558880396) (lf 1080963973643878454) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9224444023323630321834) (lf 124806381305888) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5570256915) (lf 3514795) (lf 1153035866164822072) (lf 5570256915)) (node (lf 93091568025198314593337364) (lf 126454441230388) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215151126) (lf 9298276008120105762874) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 679987) (lf 1022421581366280248) (lf 679987) (lf 679987))) (node (node (lf 14698111123) (lf 136348502523909) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860085) (lf 1144046257351671920) (lf 68723570860085) (lf 68723570860085)) (node (lf 52232909938767) (lf 9150611998930776129622) (lf 52232909938767) (lf 52232909938767)) (node (lf 9445854497302812360920) (lf 1152999579327774732) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 1335431) (lf 3293455) (lf 6789140491931134230550) (lf 1335431)) (node (lf 2751782949) (lf 918836583665713157) (lf 2751782949) (lf 2751782949)) (node (lf 5436416071) (lf 119852807864372) (lf 5436416071) (lf 5436416071)) (node (lf 108807751488355205353373736) (lf 1044959917650018318) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1155085) (lf 3162431) (lf 140751447654432) (lf 1155085)) (node (lf 105015105872015) (lf 1144039658604183652) (lf 105015105872015) (lf 105015105872015)) (node (lf 62127843434513) (lf 9150611981338590085174) (lf 62127843434513) (lf 62127843434513)) (node (lf 2072813) (lf 122052435230752) (lf 2072813) (lf 2072813))) (node (node (lf 1253525) (lf 3391851) (lf 140752387293244) (lf 1253525)) (node (lf 135802102669463) (lf 102265185222714) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061571222) (lf 9371909871923351961676) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9224480056518695862450) (lf 114355853721660) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 87421577519247) (lf 119857371365381) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325175) (lf 819750794927980590) (lf 17114325175) (lf 17114325175)) (node (lf 1144036915530088606) (lf 9371972930014716657754) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 14020088513050675347516) (lf 8560172032700990390284) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1613957) (lf 3178785) (lf 891795194289553430) (lf 1613957)) (node (lf 15637749925) (lf 981896874993221637) (lf 15637749925) (lf 15637749925)) (node (lf 14564335817) (lf 1080989262411497524) (lf 14564335817) (lf 14564335817)) (node (lf 9150666052579048063144) (lf 140752723279892) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 96217938927759) (lf 3457357) (lf 1153040262869221412) (lf 96217938927759)) (node (lf 11879702697) (lf 1135039056553410672) (lf 11879702697) (lf 11879702697)) (node (lf 6107586579) (lf 8855355991966666555450) (lf 6107586579) (lf 6107586579)) (node (lf 17114718439) (lf 1044959919126413348) (lf 17114718439) (lf 17114718439))) (node (node (lf 7896026205551489900678) (lf 3252619) (lf 8560226107782356140102) (lf 7896026205551489900678)) (node (lf 31339772813337) (lf 1135019266887614540) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564384921) (lf 9298239989218691383372) (lf 14564384921) (lf 14564384921)) (node (lf 8121147479) (lf 104460249169982) (lf 8121147479) (lf 8121147479))) (node (node (lf 158331889188880) (lf 837765197262700590) (lf 158331889188880) (lf 158331889188880)) (node (lf 17248542905) (lf 9150503890549486485550) (lf 17248542905) (lf 17248542905)) (node (lf 1892579) (lf 9372081021903331885156) (lf 1892579) (lf 1892579)) (node (lf 9445881521099734106334) (lf 1153006176531857422) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 598021) (lf 3227943) (lf 999883785980084250) (lf 598021)) (node (lf 12550758539) (lf 131950321729614) (lf 12550758539) (lf 12550758539)) (node (lf 44535388872717) (lf 8043618185729653817398) (lf 44535388872717) (lf 44535388872717)) (node (lf 614443) (lf 1022408385213284378) (lf 614443) (lf 614443))) (node (node (lf 5436088337) (lf 3227993) (lf 140749300006960) (lf 5436088337)) (node (lf 3959857203) (lf 918829992099020846) (lf 3959857203) (lf 3959857203)) (node (lf 16443285653) (lf 8412697184591615311930) (lf 16443285653) (lf 16443285653)) (node (lf 141303419117745) (lf 1022418282294476848) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12416393365) (lf 3359103) (lf 140753058463836) (lf 12416393365)) (node (lf 34638710399027) (lf 1026940572411920474) (lf 34638710399027) (lf 34638710399027)) (node (lf 52232909905947) (lf 1117018059967332430) (lf 52232909905947) (lf 52232909905947)) (node (lf 16577781943) (lf 140754334302278) (lf 16577781943) (lf 16577781943))) (node (node (lf 10773348921001831055364) (lf 112155286732807) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8338874188302428700867) (lf 9298185929530488422446) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 1022401787203895308) (lf 1892455) (lf 1892455)) (node (lf 17249050865) (lf 8191246159524894654478) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 286727) (lf 3293449) (lf 140747420958740) (lf 286727)) (node (lf 127005338443943) (lf 918834388602028086) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217785703672605851654) (lf 1116994970222805044) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642343) (lf 1022407284896333838) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1006739467) (lf 3227961) (lf 140749836845088) (lf 1006739467)) (node (lf 25841409253391) (lf 1135026961925505114) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523106831) (lf 8412679167994082541622) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584194637) (lf 15234203680) (lf 7584194637) (lf 7584194637))) (node (node (lf 12013723795) (lf 3457381) (lf 1153049060304551992) (lf 12013723795)) (node (lf 34638441930791) (lf 139648580960308) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610110881943) (lf 981896874993238092) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007267) (lf 1022431476971077688) (lf 2007267) (lf 2007267))) (node (node (lf 102815008776339) (lf 10603626501) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638576148527) (lf 837765192095268910) (lf 34638576148527) (lf 34638576148527)) (node (lf 1576312102422495310) (lf 9298194958719975735382) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 9445854497302006923448) (lf 1153006176397639692) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 1597579) (lf 3227925) (lf 7674593214670058078230) (lf 1597579)) (node (lf 3288670245) (lf 963872583899070522) (lf 3288670245) (lf 3288670245)) (node (lf 5973286981) (lf 138546787237940) (lf 5973286981) (lf 5973286981)) (node (lf 136905372803303) (lf 124804502126612) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1207006482650996740) (lf 3178821) (lf 17180622880) (lf 1207006482650996740)) (node (lf 8781505959783715651750) (lf 1080990361923141639) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396716465226540187664) (lf 9371981917422762115126) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8523751535) (lf 127558583386144) (lf 8523751535) (lf 8523751535))) (node (node (lf 10256777027746147745798) (lf 3375473) (lf 140750239793214) (lf 10256777027746147745798)) (node (lf 105015642742935) (lf 1035930179480633402) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 9298140910026889052236) (lf 1777753) (lf 1777753)) (node (lf 8121131061) (lf 122052435230780) (lf 8121131061) (lf 8121131061))) (node (node (lf 122606218076303) (lf 126454441230341) (lf 122606218076303) (lf 122606218076303)) (node (lf 105015911309487) (lf 7527109347266800336942) (lf 105015911309487) (lf 105015911309487)) (node (lf 17248755921) (lf 9298239996915272777818) (lf 17248755921) (lf 17248755921)) (node (lf 1153060609606975724) (lf 1153040261258608652) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 319495) (lf 3293473) (lf 1153025968278323222) (lf 319495)) (node (lf 1400875) (lf 1035940073541779532) (lf 1400875) (lf 1400875)) (node (lf 5302231115) (lf 1080990361923141684) (lf 5302231115) (lf 5302231115)) (node (lf 9150666052578913616040) (lf 1022408384944848918) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 783705509597364358) (lf 3457359) (lf 828753594928267302) (lf 783705509597364358)) (node (lf 11879702697) (lf 1135043453861691397) (lf 11879702697) (lf 11879702697)) (node (lf 1728659) (lf 963872580610670650) (lf 1728659) (lf 1728659)) (node (lf 1974385) (lf 1022418281623388198) (lf 1974385) (lf 1974385))) (node (node (lf 2214797335) (lf 3449251) (lf 140750776664134) (lf 2214797335)) (node (lf 66524279119913) (lf 125354929586254) (lf 66524279119913) (lf 66524279119913)) (node (lf 1777865) (lf 9372081008709192351820) (lf 1777865) (lf 1777865)) (node (lf 8523800631) (lf 1022425980218163268) (lf 8523800631) (lf 8523800631))) (node (node (lf 158331889188880) (lf 981880385338818606) (lf 158331889188880) (lf 158331889188880)) (node (lf 140750240546992) (lf 1080959575597367342) (lf 140750240546992) (lf 140750240546992)) (node (lf 57731139018789) (lf 9298276032309361573990) (lf 57731139018789) (lf 57731139018789)) (node (lf 9408965512754617893054) (lf 999877188910317582) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 335897) (lf 3440943) (lf 1153018271965249562) (lf 335897)) (node (lf 11879620749) (lf 138547525812302) (lf 11879620749) (lf 11879620749)) (node (lf 100344827939109294114947140) (lf 9371783759039157452854) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2056429) (lf 1022424877887946778) (lf 2056429) (lf 2056429))) (node (node (lf 14026940559) (lf 3359067) (lf 8191291214212866113584) (lf 14026940559)) (node (lf 12282388643) (lf 1035923582410866734) (lf 12282388643) (lf 12282388643)) (node (lf 1098997070428668052) (lf 9298140900131284402234) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 9445818464107209818288) (lf 1022424879364341808) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1269787) (lf 3473791) (lf 1269787) (lf 1269787)) (node (lf 33539064422427) (lf 1135026963469008986) (lf 33539064422427) (lf 33539064422427)) (node (lf 104576584825607806998102042) (lf 1117019159478976590) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 66528306077785) (lf 140752723771472) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 15369281699) (lf 119855827861556) (lf 15369281699) (lf 15369281699)) (node (lf 11953940559313576148996) (lf 9150666020136072118318) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108203214782563297027211302) (lf 1022413881831981068) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 2105593) (lf 1153035863346249742) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 548875) (lf 3195149) (lf 1153049057888632852) (lf 548875)) (node (lf 127005875298467) (lf 1026920779659116598) (lf 127005875298467) (lf 127005875298467)) (node (lf 127008023044291) (lf 963882476215304244) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454227497) (lf 78071969841166) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 80396297311661228071944203) (lf 3359035) (lf 999903577189629984) (lf 80396297311661228071944203)) (node (lf 97318524510375) (lf 1035953267681312868) (lf 97318524510375) (lf 97318524510375)) (node (lf 100949364644900102929465414) (lf 8412697182392592056374) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175177957) (lf 124807723647008) (lf 16175177957) (lf 16175177957))) (node (node (lf 7748434236364146507923) (lf 3457383) (lf 999907975236206652) (lf 7748434236364146507923)) (node (lf 93696104730989123407855654) (lf 963870386419318838) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122609976631447) (lf 1117004865827618892) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023651) (lf 140752723574840) (lf 2023651) (lf 2023651))) (node (node (lf 8043618172539877081226) (lf 100066162434102) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1432179320012849198) (lf 981880382318608430) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 14967070879) (lf 9372026971011221946454) (lf 14967070879) (lf 14967070879)) (node (lf 1007707) (lf 1153011673955860492) (lf 1007707) (lf 1007707)))) (node (node (node (lf 7158066364012550996100) (lf 3162391) (lf 828744798835245078) (lf 7158066364012550996100)) (node (lf 7046832169) (lf 1035930177802911802) (lf 7046832169) (lf 7046832169)) (node (lf 7047159881) (lf 1135024762163740724) (lf 7047159881) (lf 7047159881)) (node (lf 136904835915945) (lf 1022418280415428628) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 13758505101) (lf 3293509) (lf 1153012775078117412) (lf 13758505101)) (node (lf 8781505959233624260750) (lf 1135033558256893957) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027432081) (lf 9298276005921082507318) (lf 14027432081) (lf 14027432081)) (node (lf 7449927759) (lf 1022408385884373028) (lf 7449927759) (lf 7449927759))) (node (node (lf 118208171548823) (lf 3482023) (lf 8560181070686570725444) (lf 118208171548823)) (node (lf 7010591510958326464662) (lf 1144016570537721914) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1549287205854838808) (lf 9150611993433217990732) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 16712114405) (lf 17180680252) (lf 16712114405) (lf 16712114405))) (node (node (lf 122608365592727) (lf 138549069316101) (lf 122608365592727) (lf 122608365592727)) (node (lf 140200551866543) (lf 8412553062806469427246) (lf 140200551866543) (lf 140200551866543)) (node (lf 17181688016) (lf 9372081016405773746266) (lf 17181688016) (lf 17181688016)) (node (lf 2089087) (lf 8191020979543525720078) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1368199) (lf 3178789) (lf 1153030366324899862) (lf 1368199)) (node (lf 1433771) (lf 1135019264605519879) (lf 1433771) (lf 1433771)) (node (lf 14698520779) (lf 1117024657037197364) (lf 14698520779) (lf 14698520779)) (node (lf 893003) (lf 855766399216762902) (lf 893003) (lf 893003))) (node (node (lf 1140973581) (lf 3244369) (lf 1153025969352065062) (lf 1140973581)) (node (lf 16174686377) (lf 1144050653250650119) (lf 16174686377) (lf 16174686377)) (node (lf 14698569923) (lf 1116994970222968890) (lf 14698569923) (lf 14698569923)) (node (lf 111225344864161882050265136) (lf 1022424878693253158) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 3825410069) (lf 3219847) (lf 140751447752784) (lf 3825410069)) (node (lf 11511308765289616048152) (lf 138549069316174) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 16711884953) (lf 1135024762163740750) (lf 16711884953) (lf 16711884953)) (node (lf 17114800375) (lf 1022439174357893188) (lf 17114800375) (lf 17114800375))) (node (node (lf 11208532131) (lf 1080959577141149742) (lf 11208532131) (lf 11208532131)) (node (lf 17181376688) (lf 8043744282121173909550) (lf 17181376688) (lf 17181376688)) (node (lf 107598678076771388835266596) (lf 9372063014101892137072) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 141304358969585) (lf 1153012773601722382) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1187975) (lf 3211569) (lf 1153049058291286042) (lf 1187975)) (node (lf 96768433094796) (lf 1035945568885194757) (lf 96768433094796) (lf 96768433094796)) (node (lf 114912724082885) (lf 8412634131997808754742) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056431) (lf 84669039869978) (lf 2056431) (lf 2056431))) (node (node (lf 936845489248256140) (lf 3490139) (lf 1153043562209460272) (lf 936845489248256140)) (node (lf 837769598262853778) (lf 1144009973467955246) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 48934106587207) (lf 9371972912422530613306) (lf 48934106587207) (lf 48934106587207)) (node (lf 958563) (lf 1044959919931719728) (lf 958563) (lf 958563))) (node (node (lf 1270064574753816586) (lf 9060122629) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 94905178115550791936065562) (lf 1135032461027147876) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1126021967331803290) (lf 1135039055815114830) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 13872496543863466033208) (lf 17180680284) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 30239724216359) (lf 126450682724357) (lf 30239724216359) (lf 30239724216359)) (node (lf 13758963909) (lf 9372062977818008420398) (lf 13758963909) (lf 13758963909)) (node (lf 128108608413863) (lf 1022421578413490188) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227907) (lf 1153043559927758862) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1138821) (lf 3162383) (lf 936831191234117654) (lf 1138821)) (node (lf 8486322021408760414342) (lf 1116992772206690358) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1035945575462789254) (lf 1080976068271767604) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 66528037642281) (lf 1022425976594284558) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476787339) (lf 3506491) (lf 140750776483872) (lf 11476787339)) (node (lf 131403519221927) (lf 1117018060974129252) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535523156041) (lf 9298140897932261146678) (lf 44535523156041) (lf 44535523156041)) (node (lf 16980484325) (lf 138002668584992) (lf 16980484325) (lf 16980484325))) (node (node (lf 10182836929063844724740) (lf 3260777) (lf 999917870841004092) (lf 10182836929063844724740)) (node (lf 101717107957911) (lf 1116992773750194230) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804653068439) (lf 8486466156383682871372) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056403) (lf 107758783856700) (lf 2056403) (lf 2056403))) (node (node (lf 1261716) (lf 112160789856261) (lf 1261716) (lf 1261716)) (node (lf 12819325087) (lf 1135002771930906670) (lf 12819325087) (lf 12819325087)) (node (lf 140202699612375) (lf 8486529214475047567450) (lf 140202699612375) (lf 140202699612375)) (node (lf 2056411) (lf 1153018271025725452) (lf 2056411) (lf 2056411)))) (node (node (node (lf 565253) (lf 3293463) (lf 8191183113528157863958) (lf 565253)) (node (lf 12416524455) (lf 1135009369739460666) (lf 12416524455) (lf 12416524455)) (node (lf 15638012103) (lf 1117012562409111604) (lf 15638012103) (lf 15638012103)) (node (lf 136904835899593) (lf 1022425976996937748) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9961448974183116652550) (lf 3227975) (lf 1153025969217847332) (lf 9961448974183116652550)) (node (lf 1369155862660497448) (lf 1144040757645852679) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 1728595) (lf 7896125300132025040954) (lf 1728595) (lf 1728595)) (node (lf 7449731119) (lf 1022421580024102948) (lf 7449731119) (lf 7449731119))) (node (node (lf 118209782210711) (lf 3424627) (lf 140750642446404) (lf 118209782210711)) (node (lf 9076653869361651826838) (lf 1026932875830526028) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1549304248486395928) (lf 9150621000632472748108) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 2007269) (lf 1022425979815510078) (lf 2007269) (lf 2007269))) (node (node (lf 999903581552459926) (lf 139648580960263) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140200551833759) (lf 9297996778346138517550) (lf 140200551833759) (lf 140200551833759)) (node (lf 843875) (lf 9298240002412830916708) (lf 843875) (lf 843875)) (node (lf 14093884496544365527102) (lf 7674521152677973508110) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 335879) (lf 3309861) (lf 1153040261929697302) (lf 335879)) (node (lf 11745452195) (lf 119855827861582) (lf 11745452195) (lf 11745452195)) (node (lf 981896882577490058) (lf 1144050653250650164) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 909387) (lf 124804636835862) (lf 909387) (lf 909387))) (node (node (lf 2214731789) (lf 3424599) (lf 1153040263003439142) (lf 2214731789)) (node (lf 16174686377) (lf 1144052852877934716) (lf 16174686377) (lf 16174686377)) (node (lf 14161584277) (lf 8486466146488078221370) (lf 14161584277) (lf 14161584277)) (node (lf 132507192074449) (lf 124805710577702) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5973155865) (lf 3441021) (lf 140751984623704) (lf 5973155865)) (node (lf 16711622825) (lf 1080981568917209174) (lf 16711622825) (lf 16711622825)) (node (lf 52233044189267) (lf 1117012562409111630) (lf 52233044189267) (lf 52233044189267)) (node (lf 17114783975) (lf 124807858061382) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013854883) (lf 1144009971924451374) (lf 12013854883) (lf 12013854883)) (node (lf 13356277955) (lf 8855419035764380090414) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041039229124) (lf 138004279394403) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 17249067249) (lf 140747018305550) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1253521) (lf 3391797) (lf 140748494503968) (lf 1253521)) (node (lf 129753781928076) (lf 1135024762163740677) (lf 129753781928076) (lf 129753781928076)) (node (lf 130306155323533) (lf 9371864823832450269238) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859755) (lf 140752723329050) (lf 1859755) (lf 1859755))) (node (node (lf 1812127763) (lf 3342685) (lf 1153029269094957112) (lf 1812127763)) (node (lf 33538930286613) (lf 10603839540) (lf 33538930286613) (lf 33538930286613)) (node (lf 48934106488855) (lf 9371981919621785370682) (lf 48934106488855) (lf 48934106488855)) (node (lf 974931) (lf 140754334122032) (lf 974931) (lf 974931))) (node (node (lf 10671579275) (lf 117656804573189) (lf 10671579275) (lf 10671579275)) (node (lf 1126004372998078618) (lf 1135033560538775654) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 191321265094732) (lf 1144052852273938510) (lf 191321265094732) (lf 191321265094732)) (node (lf 136905641107641) (lf 140752723886174) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 56628540203047) (lf 136348502523956) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630279) (lf 981884780365135924) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394278) (lf 1022435872064864268) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3416479) (lf 828743699054985236) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 155653) (lf 3211529) (lf 1153012774004375572) (lf 155653)) (node (lf 88859811120685952352403462) (lf 139646432870407) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56630151012419) (lf 918836583665713204) (lf 56630151012419) (lf 56630151012419)) (node (lf 62129454243941) (lf 1022398488803180558) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1646761) (lf 3522871) (lf 140749299908640) (lf 1646761)) (node (lf 34637904994343) (lf 1035947770123173978) (lf 34637904994343) (lf 34637904994343)) (node (lf 1062963875027648652) (lf 1116992771199713334) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1941613) (lf 101161713991712) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 3375461) (lf 8191327247407931654200) (lf 10134659219)) (node (lf 93091568007182266614972436) (lf 131951999451188) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 103367511432038389123694614) (lf 9372062984415078187066) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 111830139851395718072385586) (lf 1022424879901212728) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12550627467) (lf 138547525812229) (lf 12550627467) (lf 12550627467)) (node (lf 173726931304500) (lf 1135043456143425656) (lf 173726931304500) (lf 173726931304500)) (node (lf 69825364451415) (lf 9298185951520720978006) (lf 69825364451415) (lf 69825364451415)) (node (lf 9445854497302812360888) (lf 1153002877862707212) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1597575) (lf 3326223) (lf 738672806287671318) (lf 1597575)) (node (lf 3288670247) (lf 918836587625283642) (lf 3288670247) (lf 3288670247)) (node (lf 5973286983) (lf 125351037091892) (lf 5973286983) (lf 5973286983)) (node (lf 132506789404901) (lf 140752723230734) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1206973497100812292) (lf 3244351) (lf 999917870841004064) (lf 1206973497100812292)) (node (lf 131403384938639) (lf 1144039658134208519) (lf 131403384938639) (lf 131403384938639)) (node (lf 62127843418185) (lf 9298185933928534933558) (lf 62127843418185) (lf 62127843418185)) (node (lf 1941709) (lf 124809468690464) (lf 1941709) (lf 1941709))) (node (node (lf 1237015) (lf 3441003) (lf 140753058463804) (lf 1237015)) (node (lf 105015642841255) (lf 963872585442574394) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076770979996205891734) (lf 8486484170782192386124) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007157) (lf 124808529051708) (lf 2007157) (lf 2007157))) (node (node (lf 105014032031895) (lf 119857371365383) (lf 105014032031895) (lf 105014032031895)) (node (lf 12819226783) (lf 9150404811357684154414) (lf 12819226783) (lf 12819226783)) (node (lf 14967054545) (lf 9298194960918998990938) (lf 14967054545) (lf 14967054545)) (node (lf 14020088513050675216444) (lf 1153029266142167052) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1105927) (lf 3211553) (lf 972859988790181910) (lf 1105927)) (node (lf 12416589993) (lf 981896874993221639) (lf 12416589993) (lf 12416589993)) (node (lf 15638077641) (lf 1117018059967332404) (lf 15638077641) (lf 15638077641)) (node (lf 8855486620552901755048) (lf 1022401787874983958) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 96217938911371) (lf 3359055) (lf 1153043561404153892) (lf 96217938911371)) (node (lf 1450159) (lf 1144046255204073477) (lf 1450159) (lf 1450159)) (node (lf 1761491) (lf 9150503897146556252218) (lf 1761491) (lf 1761491)) (node (lf 16040911023) (lf 140752723410980) (lf 16040911023) (lf 16040911023))) (node (node (lf 7896026205551422750854) (lf 3375481) (lf 1153035867104346182) (lf 7896026205551422750854)) (node (lf 66524279136309) (lf 1144026466142371916) (lf 66524279136309) (lf 66524279136309)) (node (lf 14564384969) (lf 9372026965513663807564) (lf 14564384969) (lf 14564384969)) (node (lf 8121147447) (lf 1044959920871243838) (lf 8121147447) (lf 8121147447))) (node (node (lf 19327623192) (lf 918829990555516974) (lf 19327623192) (lf 19327623192)) (node (lf 17248542897) (lf 9298077843139431333934) (lf 17248542897) (lf 17248542897)) (node (lf 1859779) (lf 9150666050922397696102) (lf 1859779) (lf 1859779)) (node (lf 9445881521099734106302) (lf 792711602964267022) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 204817) (lf 3260711) (lf 140747823382554) (lf 204817)) (node (lf 11879669925) (lf 131950455947342) (lf 11879669925) (lf 11879669925)) (node (lf 59929625501773) (lf 8412553067204515938358) (lf 59929625501773) (lf 59929625501773)) (node (lf 109412288176133264657432618) (lf 1022413882771505178) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5436219409) (lf 3277145) (lf 1153025970023153712) (lf 5436219409)) (node (lf 3557187619) (lf 95668115456046) (lf 3557187619) (lf 3557187619)) (node (lf 134154915823812) (lf 8486484160886587736122) (lf 134154915823812) (lf 134154915823812)) (node (lf 9445818464107210014928) (lf 96763667513392) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14563877013) (lf 3383707) (lf 1153049062854688862) (lf 14563877013)) (node (lf 34638710399019) (lf 1035947771666677850) (lf 34638710399019) (lf 34638710399019)) (node (lf 50033349713947) (lf 1135032458745249870) (lf 50033349713947) (lf 50033349713947)) (node (lf 16577650871) (lf 124808529150032) (lf 16577650871) (lf 16577650871))) (node (node (lf 88255274414891845003001860) (lf 112159246352436) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 9371972905825460846638) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 124803965255692) (lf 57731273252903) (lf 57731273252903)) (node (lf 2105597) (lf 1153030365788028942) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 548871) (lf 3326217) (lf 8191246162823429537812) (lf 548871)) (node (lf 127005875314855) (lf 100064618463286) (lf 127005875314855) (lf 127005875314855)) (node (lf 98531217821732469624815622) (lf 1135009369000722484) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454243881) (lf 1022408384407977998) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1812045835) (lf 3277113) (lf 6174507040) (lf 1812045835)) (node (lf 34637770711055) (lf 1144034161180262490) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232238784527) (lf 8486466144289054965814) (lf 52232238784527) (lf 52232238784527)) (node (lf 8389501029) (lf 104460248924192) (lf 8389501029) (lf 8389501029))) (node (node (lf 14161207443) (lf 3359079) (lf 140750239547452) (lf 14161207443)) (node (lf 34638441930775) (lf 837769596852715574) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311441649815) (lf 1026932871938031692) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007251) (lf 124806918537272) (lf 2007251) (lf 2007251))) (node (node (lf 120407194820755) (lf 10603626503) (lf 120407194820755) (lf 120407194820755)) (node (lf 69823216705591) (lf 918829986595897390) (lf 69823216705591) (lf 69823216705591)) (node (lf 1576329145188302926) (lf 9371981935014948159574) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 9445854496202495295672) (lf 936825693675978764) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 1335443) (lf 3277077) (lf 1153012774138593302) (lf 1335443)) (node (lf 3825541157) (lf 981886982408585274) (lf 3825541157) (lf 3825541157)) (node (lf 7047028805) (lf 139646433083444) (lf 7047028805) (lf 7047028805)) (node (lf 132506789404873) (lf 1022407285298987028) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1155211) (lf 3195205) (lf 1044957166320730144) (lf 1155211)) (node (lf 8781442908838841073806) (lf 1080990363466727526) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12396716465226405969936) (lf 9150666024534118629430) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7584211023) (lf 17180680224) (lf 7584211023) (lf 7584211023))) (node (node (lf 84023517546404981246148614) (lf 3408241) (lf 1153043563148984382) (lf 84023517546404981246148614)) (node (lf 135802505322663) (lf 1080966175754420282) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526426882121) (lf 9371927886321861476428) (lf 66526426882121) (lf 66526426882121)) (node (lf 8389566565) (lf 124809468690492) (lf 8389566565) (lf 8389566565))) (node (node (lf 122608365592731) (lf 126454441500774) (lf 122608365592731) (lf 122608365592731)) (node (lf 105015911309471) (lf 837765193437495342) (lf 105015911309471) (lf 105015911309471)) (node (lf 140752388292816) (lf 9372026973210245202010) (lf 140752388292816) (lf 140752388292816)) (node (lf 1153060609606975724) (lf 140746884349964) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 581639) (lf 3326241) (lf 7674737329858134196246) (lf 581639)) (node (lf 3959808043) (lf 1080976069815566412) (lf 3959808043) (lf 3959808043)) (node (lf 6107537483) (lf 1117019159478976564) (lf 6107537483) (lf 6107537483)) (node (lf 909421) (lf 1022413882503069718) (lf 909421) (lf 909421))) (node (node (lf 783713206245908614) (lf 3490127) (lf 1153022670817132582) (lf 783713206245908614)) (node (lf 11879702673) (lf 1135043453861691399) (lf 11879702673) (lf 11879702673)) (node (lf 14698602707) (lf 981886979388588090) (lf 14698602707) (lf 14698602707)) (node (lf 62129454063665) (lf 91266109374502) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3825410071) (lf 3473785) (lf 1153043563685855302) (lf 3825410071)) (node (lf 66524279119897) (lf 126454441230414) (lf 66524279119897) (lf 66524279119897)) (node (lf 2040025) (lf 1026938369496236110) (lf 2040025) (lf 2040025)) (node (lf 7986798679) (lf 1022431477776384068) (lf 7986798679) (lf 7986798679))) (node (node (lf 1335331) (lf 1026916381612605486) (lf 1335331) (lf 1335331)) (node (lf 17181425848) (lf 1116988373153202222) (lf 17181425848) (lf 17181425848)) (node (lf 64328745918533) (lf 9372063008604333998182) (lf 64328745918533) (lf 64328745918533)) (node (lf 141304359002353) (lf 1044913185855111182) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 598041) (lf 3457327) (lf 1153022670011826202) (lf 598041)) (node (lf 15906250917) (lf 139647037456462) (lf 15906250917) (lf 15906250917)) (node (lf 100344827885064449117683724) (lf 918834384776822838) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1941707) (lf 1022425977399590938) (lf 1941707) (lf 1941707))) (node (node (lf 11879456909) (lf 3391835) (lf 1153035865627951152) (lf 11879456909)) (node (lf 12282388627) (lf 1080959578684653614) (lf 12282388627) (lf 12282388627)) (node (lf 134154513055892) (lf 9371927876426256826426) (lf 134154513055892) (lf 134154513055892)) (node (lf 9445818464106941382832) (lf 1022425978875985968) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 50031738707987) (lf 3506559) (lf 50031738707987) (lf 50031738707987)) (node (lf 94905178124558541550665770) (lf 1144034162723766362) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610245001371) (lf 1135033558256894030) (lf 122610245001371) (lf 122610245001371)) (node (lf 66527500640313) (lf 140754334449752) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 15369314469) (lf 125353251864628) (lf 15369314469) (lf 15369314469)) (node (lf 11953940561512599404548) (lf 9298239972726016966702) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 131407277777095) (lf 1022418279878557708) (lf 131407277777095) (lf 131407277777095)) (node (lf 2105585) (lf 1153040261392826382) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 286739) (lf 3244301) (lf 1153006177068728342) (lf 286739)) (node (lf 127005875364007) (lf 1035927976698888197) (lf 127005875364007) (lf 127005875364007)) (node (lf 963880284776317062) (lf 981896874993221684) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 66527500738633) (lf 124804099702798) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 9597722763) (lf 3391803) (lf 140750239547424) (lf 9597722763)) (node (lf 97318524510351) (lf 1080989262411497479) (lf 97318524510351) (lf 97318524510351)) (node (lf 100949364644900102929465358) (lf 8486484158687564480566) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980517101) (lf 124807857881120) (lf 16980517101) (lf 16980517101))) (node (node (lf 1220629) (lf 3539303) (lf 140750776483900) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 981884784928833590) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 118211661586583) (lf 1135019264605536332) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023635) (lf 140754334187576) (lf 2023635) (lf 2023635))) (node (node (lf 10403094669) (lf 102265185058821) (lf 10403094669) (lf 10403094669)) (node (lf 1432213954964668462) (lf 1026916379263402030) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 17114587351) (lf 9298276023513268551766) (lf 17114587351) (lf 17114587351)) (node (lf 1007675) (lf 1153012773467504652) (lf 1007675) (lf 1007675)))) (node (node (node (lf 106501) (lf 3211543) (lf 7305739397988488773654) (lf 106501)) (node (lf 7046897705) (lf 1035930177937129530) (lf 7046897705) (lf 7046897705)) (node (lf 13490512069) (lf 1026940568519524404) (lf 13490512069) (lf 13490512069)) (node (lf 136905372803301) (lf 81370504724500) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1679501) (lf 3342661) (lf 1153018272636338212) (lf 1679501)) (node (lf 1450033) (lf 1135033558995271782) (lf 1450033) (lf 1450033)) (node (lf 16174948553) (lf 9372062982216054931510) (lf 16174948553) (lf 16174948553)) (node (lf 7449927727) (lf 1022418281489170468) (lf 7449927727) (lf 7449927727))) (node (node (lf 118209782161559) (lf 3539313) (lf 8560226106682844512324) (lf 118209782161559)) (node (lf 9076653869361651925158) (lf 112160789872716) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1549304248486510616) (lf 9298185946023162839116) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 2040053) (lf 17181728828) (lf 2040053) (lf 2040053))) (node (node (lf 122608365592719) (lf 138549069316103) (lf 122608365592719) (lf 122608365592719)) (node (lf 140200551866527) (lf 8486340039101441851438) (lf 140200551866527) (lf 140200551866527)) (node (lf 140752388292816) (lf 9150621013826612281444) (lf 140752388292816) (lf 140752388292816)) (node (lf 14093884496544902529118) (lf 1153002877996924942) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1630343) (lf 3195173) (lf 7969930271034297679894) (lf 1630343)) (node (lf 1400995) (lf 1135019265344110668) (lf 1400995) (lf 1400995)) (node (lf 13758980235) (lf 1135039055815114804) (lf 13758980235) (lf 13758980235)) (node (lf 892971) (lf 1022424877619511318) (lf 892971) (lf 892971))) (node (node (lf 2214731791) (lf 3260753) (lf 1153030367398641702) (lf 2214731791)) (node (lf 1450129) (lf 1144050653854679160) (lf 1450129) (lf 1450129)) (node (lf 14698569875) (lf 1135009369000886330) (lf 14698569875) (lf 14698569875)) (node (lf 13577312605488510795824) (lf 1022425978204897318) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5972893717) (lf 3375485) (lf 8560289163674697580624) (lf 5972893717)) (node (lf 12416639145) (lf 139648580960334) (lf 12416639145) (lf 12416639145)) (node (lf 16711885001) (lf 1026940568519524430) (lf 16711885001) (lf 16711885001)) (node (lf 16712130791) (lf 1044959921273897028) (lf 16712130791) (lf 16712130791))) (node (node (lf 11476967587) (lf 1116988374160179246) (lf 11476967587) (lf 11476967587)) (node (lf 1597507) (lf 9150548926545760272430) (lf 1597507) (lf 1597507)) (node (lf 130307766132933) (lf 9372081028500401651824) (lf 130307766132933) (lf 130307766132933)) (node (lf 17249067257) (lf 7674638246268285353998) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1253511) (lf 3244337) (lf 828752495148040224) (lf 1253511)) (node (lf 129754184630436) (lf 1035945571099918422) (lf 129754184630436) (lf 129754184630436)) (node (lf 114912724082829) (lf 8855355989767643299894) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958091) (lf 999883786316136474) (lf 1958091) (lf 1958091))) (node (node (lf 1204243) (lf 3539291) (lf 1153049059767681072) (lf 1204243)) (node (lf 33538930286643) (lf 100066161770548) (lf 33538930286643) (lf 33538930286643)) (node (lf 48934106587159) (lf 8855473085556978401338) (lf 48934106587159) (lf 48934106587159)) (node (lf 958547) (lf 140749300326448) (lf 958547) (lf 958547))) (node (node (lf 1270064576834265106) (lf 100064618266629) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 94905178124557991190806554) (lf 1144039660281905252) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1126020317460381850) (lf 1144046255204073550) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 13872496543862660726840) (lf 17181728860) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 56628003282983) (lf 126452897726516) (lf 56628003282983) (lf 56628003282983)) (node (lf 15369576645) (lf 9372080992216517935150) (lf 15369576645) (lf 15369576645)) (node (lf 131407143297191) (lf 1022424876948422668) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260675) (lf 1153049057485979662) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1204357) (lf 3211535) (lf 972859988789952534) (lf 1204357)) (node (lf 8486322024707362447494) (lf 1135007170716205110) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1035945575395639430) (lf 1117004865827602484) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108807456308923179341512744) (lf 1022431474152505358) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13624270987) (lf 3522875) (lf 972891874627551264) (lf 13624270987)) (node (lf 105015240155279) (lf 1135032459349426276) (lf 105015240155279) (lf 105015240155279)) (node (lf 62127843434573) (lf 9371927874227233570870) (lf 62127843434573) (lf 62127843434573)) (node (lf 15906676941) (lf 124809065988128) (lf 15906676941) (lf 15906676941))) (node (node (lf 1243022086067363844) (lf 3309929) (lf 140751984590908) (lf 1243022086067363844)) (node (lf 105015777091751) (lf 1135007172259708982) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804116066455) (lf 8855401037858544992332) (lf 135804116066455) (lf 135804116066455)) (node (lf 1859795) (lf 124807723647036) (lf 1859795) (lf 1859795))) (node (node (lf 1261708) (lf 112160790339660) (lf 1261708) (lf 1261708)) (node (lf 17114325179) (lf 1144009971319865390) (lf 17114325179) (lf 17114325179)) (node (lf 122610245099679) (lf 8855464095949909688410) (lf 122610245099679) (lf 122610245099679)) (node (lf 2056379) (lf 1153022669072302092) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1155205) (lf 3326231) (lf 8560117995003019984918) (lf 1155205)) (node (lf 15637749927) (lf 1144016568994218042) (lf 15637749927) (lf 15637749927)) (node (lf 14027399365) (lf 1135026961187029044) (lf 14027399365) (lf 14027399365)) (node (lf 136905372803273) (lf 1022431474555158548) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9961593089371192508422) (lf 3260743) (lf 1153029267752779812) (lf 9961593089371192508422)) (node (lf 11216124826914795094032) (lf 1144040758250029158) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6107619411) (lf 8043699252721969889338) (lf 6107619411) (lf 6107619411)) (node (lf 16175194343) (lf 1022424878559035428) (lf 16175194343) (lf 16175194343))) (node (node (lf 6715326495144419672198) (lf 3473779) (lf 1153049061109858372) (lf 6715326495144419672198)) (node (lf 9076653868811560468630) (lf 1035940075085283404) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777879) (lf 9298194953222417596492) (lf 1777879) (lf 1777879)) (node (lf 2023543) (lf 936853182742134846) (lf 2023543) (lf 2023543))) (node (node (lf 999903581552459918) (lf 139648581034110) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 140200551768223) (lf 9371783754641110941742) (lf 140200551768223) (lf 140200551768223)) (node (lf 811075) (lf 9372026978707803340900) (lf 811075) (lf 811075)) (node (lf 115457101795695841518534718) (lf 7969669057857863204878) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 598023) (lf 3326245) (lf 140747555438614) (lf 598023)) (node (lf 12550791339) (lf 125353386082382) (lf 12550791339) (lf 12550791339)) (node (lf 1679437) (lf 1144052852273938484) (lf 1679437) (lf 1679437)) (node (lf 909355) (lf 1044959918186889238) (lf 909355) (lf 909355))) (node (node (lf 3288473613) (lf 3473751) (lf 1153043561538371622) (lf 3288473613)) (node (lf 16174686353) (lf 95668115243054) (lf 16174686353) (lf 16174686353)) (node (lf 16443449541) (lf 9150548933142830039098) (lf 16443449541) (lf 16443449541)) (node (lf 141303419314385) (lf 1022439172344627238) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10268893333) (lf 3473789) (lf 1153043564893814872) (lf 10268893333)) (node (lf 16711622809) (lf 1117010365936238678) (lf 16711622809) (lf 16711622809)) (node (lf 52233044189211) (lf 1135026961187029070) (lf 52233044189211) (lf 52233044189211)) (node (lf 17114783959) (lf 1044959921408114758) (lf 17114783959) (lf 17114783959))) (node (node (lf 8338730055520019054755) (lf 100064618266676) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624713411) (lf 9150566940944269787182) (lf 13624713411) (lf 13624713411)) (node (lf 9003074085041039229092) (lf 1022395190134030348) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 2105599) (lf 1153025967741452302) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1384593) (lf 3424565) (lf 999890383049900064) (lf 1384593)) (node (lf 129754184581260) (lf 1135024762163740679) (lf 129754184581260) (lf 129754184581260)) (node (lf 1062963875027697860) (lf 963870381587415094) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2056395) (lf 90166597550112) (lf 2056395) (lf 2056395))) (node (node (lf 3422740499) (lf 3244383) (lf 7969885253729721565240) (lf 3422740499)) (node (lf 31339638464533) (lf 117658348077108) (lf 31339638464533) (lf 31339638464533)) (node (lf 47834326425623) (lf 9150666026733141884986) (lf 47834326425623) (lf 47834326425623)) (node (lf 974899) (lf 101161714024504) (lf 974899) (lf 974899))) (node (node (lf 12550660251) (lf 119855827861509) (lf 12550660251) (lf 12550660251)) (node (lf 1126004372998013082) (lf 1144040759793533030) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 191323345494106) (lf 8486484176279750525014) (lf 191323345494106) (lf 191323345494106)) (node (lf 141303956185305) (lf 140753059471464) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 88858040197222780681601030) (lf 138546787024901) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 47834058006599) (lf 1026920777309929524) (lf 47834058006599) (lf 47834058006599)) (node (lf 8781695141208057757862) (lf 1022439170599796748) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3514795) (lf 81367887249428) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90119) (lf 3227913) (lf 1153018271562596372) (lf 90119)) (node (lf 100616656707747) (lf 139647037456436) (lf 100616656707747) (lf 100616656707747)) (node (lf 56630687948871) (lf 981886979388424244) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500755045) (lf 1022399588314824718) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7379454317793767374980) (lf 3178809) (lf 101159096746016) (lf 7379454317793767374980)) (node (lf 26941189316623) (lf 1080983766396960858) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523139599) (lf 1135007169977630774) (lf 44535523139599) (lf 44535523139599)) (node (lf 7584194661) (lf 124806918242336) (lf 7584194661) (lf 7584194661))) (node (node (lf 10403094675) (lf 3391845) (lf 1153040264211398712) (lf 10403094675)) (node (lf 93091568025196665124454420) (lf 136350046027828) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441748119) (lf 9372080998813587701818) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023669) (lf 1022425979412856888) (lf 2023669) (lf 2023669))) (node (node (lf 14698111115) (lf 139647037456389) (lf 14698111115) (lf 14698111115)) (node (lf 173731159187508) (lf 1144050655398183032) (lf 173731159187508) (lf 173731159187508)) (node (lf 69825364451407) (lf 9371972927815693402198) (lf 69825364451407) (lf 69825364451407)) (node (lf 9445854497302812229816) (lf 7674521151578461880332) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 1204363) (lf 3178773) (lf 1153011674626949142) (lf 1204363)) (node (lf 3825541159) (lf 102259816349701) (lf 3825541159) (lf 3825541159)) (node (lf 7047028807) (lf 131948912164916) (lf 7047028807) (lf 7047028807)) (node (lf 136904835916005) (lf 140754333843470) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 9887797105876965343236) (lf 3350935) (lf 1044953867785797664) (lf 9887797105876965343236)) (node (lf 131404458745999) (lf 1144039658738401380) (lf 131404458745999) (lf 131404458745999)) (node (lf 62127843418129) (lf 9371972910223507357750) (lf 62127843418129) (lf 62127843418129)) (node (lf 1957999) (lf 122054045843488) (lf 1957999) (lf 1957999))) (node (node (lf 47832447000599) (lf 3457387) (lf 1153030369009254462) (lf 47832447000599)) (node (lf 105015642841239) (lf 981886983952089146) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798002144061472918) (lf 8855419052257054507084) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389599349) (lf 118753900298300) (lf 8389599349) (lf 8389599349))) (node (node (lf 122606218076311) (lf 119857371734106) (lf 122606218076311) (lf 122606218076311)) (node (lf 17114325167) (lf 9297978763947629002798) (lf 17114325167) (lf 17114325167)) (node (lf 17248805081) (lf 9371981937213971415130) (lf 17248805081) (lf 17248805081)) (node (lf 14020088513050138345532) (lf 1153030365653811212) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 122887) (lf 3244321) (lf 999881586957058070) (lf 122887)) (node (lf 15637815465) (lf 1026932874287022156) (lf 15637815465) (lf 15637815465)) (node (lf 15638143177) (lf 1135032458745249844) (lf 15638143177) (lf 15638143177)) (node (lf 9150634525732254580904) (lf 124804636344342) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 6420178585566483398790) (lf 3408207) (lf 1153049058962374692) (lf 6420178585566483398790)) (node (lf 11879702673) (lf 1144046255204073479) (lf 11879702673) (lf 11879702673)) (node (lf 1794259) (lf 9298077849736501100602) (lf 1794259) (lf 1794259)) (node (lf 17114718383) (lf 140754334023716) (lf 17114718383) (lf 17114718383))) (node (node (lf 1253401) (lf 3408249) (lf 1153040265150922822) (lf 1253401)) (node (lf 66524279136297) (lf 117658348077134) (lf 66524279136297) (lf 66524279136297)) (node (lf 16711885015) (lf 9298276018015710412876) (lf 16711885015) (lf 16711885015)) (node (lf 8523800679) (lf 140750239850558) (lf 8523800679) (lf 8523800679))) (node (node (lf 19327623184) (lf 95666571952174) (lf 19327623184) (lf 19327623184)) (node (lf 17248493745) (lf 963865983540903982) (lf 17248493745) (lf 17248493745)) (node (lf 1859747) (lf 9298240003512342544486) (lf 1859747) (lf 1859747)) (node (lf 9445881521099733975230) (lf 828740400520101902) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 335889) (lf 3309863) (lf 1153011674895384602) (lf 335889)) (node (lf 11879669901) (lf 136348502523982) (lf 11879669901) (lf 11879669901)) (node (lf 51132727140365) (lf 8486340043499488362550) (lf 51132727140365) (lf 51132727140365)) (node (lf 1958125) (lf 84669039607834) (lf 1958125) (lf 1958125))) (node (node (lf 9731956877) (lf 3293529) (lf 1153029268558086192) (lf 9731956877)) (node (lf 3959873587) (lf 963865988372807726) (lf 3959873587) (lf 3959873587)) (node (lf 118761350267028) (lf 8855419042361449857082) (lf 118761350267028) (lf 118761350267028)) (node (lf 9445818464107210014896) (lf 124806381404208) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14564139161) (lf 3408255) (lf 14564139161) (lf 14564139161)) (node (lf 34638710399003) (lf 1080983767940464730) (lf 34638710399003) (lf 34638710399003)) (node (lf 104576584825608357357961290) (lf 1144039658134208590) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2039929) (lf 1022439175163199568) (lf 2039929) (lf 2039929))) (node (node (lf 10773348927598900822020) (lf 9060335668) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 11953832472922519257092) (lf 9150620984139798331438) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108203214782563847118798918) (lf 1022407284762116108) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 17249018097) (lf 936826793993306126) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 155659) (lf 3391755) (lf 8191291198819703324692) (lf 155659)) (node (lf 100617059360931) (lf 963870384875814966) (lf 100617059360931) (lf 100617059360931)) (node (lf 98531217821735768159698950) (lf 1144016568389681204) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500755017) (lf 1022413881966198798) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1812062219) (lf 3309881) (lf 122052099407904) (lf 1812062219)) (node (lf 91277957943850287122169894) (lf 1035953265466703877) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 43435743043599) (lf 9150548930943806783542) (lf 43435743043599) (lf 43435743043599)) (node (lf 7315693645) (lf 124807320944672) (lf 7315693645) (lf 7315693645))) (node (node (lf 12013756563) (lf 3408231) (lf 140750642249788) (lf 12013756563)) (node (lf 31339772698647) (lf 918834390145531958) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415255) (lf 1035940071326990412) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007219) (lf 999900278990553144) (lf 2007219) (lf 2007219))) (node (node (lf 120407194820747) (lf 10604306484) (lf 120407194820747) (lf 120407194820747)) (node (lf 69823216705583) (lf 95662746533934) (lf 69823216705583) (lf 69823216705583)) (node (lf 14967070935) (lf 9150666042126304673878) (lf 14967070935) (lf 14967070935)) (node (lf 1024123) (lf 999876089398689804) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1597587) (lf 3293461) (lf 6789194535126662774806) (lf 1597587)) (node (lf 7046766629) (lf 1026922978548154426) (lf 7046766629) (lf 7046766629)) (node (lf 5973352521) (lf 981902372551442484) (lf 5973352521) (lf 5973352521)) (node (lf 132506789404841) (lf 1022408384810631188) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13758472331) (lf 3227973) (lf 140752387293216) (lf 13758472331)) (node (lf 8781505959783715651726) (lf 1117019159478976517) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027432137) (lf 9298239977124063477814) (lf 14027432137) (lf 14027432137)) (node (lf 7584210991) (lf 17181728800) (lf 7584210991) (lf 7584210991))) (node (node (lf 10256777044238889312262) (lf 3441009) (lf 1153049060707205182) (lf 10256777044238889312262)) (node (lf 135802505322647) (lf 1116994972773449786) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426882073) (lf 8486529206778466173004) (lf 66526426882073) (lf 66526426882073)) (node (lf 8389566517) (lf 127550328954940) (lf 8389566517) (lf 8389566517))) (node (node (lf 105014031999119) (lf 131951999639664) (lf 105014031999119) (lf 105014031999119)) (node (lf 140200551866551) (lf 7896044228741662457902) (lf 140200551866551) (lf 140200551866551)) (node (lf 14899937488) (lf 9298276025712291807322) (lf 14899937488) (lf 14899937488)) (node (lf 140754468946164) (lf 1153043559793541132) (lf 140754468946164) (lf 140754468946164)))) (node (node (node (lf 1171591) (lf 3457315) (lf 7969885235038023893014) (lf 1171591)) (node (lf 3959775267) (lf 1117004866834595916) (lf 3959775267) (lf 3959775267)) (node (lf 6107553867) (lf 1135033558256894004) (lf 6107553867) (lf 6107553867)) (node (lf 893027) (lf 82470016352278) (lf 893027) (lf 893027))) (node (node (lf 783713206178758790) (lf 3178833) (lf 855775192826740774) (lf 783713206178758790)) (node (lf 16174686383) (lf 1135043454599921784) (lf 16174686383) (lf 16174686383)) (node (lf 14430134467) (lf 1035930175722340410) (lf 14430134467) (lf 14430134467)) (node (lf 13577312605488510992464) (lf 124805710315558) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5972893719) (lf 3539321) (lf 1153049061244076102) (lf 5972893719)) (node (lf 11511025036863824265240) (lf 131951999451214) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1777817) (lf 1035945568885194830) (lf 1777817) (lf 1777817)) (node (lf 7986798647) (lf 1022435875822960708) (lf 7986798647) (lf 7986798647))) (node (node (lf 2617548835) (lf 1035923578652311557) (lf 2617548835) (lf 2617548835)) (node (lf 17181425840) (lf 1135002771931119662) (lf 17181425840) (lf 17181425840)) (node (lf 107598678076773038304280644) (lf 9372081023002843512934) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 17249067261) (lf 140747018076174) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 598057) (lf 3522863) (lf 140747823611930) (lf 598057)) (node (lf 15906250893) (lf 981902375571374166) (lf 15906250893) (lf 15906250893)) (node (lf 100344827939109294114947084) (lf 7896125297933001785398) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941675) (lf 936833391532834842) (lf 1941675) (lf 1941675))) (node (node (lf 14026940557) (lf 3440987) (lf 1153040263674527792) (lf 14026940557)) (node (lf 12550824099) (lf 1116988375703683118) (lf 12550824099) (lf 12550824099)) (node (lf 134154915709076) (lf 8486529196882861523002) (lf 134154915709076) (lf 134154915709076)) (node (lf 9445818463007429755056) (lf 1022431476434206768) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 50031738707979) (lf 3539327) (lf 50031738707979) (lf 50031738707979)) (node (lf 94905178124558541550665754) (lf 1035953269224816740) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1126021967331868874) (lf 1144040757645852750) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 13872496543863466164312) (lf 124809468690524) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1026913085091496068) (lf 125351036878855) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13758931139) (lf 9372026949020989390894) (lf 13758931139) (lf 13758931139)) (node (lf 131407277777063) (lf 76972458213388) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162371) (lf 999877188910809102) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 548899) (lf 3260685) (lf 828744798566613014) (lf 548899)) (node (lf 6715398561535624495238) (lf 1035927978913873974) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1035937878814244998) (lf 1026932871938015284) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66527500738601) (lf 1022421578547707918) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10403029131) (lf 3440955) (lf 999906875724562464) (lf 10403029131)) (node (lf 105015240155303) (lf 1080989263955099748) (lf 105015240155303) (lf 105015240155303)) (node (lf 100949364644899552838074382) (lf 8855419040162426601526) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175177933) (lf 114355853721632) (lf 16175177933) (lf 16175177933))) (node (node (lf 10182836929063844724740) (lf 3211625) (lf 999913472794427452) (lf 10182836929063844724740)) (node (lf 93696104703966975552176150) (lf 1026920781202620470) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804653068487) (lf 1144026463994495052) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023603) (lf 104460248924220) (lf 2023603) (lf 2023603))) (node (node (lf 10335977612) (lf 102265185058823) (lf 10335977612) (lf 10335977612)) (node (lf 12819325111) (lf 1080959575597154350) (lf 12819325111) (lf 12819325111)) (node (lf 14967038111) (lf 9372062999808240975958) (lf 14967038111) (lf 14967038111)) (node (lf 2072827) (lf 7231916387398939181068) (lf 2072827) (lf 2072827)))) (node (node (node (lf 172037) (lf 3227927) (lf 7674674279463350894614) (lf 172037)) (node (lf 11342766245) (lf 1080966174210916410) (lf 11342766245) (lf 11342766245)) (node (lf 14027399367) (lf 1035947767908483124) (lf 14027399367) (lf 14027399367)) (node (lf 132506789388489) (lf 124804502355988) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1171471) (lf 3162439) (lf 1153022670682914852) (lf 1171471)) (node (lf 62125695688721) (lf 1144040757645852677) (lf 62125695688721) (lf 62125695688721)) (node (lf 16174948497) (lf 9372080996614564446262) (lf 16174948497) (lf 16174948497)) (node (lf 8523735119) (lf 90166597746724) (lf 8523735119) (lf 8523735119))) (node (node (lf 118208171532435) (lf 3359091) (lf 1153035866970128452) (lf 118208171532435)) (node (lf 9076653869361651925142) (lf 963882481047224396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691900403601495359512) (lf 9371972922318135263308) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16980549861) (lf 17181925436) (lf 16980549861) (lf 16980549861))) (node (node (lf 855771350710796430) (lf 138549069406332) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 105015642808479) (lf 8855274920576303972398) (lf 105015642808479) (lf 105015642808479)) (node (lf 17181638864) (lf 9298194966416557129828) (lf 17181638864) (lf 17181638864)) (node (lf 14093884496544902529086) (lf 675618011578810382) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 139271) (lf 3227941) (lf 8191291199919214952470) (lf 139271)) (node (lf 1532075) (lf 1144026464598868044) (lf 1532075) (lf 1532075)) (node (lf 14698504387) (lf 1144046255204073524) (lf 14698504387) (lf 14698504387)) (node (lf 909411) (lf 1022425977131155478) (lf 909411) (lf 909411))) (node (node (lf 3288473615) (lf 3342673) (lf 8191291208715307974694) (lf 3288473615)) (node (lf 1974449) (lf 1144052852273938437) (lf 1974449) (lf 1974449)) (node (lf 14564352197) (lf 1144016568389845050) (lf 14564352197) (lf 14564352197)) (node (lf 13577312605488242360368) (lf 1022431475763118118) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 3825475609) (lf 3391869) (lf 1153043564356943952) (lf 3825475609)) (node (lf 12416639129) (lf 981902377114878038) (lf 12416639129) (lf 12416639129)) (node (lf 16711884953) (lf 1035947767908483150) (lf 16711884953) (lf 16711884953)) (node (lf 16712130775) (lf 140752723673156) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013838499) (lf 1135002772669693998) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 9298122879135705120814) (lf 4765294659) (lf 4765294659)) (node (lf 134705812644005) (lf 9372081032898448162936) (lf 134705812644005) (lf 134705812644005)) (node (lf 17249067257) (lf 1153018271159943182) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1384583) (lf 3309873) (lf 90163980304416) (lf 1384583)) (node (lf 1062946280492531852) (lf 1080981567373705302) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 130306155323589) (lf 9150503894947532996662) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958059) (lf 1044959918455324698) (lf 1958059) (lf 1958059))) (node (node (lf 1543675923) (lf 3195229) (lf 855785088431390776) (lf 1543675923)) (node (lf 31339638579237) (lf 102265185058868) (lf 31339638579237) (lf 31339638579237)) (node (lf 52232775721031) (lf 9150620990736868098106) (lf 52232775721031) (lf 52232775721031)) (node (lf 958515) (lf 140752723509296) (lf 958515) (lf 958515))) (node (node (lf 1270064576834265098) (lf 112159246352389) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 105015911276699) (lf 1080990365010231398) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224371956382669815962) (lf 1135043453861691470) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905775325369) (lf 1044959923018727518) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 56628540153895) (lf 131950455947316) (lf 56628540153895) (lf 56628540153895)) (node (lf 15369609413) (lf 837769590141796404) (lf 15369609413) (lf 15369609413)) (node (lf 135805189808295) (lf 1022425976460066828) (lf 135805189808295) (lf 135805189808295)) (node (lf 3293443) (lf 1153003977911222292) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138823) (lf 3244303) (lf 999881586956828694) (lf 1138823)) (node (lf 8486322024707295297670) (lf 1144014369836744758) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646665) (lf 1135019264605519924) (lf 1646665) (lf 1646665)) (node (lf 108807751456828358694338600) (lf 1022435872199081998) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11476885643) (lf 3195197) (lf 999913472794427424) (lf 11476885643)) (node (lf 131403519221903) (lf 1135032459483644004) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535523155985) (lf 8486529194683838267446) (lf 44535523155985) (lf 44535523155985)) (node (lf 1941733) (lf 6644531232) (lf 1941733) (lf 1941733))) (node (node (lf 10268876947) (lf 3342697) (lf 127550328897596) (lf 10268876947)) (node (lf 105015777091735) (lf 1144014371514466358) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061571270) (lf 9150548943038434689100) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1859763) (lf 108858295500860) (lf 1859763) (lf 1859763))) (node (node (lf 10335977612) (lf 10604306510) (lf 10335977612) (lf 10335977612)) (node (lf 12819292335) (lf 6863008546213539004462) (lf 12819292335) (lf 12819292335)) (node (lf 140202699612319) (lf 9150612001129799385178) (lf 140202699612319) (lf 140202699612319)) (node (lf 2072701) (lf 140746884087820) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1220741) (lf 3162395) (lf 1153022669743390742) (lf 1220741)) (node (lf 11879653541) (lf 112159246368844) (lf 11879653541) (lf 11879653541)) (node (lf 14564270277) (lf 1144034160575987764) (lf 14564270277) (lf 14564270277)) (node (lf 136905372803241) (lf 1022439171136667668) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 9961593105863934074886) (lf 3293511) (lf 1153030367264423972) (lf 9961593105863934074886)) (node (lf 11216124826914795094032) (lf 1135039055815114757) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5839151171) (lf 8412634134196832010298) (lf 5839151171) (lf 5839151171)) (node (lf 17114734831) (lf 1022425978070679588) (lf 17114734831) (lf 17114734831))) (node (node (lf 7895918115861830975622) (lf 3506547) (lf 936857580318883910) (lf 7895918115861830975622)) (node (lf 1515577) (lf 1080976071359070284) (lf 1515577) (lf 1515577)) (node (lf 14564384969) (lf 9371981929517390020684) (lf 14564384969) (lf 14564384969)) (node (lf 8523817079) (lf 1022431477373730878) (lf 8523817079) (lf 8523817079))) (node (node (lf 999903581552427150) (lf 95661001654277) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 9371806279240076607646) (lf 8043699246124900122670) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 811043) (lf 9298276031209849946212) (lf 811043) (lf 811043)) (node (lf 140204310257855) (lf 8191029986742780477454) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 139269) (lf 3162407) (lf 1153043560464629782) (lf 139269)) (node (lf 11745452171) (lf 126450682937349) (lf 11745452171) (lf 11745452171)) (node (lf 51132727140427) (lf 7527109351664846848054) (lf 51132727140427) (lf 51132727140427)) (node (lf 811083) (lf 124804904779802) (lf 811083) (lf 811083))) (node (node (lf 5435957261) (lf 3178841) (lf 1153049059096592422) (lf 5435957261)) (node (lf 1466419) (lf 819750800296689710) (lf 1466419) (lf 1466419)) (node (lf 14564237461) (lf 9298122885732774887482) (lf 14564237461) (lf 14564237461)) (node (lf 141303419314353) (lf 1044959919260631078) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12416393367) (lf 3506557) (lf 1153049062452035672) (lf 12416393367)) (node (lf 1116994424628641944) (lf 1135024764445753430) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 51133398278171) (lf 1144034160575987790) (lf 51133398278171) (lf 51133398278171)) (node (lf 17114783927) (lf 140750776721478) (lf 17114783927) (lf 17114783927))) (node (node (lf 1351717) (lf 102263641554996) (lf 1351717) (lf 1351717)) (node (lf 13624729795) (lf 9298140893534214635566) (lf 13624729795) (lf 13624729795)) (node (lf 9003056068993060733092) (lf 1022398488668962828) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 17249050873) (lf 1153029266276384782) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1646737) (lf 3408183) (lf 140748628738080) (lf 1646737)) (node (lf 1433647) (lf 1135024762902249558) (lf 1433647) (lf 1433647)) (node (lf 936861435992506508) (lf 1026920777310126134) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056363) (lf 124805575901216) (lf 2056363) (lf 2056363))) (node (node (lf 5570224147) (lf 3277151) (lf 8191246182614638837816) (lf 5570224147)) (node (lf 33538661720085) (lf 119857371365428) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232641372183) (lf 9298239979323086733370) (lf 52232641372183) (lf 52232641372183)) (node (lf 811091) (lf 124806918275128) (lf 811091) (lf 811091))) (node (node (lf 14698143899) (lf 125353386082309) (lf 14698143899) (lf 14698143899)) (node (lf 1126002723126591642) (lf 1117024659587399792) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 191323345494092) (lf 8855419057754612645974) (lf 191323345494092) (lf 191323345494092)) (node (lf 141303956185273) (lf 639588115048153100) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 88859811084653856798556166) (lf 138547525812276) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630151028807) (lf 1116992771199516724) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076843046387410583718) (lf 1044959917515800588) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3547567) (lf 999880487445200916) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155655) (lf 3260681) (lf 1153022669609173012) (lf 155655)) (node (lf 100617059377319) (lf 837769595309211702) (lf 100617059377319) (lf 100617059377319)) (node (lf 98530627489893313900199942) (lf 1026922976333217844) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273498697) (lf 124804099473422) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1138699) (lf 3211577) (lf 999900278654697504) (lf 1138699)) (node (lf 34637904994319) (lf 1117012563415990362) (lf 34637904994319) (lf 34637904994319)) (node (lf 52232238784583) (lf 1144014369366589494) (lf 52232238784583) (lf 52232238784583)) (node (lf 8389533805) (lf 6644269088) (lf 8389533805) (lf 8389533805))) (node (node (lf 10403111059) (lf 3424613) (lf 1153043562746331192) (lf 10403111059)) (node (lf 1499191) (lf 138549069316148) (lf 1499191) (lf 1499191)) (node (lf 122610110881991) (lf 963882476215320652) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056437) (lf 936849884207251512) (lf 2056437) (lf 2056437))) (node (node (lf 14698373275) (lf 95668115922990) (lf 14698373275) (lf 14698373275)) (node (lf 1564735) (lf 1144052854421438588) (lf 1564735) (lf 1564735)) (node (lf 69825364418639) (lf 9150621006130030886998) (lf 69825364418639) (lf 69825364418639)) (node (lf 9187586568371679461560) (lf 1153003977374351372) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1335435) (lf 3195157) (lf 747680005542428694) (lf 1335435)) (node (lf 7046766631) (lf 102263641718842) (lf 7046766631) (lf 7046766631)) (node (lf 5436416069) (lf 136347495546932) (lf 5436416069) (lf 5436416069)) (node (lf 128108608659657) (lf 1022399588717477908) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1207006482449645572) (lf 3547567) (lf 140751984590880) (lf 1207006482449645572)) (node (lf 7010555477762724118670) (lf 1080990361923141637) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12396576851988690042896) (lf 9150620988537844842550) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7584211047) (lf 138003608223776) (lf 7584211047) (lf 7584211047))) (node (node (lf 10256632912558071889926) (lf 3285391) (lf 1153035866567475262) (lf 10256632912558071889926)) (node (lf 100617327796375) (lf 1026922980225876026) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 9150566957436944203852) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121131109) (lf 6644531260) (lf 8121131109) (lf 8121131109))) (node (node (lf 105014032031887) (lf 125354929872996) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325151) (lf 9371765740242601426990) (lf 17114325151) (lf 17114325151)) (node (lf 17248805073) (lf 9150666044325327929434) (lf 17248805073) (lf 17248805073)) (node (lf 114852565098911132447113276) (lf 1153035863212032012) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 188423) (lf 3277089) (lf 140747555176470) (lf 188423)) (node (lf 15637881001) (lf 1035940071326973957) (lf 15637881001) (lf 15637881001)) (node (lf 1663051) (lf 1144039658134208564) (lf 1663051) (lf 1663051)) (node (lf 9150666052579047833768) (lf 1022407285433204758) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 711647915559436422) (lf 3440975) (lf 1153018272770555942) (lf 711647915559436422)) (node (lf 16174686383) (lf 1144046255808168048) (lf 16174686383) (lf 16174686383)) (node (lf 1728707) (lf 9371864826031473524794) (lf 1728707) (lf 1728707)) (node (lf 1144046262788341934) (lf 1022413883576811558) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1677910037) (lf 3424633) (lf 999907975236386886) (lf 1677910037)) (node (lf 66524279136281) (lf 119857371365454) (lf 66524279136281) (lf 66524279136281)) (node (lf 14564384921) (lf 9372062994310682837068) (lf 14564384921) (lf 14564384921)) (node (lf 8523800663) (lf 140752723623998) (lf 8523800663) (lf 8523800663))) (node (node (lf 158331889188880) (lf 963865986829303854) (lf 158331889188880) (lf 158331889188880)) (node (lf 12752191664) (lf 981880382318821422) (lf 12752191664) (lf 12752191664)) (node (lf 1876069) (lf 9372026979807314968678) (lf 1876069) (lf 1876069)) (node (lf 9445881521099197104318) (lf 936826793187606542) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 598033) (lf 3326247) (lf 1153012774407028762) (lf 598033)) (node (lf 11476967565) (lf 138546787237893) (lf 11476967565) (lf 11476967565)) (node (lf 51132458639373) (lf 9297996782744185028662) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941731) (lf 124804905009178) (lf 1941731) (lf 1941731))) (node (node (lf 11879456911) (lf 3342681) (lf 1153030368069730352) (lf 11879456911)) (node (lf 12550856883) (lf 981880386882322478) (lf 12550856883) (lf 12550856883)) (node (lf 134154915823764) (lf 9150566947541339553850) (lf 134154915823764) (lf 134154915823764)) (node (lf 8892402629997261095088) (lf 1022421580829409328) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 972878684850667668) (lf 3441023) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 33539064487979) (lf 1117012564959494234) (lf 33539064487979) (lf 33539064487979)) (node (lf 104576584816600607743361050) (lf 1080990361923141710) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 66528440295513) (lf 1044959922079203408) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10773348927599102173188) (lf 117656804573236) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 97926681079912863791333380) (lf 9371981913024715604014) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798886) (lf 1022408384273760268) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 17249018097) (lf 8191291195521168441358) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 286731) (lf 3178765) (lf 1153035863748902932) (lf 286731)) (node (lf 127005338427555) (lf 981884783385329718) (lf 127005338427555) (lf 127005338427555)) (node (lf 127008023060679) (lf 112155421147188) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642341) (lf 1022418280012775438) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 2885804043) (lf 3326265) (lf 17180360736) (lf 2885804043)) (node (lf 91277957943849737030778894) (lf 1035953267547095140) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 52232104501263) (lf 9298122883533751631926) (lf 52232104501263) (lf 52232104501263)) (node (lf 8389501005) (lf 107758783856672) (lf 8389501005) (lf 8389501005))) (node (node (lf 14161240211) (lf 3424615) (lf 972886377069330492) (lf 14161240211)) (node (lf 34638307581975) (lf 100066161967158) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976631495) (lf 1080976068271784012) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056439) (lf 1044959920468590648) (lf 2056439) (lf 2056439))) (node (node (lf 120409073901723) (lf 100066161770501) (lf 120409073901723) (lf 120409073901723)) (node (lf 69823216672815) (lf 963865983540690990) (lf 69823216672815) (lf 69823216672815)) (node (lf 17114587355) (lf 9298239994716249522262) (lf 17114587355) (lf 17114587355)) (node (lf 1040507) (lf 140746883858444) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1597603) (lf 3326229) (lf 1153018271696814102) (lf 1597603)) (node (lf 3825606697) (lf 1026922978682372154) (lf 3825606697) (lf 3825606697)) (node (lf 7047094345) (lf 1117010363385823284) (lf 7047094345) (lf 7047094345)) (node (lf 136904835915977) (lf 1022413882368851988) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1187981) (lf 3260741) (lf 140753058463776) (lf 1187981)) (node (lf 8781505959783715618958) (lf 1117019160485757030) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16174948557) (lf 9372026953419035902006) (lf 16174948557) (lf 16174948557)) (node (lf 8523735143) (lf 17181925408) (lf 8523735143) (lf 8523735143))) (node (node (lf 100615985504407) (lf 3457393) (lf 7674737355146901635140) (lf 100615985504407)) (node (lf 135801968320663) (lf 1135009371282964538) (lf 135801968320663) (lf 135801968320663)) (node (lf 1549304248486510664) (lf 8855464088253328293964) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 7852564533) (lf 127558583386172) (lf 7852564533) (lf 7852564533))) (node (node (lf 122606218043535) (lf 136350046150776) (lf 122606218043535) (lf 122606218043535)) (node (lf 105015911243935) (lf 8043618181331607306286) (lf 105015911243935) (lf 105015911243935)) (node (lf 17181688024) (lf 9372063002007264231514) (lf 17181688024) (lf 17181688024)) (node (lf 139105000128748) (lf 1153049057351761932) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 1237127) (lf 3522851) (lf 8191246163922941165590) (lf 1237127)) (node (lf 3959775243) (lf 1135019264605519877) (lf 3959775243) (lf 3959775243)) (node (lf 13758980291) (lf 1144040757645852724) (lf 13758980291) (lf 13758980291)) (node (lf 1007725) (lf 124804636573718) (lf 1007725) (lf 1007725))) (node (node (lf 1187857) (lf 3211601) (lf 140748628918310) (lf 1187857)) (node (lf 1450153) (lf 1144050653250650117) (lf 1450153) (lf 1450153)) (node (lf 14430134419) (lf 1080966172667134010) (lf 14430134419) (lf 14430134419)) (node (lf 13577312605488510992432) (lf 1022421580158320678) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 2214797333) (lf 3187075) (lf 999913472794525776) (lf 2214797333)) (node (lf 11511308765289750265880) (lf 136350046027854) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 16711885001) (lf 1080981565829988430) (lf 16711885001) (lf 16711885001)) (node (lf 7986667575) (lf 124807723843652) (lf 7986667575) (lf 7986667575))) (node (node (lf 87650737709102135901454371) (lf 1035923580867362862) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 140750240546992) (lf 1144009971320078382) (lf 140750240546992) (lf 140750240546992)) (node (lf 107598678076773038304280612) (lf 9298276037806919712880) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 17249067261) (lf 1153011674090078222) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 79791760605869320014184452) (lf 3178801) (lf 1153035864151556122) (lf 79791760605869320014184452)) (node (lf 15906152589) (lf 1026938371845161046) (lf 15906152589) (lf 15906152589)) (node (lf 100344827939107644646129676) (lf 8043699250522946633782) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1958115) (lf 1022431474957811738) (lf 1958115) (lf 1958115))) (node (node (lf 14027202705) (lf 3473755) (lf 140749300269104) (lf 14027202705)) (node (lf 12550824083) (lf 1135002774213197870) (lf 12550824083) (lf 12550824083)) (node (lf 1761367) (lf 9298185936127558189114) (lf 1761367) (lf 1761367)) (node (lf 974965) (lf 124806381666352) (lf 974965) (lf 974965))) (node (node (lf 1270046982567772170) (lf 95666571689989) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 94905178124558541550600218) (lf 1117018062517633124) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1126021967331868826) (lf 1117024657037197390) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 13872496543863466164280) (lf 127558583386204) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1368103) (lf 125353386082356) (lf 1368103) (lf 1368103)) (node (lf 15369543875) (lf 9298276001523035996206) (lf 15369543875) (lf 15369543875)) (node (lf 135805324288167) (lf 124803965485068) (lf 135805324288167) (lf 135805324288167)) (node (lf 3195139) (lf 140747018567694) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326221) (lf 891795194289324054) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 1080963975187660854) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466154191170060422) (lf 1035940071326974004) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642313) (lf 1022424877082640398) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10403045515) (lf 3473723) (lf 999907975236206624) (lf 10403045515)) (node (lf 97318524477583) (lf 1117018059967332359) (lf 97318524477583) (lf 97318524477583)) (node (lf 1712209) (lf 9150566945342316298294) (lf 1712209) (lf 1712209)) (node (lf 1974509) (lf 124808529051680) (lf 1974509) (lf 1974509))) (node (node (lf 1243006692703223812) (lf 3228009) (lf 140751447654460) (lf 1243006692703223812)) (node (lf 93696104730988573316399126) (lf 1080963976731164726) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122609976533143) (lf 8043744298613848326220) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056419) (lf 124807320944700) (lf 2056419) (lf 2056419))) (node (node (lf 10335977612) (lf 102265185689658) (lf 10335977612) (lf 10335977612)) (node (lf 12819325103) (lf 1116988373152989230) (lf 12819325103) (lf 12819325103)) (node (lf 17114587295) (lf 9372081014206750490710) (lf 17114587295) (lf 17114587295)) (node (lf 2089211) (lf 8191147079233580695564) (lf 2089211) (lf 2089211)))) (node (node (node (lf 303109) (lf 3277079) (lf 7969822184643240591382) (lf 303109)) (node (lf 11879653543) (lf 1116994971229945914) (lf 11879653543) (lf 11879653543)) (node (lf 14564270279) (lf 1080983764853276724) (lf 14564270279) (lf 14564270279)) (node (lf 132506789388457) (lf 1022424877485293588) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 43433863553039) (lf 3211591) (lf 140748494700580) (lf 43433863553039)) (node (lf 1369121227842846736) (lf 1144040758115811430) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1080978823225868432) (lf 918836583800078394) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8523735087) (lf 124805576097828) (lf 8523735087) (lf 8523735087))) (node (node (lf 118209782145171) (lf 3391859) (lf 1153040265016705092) (lf 118209782145171)) (node (lf 9076626847213796245654) (lf 981896879556739148) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691900403601495359512) (lf 8855473095452583051340) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2072821) (lf 1022424880303865918) (lf 2072821) (lf 2072821))) (node (node (lf 999886538786652302) (lf 139648581017726) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 140200551833775) (lf 9150422825756193669166) (lf 140200551833775) (lf 140200551833775)) (node (lf 827491) (lf 9371981942711529554020) (lf 827491) (lf 827491)) (node (lf 14093884496544902398014) (lf 6124994650483552600078) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 204807) (lf 3260709) (lf 1153035863883120662) (lf 204807)) (node (lf 1400971) (lf 117656804573262) (lf 1400971) (lf 1400971)) (node (lf 14698504331) (lf 1135043453861691444) (lf 14698504331) (lf 14698504331)) (node (lf 1007727) (lf 1022431474689376278) (lf 1007727) (lf 1007727))) (node (node (lf 5435957263) (lf 3408215) (lf 1153035864956862502) (lf 5435957263)) (node (lf 16174686353) (lf 1144052852273938439) (lf 16174686353) (lf 16174686353)) (node (lf 14564352149) (lf 8043744288718243676218) (lf 14564352149) (lf 14564352149)) (node (lf 13577312604388730732592) (lf 1022435873809694758) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5972959257) (lf 3416479) (lf 1153049061915164752) (lf 5972959257)) (node (lf 16711622839) (lf 1026938373388664918) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 1080983764853276750) (lf 1794139) (lf 1794139)) (node (lf 16712130743) (lf 1022431477910601798) (lf 16712130743) (lf 16712130743))) (node (node (lf 11476983971) (lf 1144009971790233646) (lf 11476983971) (lf 11476983971)) (node (lf 5570617411) (lf 9371909855430677545006) (lf 5570617411) (lf 5570617411)) (node (lf 128108474179749) (lf 16845135932) (lf 128108474179749) (lf 128108474179749)) (node (lf 17249067249) (lf 1153022669206519822) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1646727) (lf 3375413) (lf 999889283538255904) (lf 1646727)) (node (lf 129754184630412) (lf 1117010364392734806) (lf 129754184630412) (lf 129754184630412)) (node (lf 114912724033677) (lf 9298077847537477845046) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859787) (lf 140747823931418) (lf 1859787) (lf 1859787))) (node (node (lf 1812111379) (lf 3277149) (lf 140749836877880) (lf 1812111379)) (node (lf 33538930286629) (lf 112160789856308) (lf 33538930286629) (lf 33538930286629)) (node (lf 52232775720983) (lf 9298194943326812946490) (lf 52232775720983) (lf 52232775720983)) (node (lf 974947) (lf 140749300523056) (lf 974947) (lf 974947))) (node (node (lf 10671579283) (lf 9060335621) (lf 10671579283) (lf 10671579283)) (node (lf 1126004372998078634) (lf 1117019162029260902) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 68725718605901) (lf 1144050653250650190) (lf 68725718605901) (lf 68725718605901)) (node (lf 136905641238713) (lf 140752387334238) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 56628003266595) (lf 136347495333895) (lf 56628003266595) (lf 56628003266595)) (node (lf 8412634141899923931268) (lf 918834384642424884) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266394310) (lf 1022431474018287628) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3326211) (lf 738671705165398036) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204359) (lf 3260687) (lf 140747554947094) (lf 1204359)) (node (lf 1384489) (lf 1144014369970962486) (lf 1384489) (lf 1384489)) (node (lf 4899528773) (lf 1144026463994478644) (lf 4899528773) (lf 4899528773)) (node (lf 108807751488355205487591464) (lf 124804099964942) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 13624369291) (lf 3244349) (lf 1044949469739221024) (lf 13624369291)) (node (lf 105015105904783) (lf 1144039658134208517) (lf 105015105904783) (lf 105015105904783)) (node (lf 62127843434569) (lf 8855464076158700388406) (lf 62127843434569) (lf 62127843434569)) (node (lf 16980484301) (lf 15234465824) (lf 16980484301) (lf 16980484301))) (node (node (lf 1220755) (lf 3359083) (lf 17180622908) (lf 1220755)) (node (lf 101717107859607) (lf 918836589168787514) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191327264458147414166) (lf 9298122895628379537484) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1728691) (lf 124807857881148) (lf 1728691) (lf 1728691))) (node (node (lf 1212556) (lf 117658348478550) (lf 1212556) (lf 1212556)) (node (lf 12819292319) (lf 7527091332868290822190) (lf 12819292319) (lf 12819292319)) (node (lf 140202699579551) (lf 9298185953719744233562) (lf 140202699579551) (lf 140202699579551)) (node (lf 14020088513050675347548) (lf 7674728317161321299980) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1351813) (lf 3195163) (lf 855766396733718550) (lf 1351813)) (node (lf 12416524453) (lf 963882479503720524) (lf 12416524453) (lf 12416524453)) (node (lf 15638012101) (lf 1035953265466703924) (lf 15638012101) (lf 15638012101)) (node (lf 9150666052579048063176) (lf 1044959918052671508) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 96216999387275) (lf 3342663) (lf 1153035864822644772) (lf 96216999387275)) (node (lf 1369155862660448272) (lf 1135039055815114759) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 6107586627) (lf 8486421110491804434490) (lf 6107586627) (lf 6107586627)) (node (lf 16175194287) (lf 1022431475628900388) (lf 16175194287) (lf 16175194287))) (node (node (lf 7896026202252887867526) (lf 3539315) (lf 8191291226307494019142) (lf 7896026202252887867526)) (node (lf 31339772813353) (lf 1117004868378099788) (lf 31339772813353) (lf 31339772813353)) (node (lf 16711885015) (lf 9150666036628746534988) (lf 16711885015) (lf 16711885015)) (node (lf 8121147495) (lf 1022435875420307518) (lf 8121147495) (lf 8121147495))) (node (node (lf 158331889188880) (lf 819750798753185838) (lf 158331889188880) (lf 158331889188880)) (node (lf 12819308721) (lf 8855355985369596788782) (lf 12819308721) (lf 12819308721)) (node (lf 1876195) (lf 9372063007504822370404) (lf 1876195) (lf 1876195)) (node (lf 140203773386943) (lf 1153003977508569102) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 335877) (lf 3211559) (lf 1153049058022850582) (lf 335877)) (node (lf 12550758563) (lf 126452897726542) (lf 12550758563) (lf 12550758563)) (node (lf 51132727140421) (lf 837769591484006454) (lf 51132727140421) (lf 51132727140421)) (node (lf 811051) (lf 1022407285701640218) (lf 811051) (lf 811051))) (node (node (lf 3288604689) (lf 3211609) (lf 1153022671488221232) (lf 3288604689)) (node (lf 3691421747) (lf 837765198806204462) (lf 3691421747) (lf 3691421747)) (node (lf 16443449493) (lf 9371909862027747311674) (lf 16443449493) (lf 16443449493)) (node (lf 132506789224625) (lf 140752723427366) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14563877015) (lf 3539325) (lf 140752387293276) (lf 14563877015)) (node (lf 1531963) (lf 1144031963700510806) (lf 1531963) (lf 1531963)) (node (lf 51133398212635) (lf 1080989262411497550) (lf 51133398212635) (lf 51133398212635)) (node (lf 16577781975) (lf 140752723689542) (lf 16577781975) (lf 16577781975))) (node (node (lf 10773132748219717271556) (lf 112155286732805) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14161600707) (lf 9371927869829187059758) (lf 14161600707) (lf 14161600707)) (node (lf 9003074083391570215076) (lf 1022399588180606988) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 17249050865) (lf 891790797719519246) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1384601) (lf 3424567) (lf 936845484885409824) (lf 1384601)) (node (lf 26941189349415) (lf 1144031962157006934) (lf 26941189349415) (lf 26941189349415)) (node (lf 1062963875027697804) (lf 1035927976699084854) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1663147) (lf 124805710135328) (lf 1663147) (lf 1663147))) (node (node (lf 3422773267) (lf 3318163) (lf 1153030368606601272) (lf 3422773267)) (node (lf 93091568025198314593337380) (lf 125354929586228) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038939215151174) (lf 9372026955618059157562) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 811059) (lf 855785090914435128) (lf 811059) (lf 811059))) (node (node (lf 12550627475) (lf 126452897726469) (lf 12550627475) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 1135039058096914544) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826911) (lf 9298140915524447191126) (lf 1826911) (lf 1826911)) (node (lf 136904835801273) (lf 7674485122781442850828) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 88859811120682653817520134) (lf 139646432870405) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 56630687899719) (lf 1135007169977434164) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870067985174806694) (lf 140752723214348) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3383707) (lf 140747420729364) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p37326 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b4c24986cd0922092c1b382b3016a180c1fc8b970e060aac625864109f607bc18b8bfc8f731a5c62886a90f6a15fc3518c1b0f261a0c3a38c2f12221ee490291e092231d14625874917fa19b433292148f6b1a8c60d928b18b248cc93d895b12a624c44b1891112c21ed437d9282a42b0e1c1c68b9704260b0c15447b58d2e3144354869d188616dc3c9866d0cca1ed41c3838b071a2ff45cb82c3242a0aa2919c5772466131461c5283a3da4a2c62c929113f24a0c617928d0e922ff4582839f02720f3416182d3037206f40bc80c8a51b1a5c628928b18b21aa43c9928d0f694a461c3838d172e4a3e16183cca5071a5c628928b18b21aa43a39283251b1a74621872b0b6e1a8c60d879312c2259c4b1894912a624e493d8703097248ca945d1ed0cd219943e383a716094a26440928192622442919c66b0cd215dc2b68c38a2d7165c8b551e58f260e2c8f2521583de084c90a8c4aa3db1f6c62c9281187247b462886950d26306c9198c56a3db1f6c62c9289250247b2944c7db18b21aa491d8c090f1e19b433292890f661ee493b873b0e921d1c1c3838d18962ff46178b97160a084c09c82a9078a0ce2944d2890d46306a944c7db18b24a0461c8683240a4a1e3508c56a50b2584448878f0f6a1bec1b55283a41a309a940c4c50cd219ac2b9817d160949fe8c78952a4fb1b3c15982a8a4f71e4c341879f0e561a746215279880a3d7a461c963118547c62dc91f0a4ef1d1435787b2a4eb19dc38d8572a4e710142f2527181ce031a937c53b0b41485e21f808486fb1144262857284c31e6c130837d22ce0bb41779216a4db02cc0cd526b908220f64a7883ca4d3211c8b2d1cd00dd09863cd867f04be09848b25267908a22264a08888a4cb2394446c8ff1119498e25d8500a49b14ec92643778e2a0dda930c6a90f65497e35f86e8a4bb2494331525b8d7a1f0292cc7ad0e1615b24aac75b0f811fe63fc8954a4af126c36952038f22112c34792028fff1ffc4a987a0a4ab1e6c12d839706f5494e12d8680a4a30fd423d524f82f60eaa926c4c30a41492e386871f09cd49163519244a49314a4273524784aa4916059827691d3258c47452438f1e1ee2920c7370f5948fe35a87b8a47b1af43e3523ba41e2c1291cc7490f6d48de0838142a46b306c919d21d184d483e12a817b0f36483a8eec33d23b90eae3cd82e707560de2918c4c7099200c2292c76302720cea28fc5250e26147a917c6b70f1e1d241c787b4a3db47b461c522d8f1e1d1435787b48bd316e42f4522b8a7616b2914c3b10f850ede1db87c2a44f08ec11a85daa44b17042e28216a44745bc3d9491f86aa0f2a478c7ff123e198a3fdc7fb11e148862a68084a43f1e6c1be521d8d1e15dc90dc5850f1e486c3cf89530ffe23a44b0917ea437161422686b50f1e1bbc37987b32316159290cc95711d5485e22b84550061113e229844f0061462e8c588eaa3cf1a8c8f352158c06179a909d1f512cd48462e185c50061483e1cc837aa41b1d1c2c387b2a417256c460c931118148264aa89571255481e8b48928a40b112c3c7920392ca1fe447589610ffe254c2bb879f0de61592900c6a923ff1e3c3da51fd84b60ab28fdd1d912c147e633a866504e547de33a867106ed47a638f852690db0b9c8f447fd8ffa21b28fac949121d47ce125828c9243248433151f1880a17a28f7c9111262236a8f6c585184d47563dd91d5051947ae33188ef126224928f4c6750ce20e541bb51e7816609e28f2c2e506d5478e12582e506e51ece3c787b2a3c3163461c51df8e6e1ea28eec2b3078d476e47491d992c6254a435c93110d5475e3c7824b071a0a3c3dd91d590d624c44b451d3842a1b0c10c51d180a20854361919ea39f0d3c037888b239b249c40351cb87b210522f6c0510bda0a6410b51c9807e08d40e881eca38f014411b8295042904560a780f7022a070c8e2c827238725444214175899615ba0b9c175001a05ca8e0c0d9037d46fe09d8763027919063b08640a14b10d425b509fa13e4294217909aa13f10c4216909ea37b00f40b08084a37717c421c91aaa3733a4c2108e96a36f10cc21a847aa36b1e6c12a8680a35701448d551b380a208e404251b1845e0d328d7c00f000208ac0ef51ad88a21a028d5c219005e105a8d4c5150a1e1c828d3c053087202128d2d0af0d9642828d1c5c10f2e1d6439051a188861df436d864690a72544429519f846a01440e88218a33b0a548cdc051046e086a45ac94f116946663cb87510f55465e2568084a32b165c2d747ab8d8a0e943e146998f2a1a6439a87aaa3270d641ad8084a323110c042418f8c9a194c381836b1272252444a418d831e0e648c4418b83160634018518f92c622428c6c78f05ca1d241b991790f69462e3fc8964a3131e6c12a837aa30f04e429047af8f2a1eba2ecc5bf0bb1461641a89411039460e3b18720a30304e40dc517f8f1e1ad422687b30df215928bec5bf07ea177a8bdc78f0f6e1ee4377864b0f4145e64b2889392ae224a8bbc2e106d545d63cd8376a2e710fc32351718f1e23a447587ff0ff2254c4b2879f0c961eca8b7c66312ca24864ab8920a2db1c9434787a0a2d71e5c3ed83a70f8d45a64b1896092d71fec4b551678ae61c7c1be51658ae6134426980308c83170436182130bfd18fe31f80830c81) (ReplayFast.packedGroup 6 0x213649e8702901b24ec381480b926a1c0a331c9230cc5073e42681ce9013213c0e74091901a0242037c80b00dd200e404806e9003200c03747f7900201ba00bc7f7002d1fce3f980168feb1fd400b47f18fe2005a3f7c7ef002d4c6e0ee85d09137226c453896d0f754c564b288eb92ae23ac2b4523f8f1e48fa1b5c79306d50dce3c9837286db1e4c1b643718f260dc23cfc78d0f3d1e9e3c687a68f4b1e343d2516d8f1a45b23ddc78f0f7515a63c885688acb1e442b245678f22159a2e7c5b70b9d17462db85d0a627014c98a52f7809a4c4a8e1c04f23854b7e3cb92f6a5b31e5c96f5271809a49c2923c5c125b11e5635192468cfb1e5433e531984a2485291ec7972479496e3cb925a92ab1e5c4aa51bf809e46fa2f6c2370bd9474611a91d0a3a701448e952418f2a4902913c5bf244d472e02991caa46f013c91b520d8d6a48320bac79902e946ee11d91baa343091c8d047ab8f2e1eaa10ac0510429085e02882168433014410c421d80a2087220bc053082d106e029841a882b014c20a441380a6104a20cc05308311f163cb87c48f871e5c3e147c78f2e1f1a3e0c7970f811f263cb87c88437014410d45718f3215c22b7c7990add0dfe3cd837e8aeb1e642ba456d8f3215b22b9c7990ae51eb63ca87ac83b717140ed43e18b860f82064c04d0191033602680cc8bff17042ff413d809e04f209fc04f027d050e02781428283013c0a040cb809a032a062c04d0189031e02680c68277013c09d45db8b7e176a2eec5bf0bb917f62e085fc8bf717042fd45f98b8217e22fbc5c10bed07b601f81ec87ef01041fb43798f360de21bdc79b06f5177e2df85de8f531e543d45317809a4c5a1bec79906f9402e01f900aa5cf1a5c97352758f3249d2912c051244946663ea91988fdb1fb400b409b81361a02267c4170b860f7c39044cd899a133c018496b8d5e179a465c78f0d6a124c3dd896b11954c5e0749312a62b0f7420a53138136031a988c04d00a20aaa987cb510b0e2d72986c7310c661e023c5c78b2617014c28f52c58e664b12984c1b30b65461e2ca9186a60f3f6c14290d0a60b1d54399853f0f091e2e3aa851f0a420f7c20a47898f121c143c552bf8b6a40362a992bea01701d401081ec9f6340347d8848920154c0e027805106754c06399854f0f011ffe3c687fe920745a448152ff873a0f3a97dc5b90d661d3497d52dd8eae4b7297ec2d525b54bee0fc85e6a3b31e348ec52f98e561a2c3d0c78d0f414bde3a892dea5eb101486947a38f1a1e8a8bbc24b22ed4bce0f792f185660a32942c6bb0dc947663d091d92509232649888c8a5df160c3d94891807a00ec0cf47ff8ffe2242976c2f10e414bae3c9824b07120daa974c2d504f54b9e01d803f058e094413a52e590d6225a971c2211db94b86149829b06fd4ac603792b101514b7e35e87c2a5bb0d5c1cf8332a5b70d5c1cf83cea5b31aec2fc52d78eaa4b562a28780a5a71afc16686e4a59f0b5496752d186ae1d5c3c152cf807600fc13d490f921e252446352cd8a7e1472484c931121119f633e803d00821c64383854b09d14b2e35785e4900b2504402806ea59323540e088a510954a2e037928b03bd4b1e0ae8084a58b15543c252c3852a085a960c8dd1063253c41852bf8aaa021295ed28111dd24de4ab89370e054aee24484f914ad4ae6519838113e5201e403806ea56f0704951d2a310694ad646f882792a2209a959c4290a714ac694c8802a55f21140e4529389fa123c52b470f81ea04a233ec67d0e1e1c1c2a58784a387057c09d4ba5837e20468e18810945b155494b49ef871e2ee24f5cc67174a32d233ed29305aa18f44f585c7145a19f44f79193004207b413949ef8ce21ba433e89eea55b161461452ab92ce21fe4a4887ea5531cbc49cc94912721c0a43cc95710f123864a088e0a54f210440cc94f10314a960e088e12547250442252a18e8a1abc29185210afe0fe43dd92130bc94a7e9408896a53b0e2465a51ef8e9613fc8f785e4a537233c94cc951102148ce94c858324654a666bf85871ab54a561c58ba5871a2e92949c671153527ae33889eb0c662a6e16a86e493d728b4338929113d6090c31e86e4945b1c3c33887070c761b8c220878093d74a449498a2d252a1e6c79a82db13d528b694892930cfa19c43cd86e915363cd44f589ef81da09da4f5c9ef232628b41c089ea93df28bc1c089ee95372a6c54e9297896a021294aca9b153a48a2949c35b25230b541e8528d902225444194d4b8b0616146a5484990ea072447f8848a517214c4014807900e045c493882aa50f14e48e6c06f239a238a941c2d7010921564a08854a4f703a4042523982ca0212919c5851aa148a616d82d90109485616386bf05590dbe1b791e10ad113b619d8333020e057409e44e589ca1c2c276520587be0f6427151ed8f2e1b1491451e19136229c47951df8f2e1d6436087c292c31e4c1c59238924b1e548ef436786ce48ec604437786ee1f0a46cc94911b1240648088ca86cf0d9c94349118d52160c3a392228f7303bc04247b5914e226a1b3c7b506ce31642cb8b0486cf1ed42bf869d18861cac2db86a318361a5c628879323da1a0c33686650d521ee43d9896112d2259c90289631262252461c892912a62324492887f12721e8461392910b1a112424d8c2f0cc6)) (q (ReplayFast.packedGroup 6 0x2094418870ea87301ac03681e3286f50c408d543583fe50ce4278850a8632164416542f861a07340ff542b811250aaa16d2991035099e34e868104ce176aa00c119280204a2a15c0bb10364a6405254298126039406354278e3a1c4419b46f78dee1bfca12d1ff284745e41b55421847a07b290bc041242d507e483876ea83b192c8ff46fb8df60daaa0dc0f9024d41fe06a80d320fd506604680baa82f038406b8fc2a82b088c1005413863a0502266c4cd0a4150463a2922d242624ba8b3c43322cd503e1298680a81b1d1491693452817241c4b35409839a077aa03c3f90a0550163cd82e72305500e08c9401904e20ca9ffc6b70f754ff616f93b2a7f708b48b253f985ce0e541bc437b87360de41bd87150cea1f0a40ac81510550ec639e87b686ef0ec41bb53f784260cea3d2c68f0f494fd6083813ca7e70b7c18953f18eba0eb43e153ef8cea0dfa9f6c2e70e41258e35b8962a7d70b9c1ca9174a7d307742e753e785be24e29f2c66106e54f8e1ca93dea7c30e0449853df86ae0f2a1dbc75d0d8a0eda9eec73f12714f6e1748216a7b3194c1b853d786ae4c129eac25104ed4f4e12882aca7a3094434053cf81b202a29e6c38117294f2e39983570f094f263a893c78a961e029e2c44d0d7212528fdc79f23f61eda8fbc7c50f8e1c548fb53858e624e129e1c65d0ac94f0630092faa77f1d443e253bd812600c28e9c73123a54eee1cb928ea7730b7c39693b2a6731a3c99c53b782b604ea9dac75f0bf14a263a681f925f64a2418853b38b721d3449c53b181661a8c12882c304ed4ebe4058952a75b1bf448e5269a4d206fa9d5c67f04ed4ea60af8140a74f08e410d53a58e0a1c348fb87c286ef1b1412d8376a74719543d953a189ce139439c83f6a73f14ec9cec4c309cd4e6e2d490a2a7331a742ef539788a245c29cac25522e94e4e39e87250ca14e464b287f90f3d4e3e228856ca70b1d4c9c252e98c4a4ba29c6c7590d821f029c5c397267d45c635180b308fd19468b885650ca219643cf91fb0f654e2645388d0a70f18041fc85f6a70b18949135383a1fe13e481e538188a21a6c1fa93350b4611ea9bac1e90061489e2fb85fd0cca1b0c913937504294dfe294876ca6fb1314271537ba3f61e829bcc6c30bed09860c38260a6ef03a415651d38ea618943c087830a520d6427f83f90bee17f433291d326eb07442ed537387b2104a9b8c7a124fe0db29b7c0b101094db636087590bfe17dc11d8648a6d70f8c9b4c4c309c502fe12e80bf05594d9e850909909123f329b2c23b04294d8e08391bea6c348642b2535f87ca22cc037535d8e4e17329adc90b12854d6648386010ed94d5e853909909f2407a9aac96524324ac29a9c93712c94d4604b80c48a9f1ccc2a78784a69f1fe44a2534d820e4d2e0ae813aa693125c2485347848e190a9a2c7270c0a1dba9a1c255243d4d06123864690eb21d4401533f84b645d299ec2e106d9033604b80cca5d31a6c974533b900621d415e5339a3b61e9a99bc233044a24f299ac4c526670fd427153318fde206a997c7390bb14cb61fa84c30a761ce427152518d364942995c09724e14ca604b80c6a64f152c3c442cb85960b240425325898a15b2991c3a50d8a1f1a990c2e106e54c7e347879ea63b1a6c39c92e987ea1762970c72525971a3c2bb92b123b61e7a961c0e901951a7e34f87a8a56312ec2bb92a188961592939c2450c8549762268564a4b30b4c1678084a3df041c09d51e3900621d415f51d78b1a132c2b651d584960dca8c6c2450c8d461e46c84fea2ff039c0655177a1b2178c8a2516787b2105a516c78f254125ae01992b086df1e4c1b749118f1e24424b1c78f23a9255e2dc91ee8c9f12cc51644eda60613b20c7c64f031d25463a59272929f1e6492c43778f2e0dda4a4c6b723ad251e3cd9166928316148bf493f8716463249ec5b912d524ee3b19186876f1e5c1db49358f364b82498c79322ed1c3e023870e925f16e496549278d2e4ba2491c051258524661c491e28b9b16dc2e645e58b7217920f2c03703c9078601b81e083c700dc0f141df806e077a1f5c03907d50f9e01c83e687cb00e41f243e980720fa2053c033014d028e01980a2814b00cc05240a9806602a2095c047025504a60238128825b011c0964127808e049a08cc035023102e602280b88177011405d40bd808a02f20fec04903f907fe02481fe83f701240fd42038092080a08dc0350235079e01b81e6840301241004117806a045a204c04b0811102e025840a880f012c203440d809610323dbc78f0f6d179e2dc85e68123255c048490592ae2412405c9631015242e4b1890a8fe7249c3f948af924e22ba431c92710c5215e4938856902b249c40a4917924e246240fc927103d234e49388d29177249c45d47f192821fc245cc941122d22b64a088ac90c325044304835928220d2414c9411051229e4a088b89013229c4044883914e220a48ec93124b9073e49881ce923724c449749079292251a43dc94910f523e64a48906914b229447c48b3914a22ca47fc8a51239239e45288e691ab229446a48bf914a22fa47ac8ff123521d647f887490cb23fc432485991fe21623f7c9510fdd22ae4a888f491432544455489d92a2227241fc951107d1fb64a787ec90bb253c450484f929e2172381c93f0e05) (q (ReplayFast.packedGroup 6 0x3b3417c8e2caa9b08b41138eb0aa9710bc2158f4aaa930734945554781b203846fb5449904e5122aa2c0930191548e3659522aa87550477882231db9550611882271d8d549621b9524aa7f3d8c3658eeea9531a14a54553d829a146aa9dc129258214c2a9cc60318a154de3028c48aa6b206405c5533974a028aa98c5bf0b8a46aaa97c5c91d2154b60a48128915f22bc41b552b8e221c6c2e085c3082a148aa94c5bf0b8a09040f642d785ae1ba2a93c8f5100554962e085c30a0e105aa91c2852675548621d83f685a30b4412386e48eeb00f43ba551d8c06546e7608e3f05f63c3a9ecd1c90551473642787f6a35708fc0f649f79d0a39f417d8e288eeb041404a92108beb256c4a9891b231e4f643664181830a0604018454f8d521cf48ff4057808e015c7df451ba39a14c2289c6650cda0ab202dc8bb11c5015e7128e23009601247f18fd10a2617c42f985f50a9e015c3c087830a161dd202bce231c4a01247e8804b1fc6144c2fa854f021217c428d80571fd6547c19394572a29015e28d85c700923f44a3f8fd71c4638940258fe30a2617d42a781090be23fcc2f0805700b601643b5861d11fe245c44788e32a36547409f8307069d146e0248fd128fe3f5c0258fe30a2617c47f991c91f9e146c7f5876b13ee2a5e17b8fd893db0764178451b80923f448e48fcf1c4638940258fe30a2617d42a781090be23fcca8f83270e42515c26b851a8a9f012c7f180491fa2144c2f88ff30bea3894711870d0e661ce4a3f91c91fae3f3ca918feb28ae137c28dcfdd0a363eca289c0491fa2012c7f1804f1c4a388c8d5832f064e0c7c7eb854f0a16144c9828feb0e72472454b8fcf2a463fca2a7cfd700923f440258fe322ce3f742a787330e7247247e78a971fe6548c2e48feb13da137ca904a97847654922a7c04b1fc6459c7eb80491fa2389426784370872153c7f58a972392545634e85d8952f3fcc7ee8fcf0bba2a5a8d5c0491fa2012c7f18e251c46545410c802b03b2549c28991ab027d549e0258fe300923f44a8a82190056547c7f5919f1f9e1ccc39c947f1fae548c7f9952588721912a91c7390e662a5c3b58fdd13ee1384a90c2fb1f65547e0af850b027d54560248fd1233e3f3c0258fe3010601fca8a8feb0a16105c016813eaa2b01247e882391fae08ec7f9807f0a521dac3c489f705f63ecc08195151f99547602b805b02be14e47f5551b80963f8c02b805b09de142c29a8fea952f1dac2e48a968a370bec2e489ec8a27144c28d8720aa330e8c1e75443838e210c4138118a357020403f841723560f7c1979442aa2f08e410c551580963f8c02a805700b604fc277850b037e3fac42288e10a61544e8df944302751a7e39b869eaa2307b48e482410bf1097e176825f22e94d962ff93650bed543e2ef82410bb154363518278a9771c9ca5d550b81de0f32a84c4510ae1541e25d8568aa0b1d248ff54b3a966250a99cd2b10aee4ce28edd37b0f651bb691486eb8dda199437549518b7225422b3d1db0acd540e3cf934f0ed954062f2876d07f214a428e54ff80560852a6ed4dd0d9953f60ae8140a9f7242c4a954f992b6246c36654f789961472977c74725dd53d624b86010d9953ce307876ca9e30bdc2e754ef8c1e1dba9f6c79b27d953b64b389070ed953ae3f583cea2fb1ce48be54e98b1a05d23e5c7cb0f51539e2c6938ea9cb036c15b80a3253221c2a71c76d26b61792a70d1ff0cb60daaa6fc76f29bb241c49654db8ebe17daa6cc2e722e9535e31186bb0dc5535635e8954a9a7247440654d1a81647fa3e0c58f0f81533e16f880aa99b18943c354cb880a48342c394c992d2531e4648490a98b1804a61c2b30d9d5306300931c9223112c48854bf83a20852a54c6a90e7a183ca5491fea96b52d44b454bd920a24aaa0fd41f12cd52ee30785cca7d324249f454b9a2d247faa5bc6030b9952d648d86cea96745a43d954b18e5a0e043d054afa40e1eca98dc3e3263552b60c3837ca9570fd427554a9a40e1b32a53d2fb03f2244c4418316a94b18f49678084a9470a2c0fd54a181a606faa4fc2fb03bd1dd60ae877f0ef21dd42fc831f293b04fc084c10b02121c82a4dc8bf1045526612c820f292f1b0c1545495a8fa1fdaa49c15f0a1604f2241c0f5023111f6241866b08f94b2607092c9094d5246176825f243d523e08c948d869a522e446882ca913178c0fe5487805e0fdc39c948583d2520e34e85daa9030384957547f82ba08e418f835ca8fb20c409345d3806603743fb44758ba611d41fb547b8bd61052a3cc66d0cfe11fa034c06d00d20194a3bd2a50a6151d63488644a8e722fc41d547187aa0f92a37c6c10f915156a2a8850a2ef22cc40b515da2ee4572a36c127002607eaa35c439083151a62289324a8cf1c1438984e6a8cb1b141dd87c6a8c71994339847ea7a31a8c9e85461916620baa2fc77f0c8d47a621288048a4b1d8c09c91e90a4951763b086c3042617e2a2dc66b0cfe09ca19cc47308f21a02198c3390e2a0cc2a2cc15301ea13e4095545789aa136c3905455909e07f2a29c53b26e551460868720a89f00b4209544d81ea045aa25c5d503d9512608c800d0145511e2859372a88b0c8418c8720a8870c9c390544181ee045a47ec81f11f950fe28b8412a8730beca1c543d801a0292a1dc0f5022e) (ReplayFast.packedGroup 6 0x22be21188aeac3b1cf4b0e55c181b25702b40c149038159fe0aa94a0a9971ad4a6554a78e9a529aa29c43b28a51bde32a86f6822b00d408a55058d525412b26c4312c99592e0a8964aab1f0544ac7560381ae580aacfc0d72b3d568e06b95a2ab230534ac8555d84425572abac0e72ae90b4634b82d0acfb053c08b542b81a250aaa44c2272911527e115949ea8bf091ca2f539b8b4e4e6a9a2c73f26894f2e3ab93caa7931f4c9e441cf8b7a073a404c5bd101121f60af887c89c3090427055fb848257ea23ac44308e959062219640a8970904a2555c981ca5722ae5c15b2b9557d612395f4ab4b10fcad255f3847657caa04c221281152ee34294baaad3199cab4547b887251ea4a8c6b112a1535e34894d6a87f10d4a1f507f81ae41faa0bc0e3282d504e0ae9412a66f1d1499b52e98e624ba299ac739266924f63a2893c8e1f051c387492f8e8a24ba491c237124524663c98918aa6b035415e953510dd1f7e3ef962ca97f08d4a5f557981ce55e202bc04500ad55160729544a8df1d64a375313886a4c4a33ec6690cf947460e891d0a39710cc8e5516f8b7245bc916410f821e027c0c854d9875a53629c8d3912a0959ee9bd9504acf30b1c9ea5677a31e0daab3ac64b0ca65092b39c7610bfd48e61219238ace31b0c2fd566f88861b7cb36c2450c9121f6286813e8a6724dc43e83108a5f14bc0358532abef10b407187f68bbb1ce42ee44e1887e57da26cc4d909c21c82b35c1a1265159a627a966900b7016c298566989ea121c20356678ed60d3ab32c75f0bf9598e0d792c2acc3011c0a68804acbf089c2e4965d839a0782b2dc7310bb5026e07380c92af2026a8bbc06d00ca02a48bb83e6acb3014401882110275595e074965583524ca2b29c5450a3d594607b8153022d593e1198159100959360ac876b0a71002e01c88ad100a002c1f251c190224702b25c2fb023559261429570ac8f1b2425b536da6da18fab22c0e9019146461229190ac87027c04e8680ac831b7c8c6563f89ba067ab1ec1d303d958ee4219299014511a6347844b0aee11a28dad343236a58e60c1817f242158de2248468ac6b1c2c3898784ac6710d420a563196be2d4c2c08b6aac5f034c957562d8d262492b15c819106202ec157c00d024d0a9e1578675054d58a64b69242ac4f0b9c1ca9394ac4b07a40ed42eda4221ccc1ec872105da00c2b11c2e7267d52de34294b6ac43132c2cc856cac3f1a1ca58561d8e4a476ab0dc24b127d586635d85f6ac2f101430289568b3b16743e25373828e51328d4d1a926e5585628b813ca5b31f6496c561382ba0c7409d561191c614daa28c6910bb5043e0879450ac1f1194b06c0892c1914d63b58534a2fb1a6c8be560d81a20292af3c4872bcd582e0e681faac1300e421391648037007c00d816308820212b03cba50149581621b8084ac070234acf55b9829256e2b00c1af285157fe45f806eabfb00b4afe427b81d2031a138c2710cda09eaafec50b082557ee2eb81ecabf351cc20548af87aa516445783e8abef175c32255f582ca1dfc1ae55978816565c1f455f38be20862af8c5f12bdf10e420a55ed886a104aaf5d51503d923f621c84128b17035c245855b017623f42c555e981160292ae8c14f2ba1579e2108406a56f052495b8128abcb091c04255e3898a15caaf0c0d10175577e31986910dc9577621395c12ba5576e084813ca4cf06fc933834eabb3209cae955d782ca46ca96fc325065a1c823e8c7d125bd575621b8412aba7210c0e455d181ea4712ae7c45f07c957360d09598ab97040c0d6813cab9350a41d79544ab8f091c1e855c1a5322284ae055c58eba1f124ddc4c50add26de4dd89b70109570ea22813eab83119c1f28011014956fe02591e8ab7b006c00f80848033006400e8084ab5b108424384a6a9170694ad65449a53251228d8c15105f246c4a45811aab77119c05255b9808e49a2adbc3db07ed56d649b890d0bd156ce02583d526bd56c61238644ab5f053ca2055ad8a125662ad5c0350392210c42288272b5320140038116ab4f14e49328350ab4b175c1fb55a3891602ea7e2c0e101ae3f12ad0c28b0171567e24480baab3b0ca48e34807806a201aacdc1a726a10b5e34b82d6ab33057c9fa5597914222daacac7250f410a4e149829d0d01564e0d293f4ab2313e4094558f81ee0bec08c45d58baa4722ac6c15f0a1204f2ac5c8032b1322341a65587829203e495b8126a56b054c08b92b50a611446288810b0279561608391c2ab0708840e681e2ab03091c11f85daaaff130c29f873309d155f60a3943aaaf7037c934557981320a4c06451c58382471408b557788664dca8c8c0ef232155d614b8217004e0322ab9c03908524592ab8c08d017124162e78905121955be04b9210aad319e4ab4556d809e0144a13556b809e041c908817902753ace71a8eb31dfa0bf47184e1b81a6386aab4c2792a7209daab3c6cb1d2d1a8635087090f5d559617c81510231558e0a380f5024d558648d88eeaa9b180c69c4c438b7e170461f8c430c123102aa5d54b1ea6109c7b352e3aa9a4b8c760555f8026077aaaec2fd2811556e36e863eaab320ac08b555781ca024c0625555807e00ec13c555381b2554604580a2aa7316fc2e29420989754e46254e35aaa238d417b8e2aaaa30be417d8eb6aa9f)))) (q (q (ReplayFast.packedGroup 6 0x1b043ac96f2af675b5c2ff57b18d0e1e7abd7c24323795eb616a8794af57013c02681b4af530e3c93a57a78b7a3a2cbd2c16b02da0712168c23f23f20b42bd1c6090e8647d4483972906121dba9c3c4490d9a4e1c24841c58fe6211c0e1c1c300c607128eec6a723b9531612c94c4a53f246494f92faaf171a44bc553918d524e42bd0c24b2f115e7e11d821aaf3b07e4b94541d8f1a24dc49c896512b25072bcdc6090bc95e6639e9260a317462c97757978d524bba9e1c7910f66259c9e18964af2b170431f8f7aaf270e342a7525f859a497abc8c2e10e7a50961c686b70496509217ac5cf05ea1dbabc7c93911da1592156c67f05595e3612e82b0af17188c37257898d721124478578786aa0f3ab9ac44d2e695e1616a83ccaf070b341535781a54604b2bbfc69d2391461e8c38966aefb0724bbdc7f3108d5de633a8276ad931a442ec541da83a1e7ab56d6a92d5a15b20c2c18508ae15d2106c20d2d915dde302893caeeb1a5c13b57738cea49122f4c6af0bd15dc61c69274a7f3061c9fc51dd8c125c848ee86cea75f0b849d794b0aedf09441619102aedb1a1448e576b8332067c04a8190aaeb08dcaba57698eba0e8496c5767830e4d0abb2c1d50e415c561749714aec750a4155417582fa05d2b5bc2512d6d5886a1482768b33588433985988b3719fc22a84572aaa00c20bac59b02e95ae60ad96b892bb257498f576183f217a29e1c93924324f0a37bc78f0ded49d635b91fe89a349d42688572aebf45a42a7575d8ec2491aa70c6a90d0e4deaa5cd4b912a51c0e8c5925c8def1bdc38189390f6a259ca7046f78cbe1bdabadc1bd0372025c06452538d7e494ab4dc6bf2d355c763cb86c524a516763ae83b90b3924062cf87c48b3316644aa484d8eba1f0a269c9011099134626884d32e3a1a02b91c0f5028e5c8abacd6f90901533e3a194ceaeaf1b042fb47c98eb61b142cf87c8aeab010401f85deaea71d6c28e57518d8a1f261dd87c8ae9f09449e996c92852074413a574d88a211faba5c62328b94f762dc93dcae9320a446857478cee1c820edc4970b59074e17481db041a074c33996c8a98b083ca6248cf9142233aba2c03b007a065aba1c42f24d15d062178804ae7f18041f185d8ae7b0f8caf5573b8ea617dab9cc15524d15cde38687150f0d5cd635c891c90c7218c423573380a2014c2ff573183f65cbe4318836add31a9cb74572d889611b294dd29b094d5cae0e88216ae531a9c304873f0bcd5c9e05d92a7a54e0702b92c08b2c0f0364b035723a806049aa21c0f7029e510ab90c6090e7e1dbab8fc6ab0d9d4bb6016802f25d95c7612e825900615c6e24d963682cf04bc0b352f38ec24bcaa3cc0b328f24912b8cc17d0b2215bab8bc4cb0e4146062ca9180ae2b0bac01857138ec217f2b88c6ab2e0d5c3e1098332ae1b0c6c156570b8b225424b54818aae131a1430786ccae0f126c36654bda97a1b32b82c59102fa5422b81c65d12715c0642c87f4adff1b043ac85f8adfb1e4c47688f312721ed432f8372a9032014a4056fb8156066ab7cc66b0cfe09e2b7bd42903355bd601f803b04e15bce0f785f8ade31a243428d32addf00b40c851ad8d2a46b29f3c74327cd5bb63af9246ac27041cb0943db87b61162b75c0b3033d495e3559256add3182436756e78c1e3722b72cb79163607e457756e383ba0c0ab70d4bd0d9d5b7e332867308f5588e31287530bf10ea61d49622adbb01bc46a84a6adb718040ee85daadb3183cb6856d780a6104401856d58472085ab69c6031b99242e4858928a7ef057c09e51038426525a87dc76127ed40de881903709fa43eab68c6091b6d5b3e027804d03795b3625b80e903755b2e2c08d909b1736946c585811ad95b26154927105615b1ea8786470bb10de60bd8378ad8b1cfc35386090bce4d6c3b751738bb645cc2ef43af84b60ebc1bf5361a5de12ec2c1936112c94fa630787270d0a52d42a782b312d24fa413956c385aa5b0634b86e8ad7f092c17281f92d7b0c44146886b11014bce35d86e725e6491ab5dc2130ec251741998601067a1dbaa62c6c3055253142fc56b9820604f2b5bc6bf058e1a5c37282730c020774b5941db84b208340ed56b58cb647fab59c68b0e56173ab58d6a903025abe2b7857109a65ab622b8030ad5708440ed56a989a211542b6531b895e02cca3c847d2636479a8cbc4b1232d5a9e342860f1212246ca5d845f0d995a960c98572ad47095413956a18c1e5366a0f854ea96b1aa4342854f0c1e52d29f8d3f10cea5362b4fc60525f549f6361945d0426180493e569d8d7e0944163869705524724139567792a6196cb3b569b84a21a5c34056998c8223f4a2e56978e5e183cb4454e78996539aa10c6a32a1a508413b494f924a19ac4a754dfa9be1b3ab4ac60f2d2524163428603120a5a32b49c38f2d125a46a05854ea6f74dec8ff529789664a5ab47d4b124fe4f82b46c60325f55a2e1d183cc87930cf41e4568986861d0c3b755b58b7256d2ad5c14f2b55569e0ac95a6a94b18eca52516f8e724cca516c5b9145919ee3c7916e821f19ec08753918d0e4e42b3dc6872cf55a1e1159588ad0b055ca3b51a9886646a2ad9c41f2b655a0e0a791c4a91f0544a4742678b7e099a267c053099d599e0ac9666ac9f10c4b2752b781f24ada2c5c08d0b15) (q (ReplayFast.packedGroup 6 0x7d4343838b0a9e25943fc94b10e4a4e444b486a913c205a40cd80b311ee30cc26292b493c307840fa86870716153c4b287f929621c9444989670e860b943c9961b06e6092432f893913c24ec435193e91725278639293910a9e25a435496a511ef23dcb5389e0ad4b12e461992b5ae322bfa0fac38b03c2153c4b3890710f6606c17281f50e721a7495a81690332044cb5283430e525b6ab52cc3b098a5c6458352b583c207d434e873930360e2c2a789651126259c483887f10f625a448d88c10d521d0c17287932c360dcc12486530cbe1984b5283430e525a249f383130ee2180430b84f301fa176c95a96e2ad4b1a7439c8c3b18522e649c082c32d4a30720fac38b0a9e259c483981b03ea05a40cd80b32e7a5a5c6cf84c52e322dc2b9ecc1d188a607461441f58716153c4b2889330360b941b9824903ea0b941c5854f12ca224c1b9865f2c36259c483887f0e861e4c1a187292d2e5a249f3972106260c443b88be10c0236d427981ef2fd6360a0facc4503ea30a247bc7252722153c4b3890712d224243548743296a5a84a5494bb29e65a9c0718347068a55cc47b8578addb0e2c2a78967120e25a4484874305ca1e4c2db8727296a5a84a5494bb29e624e40718347068a10a425d851aad4b09cc13b81e903d602845ca553d8e721a7427385db02265b8a5cac49b0d9a11ac300973c83eb52a49f4849b0d4630720f0c1f503c260041c0872507161d0c172953d0ac230649d880b3172a5f440cd553db0020e0461b84c52e322c0aa31c59b2d494f9621292689b47139c275854907ed07d60fa85570eca0d7c3f582d50d2e5e141e882d11b460944b4597e125a609cc090854d2ed6139401595fa9b471ec41af8307077a0d74090854d033206ac2d747738fd65f9a24ed3e50ad107d60f0980107021c941c5835f0fd60b5434b978507a20b440fa86bf2faa0944bf092d304e609dc090854d28521394155849983a257ea0fac33d0f621d0c18383bd2ff607d44b389070ede1dc430085290dd616bc25984b5035606644f491bc83eb47fcbd486b5178d0786c0d838b05ca368ca0e8da903c22faca31896912ce232443f8907276235045bf844b04a20b0c55f8abd0e860e8c1e38d71067a1ad42c28311062607bc15482a70d8602d46e288cb092a07d424e84990bc61014a9e8772a8c70e2ca3141e187161d0c17297a92c3625a44b3816910f621fc48381990336044c62980b306861ca4b4483031a820c443b882270862073422581f92d6a186c0f0885312295ad62db868d30455076c0d84c52e322dfa6d1d41d1b45588639c9581824256041ae541d8fd6606c1c587b10e860b941af83072d6a5f5435f82cd283a5f4c4b3833d10fe0c440f786972c415ad63f5981b0f621d0c3b2835f060e5ad44b2889305aa5bd4bc283d1077a0b44bda56b587162f348ff541d87165fdc5a84da3b0360e2c3a182e50fd65ad42df8691283a259c43f96ed05aa5e2c1e88da3067a0c440f781f92ff22f72b76c7eb07161ec43a182e506be0c1c3cc97fb2fa60cf418881ef05aa5e141de86bf04a2603c92f5381a70251a2b5ac7eb30360e2c3a182e50f26609c4b3887f120e5ad46cf85b70e4e0b5449c83d1067a0c4418993450ee21dbc0f78da309e61804b768d7ead6b1fac1c587b10e860b941af83072ff65f4c19e831103de0b5434b97852d6a0ef2a0ec7eb23fe48b435a8bcd059a5072c13c7eb071647fc4b0857f179a600cbea930e8ac31a3c2b057f9afaa5ad635f962184a2588415554638e865fe2a0ed78b1ad547ee25787eb0166518cb6145618aee47ec98f941d0ac2254c8b4918f2d6960963398480b0471e4c35b824b1239608639496888947128c252851ab03f52eca7983e30a52138aa79c72729e5607624d94a8b0371f8c9205819887a13aac0bd70103c160560b481b68e075fdc2c28702af6b5ed40d58199302704841ae57b58b6216bc25984b502ca0214027804d13aa5ed40db58118a9216d2bfdc17d2ff5603eb4d9317055560361288272b0170b341d194eab013094435f82c7055122663da896d11321fec25d85830f7619642b457e7895e5f9ac03c5210ebe472ac02c3a30551600e29d85aeb0031d0c39291e4afff18244a85455839a51540f157fd898614ecbe257fb8b2226ea924c11324915fe62a791ff0d6a35c2bfbc6b50b0a1eeabfac6b50b0e1eeabf9d6c30dca18b494b4bcd8d6e2f32bf8c3a303714796172838b2cea1e848f297beafdf094415557ed8cd619cc37257eb8ebe1b0c2fc57e980f601e41ae57e78d2a497abf2c75f081e1472bf1c26304d61a025e6c6b517995ad6b5a8372afc30944b7a86970d7e497c969827326225f72befc2c32d155f761209296afb70f448e383caafb31aec2fd57d7895e16c2beac2cd2d155f4e1e883cb059a0ef2be8c1692c355f3e0db81b907465512be6c6a90d6a2d32b0dc6b72c355f2e0bc80c303755f260bb81350371076e3b686cd0a52076abe3c0ad08a611fabe2c75f0a415f0e304892eaf83056c09f53f386864fcabdfd67526f547964a9865b231e4792bdec24b0f4d5b6eb4496db0605536e36194daaf771aec3af86230bed5ee642081c2af6f1a5c37247a786d649fc3d3578b8d765e2a755d7a51d5552e611f91f8a83b5074326865529721e7abdac169123159ee354967aade7) (ReplayFast.packedGroup 6 0x28cc3d98965243215a40b48cf309ca065c2a6854926dd33ce5188a330242465c5d9c0b308f91f26666977b19f22ecc676817519c61ce43e48cf7243a500465f47c9976633b439c87df280233cc65f86890f9133d63f2930c98cb1cf43d94bb389865e546328cf7176614ecbbd8cf90b2a333490e8cbf095e16b2632c7df19e61a143e445db8e72176a5d9ccf319ee1a1c5d947c997661654bbd8cf919e61f243f186990b5e16c467685290a8a125c67a873d29e6183ca6e4bb399ee31945d997d102ea338c2bb93b1197d5f46bbd8cf92fa205d467157d1a4363332632ccf70b2a319467a97b58fd25ea62a285ae98cb33ccbbd8cf90e7a5ea49178c65127714ec261893aaf531c942ca87c912d2259c4b2891b120e1fe43cf81db0c02183c67684c3263a32fc2bb9795ae32338abbdc59f0eb60e9cbb7c7db0f892556261853f0a411f264aa8cf30d521ab467c87c917652556352976f17661adc67c859f0fb22552bb7c7c919f21ad46664291846e075c1488214aa930884aa4546d906a2184a365757811202e2baac14102761d5408452a383824a8cab1495d887a010402680e724711de63bc85050e410dfe177837e8ff71fec4ae57458976160492e573f885210b423448f38d2a23cab9ec0f5100d5c06225891ca8ab0884a2a56f18fd65f52b76c5bf2f29494e3cd9252a35b1e648d656678466599ab24c0d52c914e0639c9380adc71d1cbfa56db873a5dba2f4c7450bd10de61cc8378ad571a1cb7856a585d25aaaa2fc44528bd4f2639993c8ad1307548d5549580925252176c05305d959ee2ca9802ac430b0cc06553b8c464c72a31c14f100d5006261853b26654ece3028dbaa6eb163c332866b25d71f04389856ca5cf165ca3252b58b262552331d3b30cc54ab61e583cd05a65d6c0ae813f004a041c06481baa4af19cc2b652218eb25d5a479c4af0dd1197e47688f312721ed432f837085a30b54168508b8c9a52c203cc08100f13a563ec923c988318243028c409d1f12bc2da4e7b8d5635e203cc079096d394635386cc98470e245cd49bd8fae26f25cacb790c122dfa480c75b074e24025c6c49b1d29278617292ea82fb05f40db49df8d2e5a6c12892e7058e4c4437286e92fba516a4dec59329a922de07a94008feb092c1b546f78d12495a379c16924d91986218851a8ac70f641fb449d9126486424e44c18e7254521b6c69725a50c5e35486cc83eb036493441e58e724c741fa860126fe138a0f0c1f506da05a41c581e10a9e25a4c0d8765060e079418b86f10e4e1ca426086890896608c0cc8b07188a2e6434e96210ac30b0c1f5c3a3078d0c5e0fa836d02d605b40b482e50e860e2c0f0854f12ce21fc18b890710f61e4c1f583432d2e5a2418987710c32185c2ac84bb27ce16ec2de819902260c0c01b98168ab30534a9d43eb83ca07d41b6816b02da0b943a1838b03c2153c4b3887f062e606c3c984c10d120fac37b8b8d127113060f2836d02d2606c0cd80b318390fae0fa836d0aba158c25f86fd03ca05ac0b682e50e860e2c0f0854f12ce21fc18b89690d52606c3c9891d049a0da484581c313f65dea0f2c1f506da05ac0b6816905ca1d0c1c581e10a9e259c43f831712ca1fe43c987250d0e4e44a5885610aba066c0cc9745127202cc05585bd0b7616dc08f8c1513c6277c3fa87ef0fda216442188a903ca070c1f58e7b256a3a3a1b6c1f5071607842a7896511264864c0d82e506e619842ac836d0de61ca4956856886db1564172838b03c2153c4b2889306e60934127865f06da586c0fa874312ce21fc18b890730361e4c49c84c1097e12ec4f083432d125c8418983110ee2186430b814d03fa14c447388668ab307d43c982e5071607842a7896712ca224c1b9865f0e861c9449c84bb097e13049c885590ac2194c3fc94b1049a093c330961b116e26f49d889de916f0b943a1838b0a9e259c43f831712d2232435496ed0fea1fbc43288b711be2e5430086190c2e18240fe840b06220d1c4008e5118464c746074e51894212425cac54f12ce241c4b4891b0d521d0c366876d29b210b41a38530971b16f42dd89e1870a227c4fd87f091ef00dcb809582862f0124023831683eb0e2c0f0854f12ca1fe44b4886b0d521ec43b2879306be0c1c0fa87252cf61a1c9c894b111ee1a745c6816906d2066c0cc80b30242047cb1089e118261314b8c85730276111c33f891d1ca22e524f0c3070eca1a740b481992c42047c0cd80ab01421ce4baa838b0a9e25a448d86a90f6227844f4922108ba1b3430085d90bb64ad61f79374a4431ce41c5854f12d2246c46086a91dfe126c6104eff8d9a5cfc23549e18332047c090869d123621ac3c9835f060e1314b8c85730276111c33f8673123a39444f08273078e07a41de93110b353946183827d077a0f1c7288eff05660c341464b8d91ee1ce40f081f50d0e0e2c2a789650ff252c4392889312ce1d0c17287932c360dcc124865f0cc224e425c8b8d172a4ec49c08b90972b1ce434e97551826278c5c582c304e609dc0f481eb015e2e4c08f9462971b1aa42a7896912361ce434e88c1171a2e44161827304ee07a40f580a1172a30825c9c73909d6139c1f99220971b12e4354854f12d2246c39c869d11825c644f0827304ee07a40f580a1172a2be24f0c2b30586495c5c648f783c2))) (q (ReplayFast.packedGroup 6 0x49ea8a3c687243517a693b92130bd14356b8a918292af1a3c392860929f24c7a4a7c63b0c7a02121ddca27077601dc29d87df14524edc0388053009a255c34f894f096e28ac2c096ae92af1f8c1ddc53b21aa013402993b7144e28e42948a29077628ac2c0854b146e255c7f6d14f1fda12248a343bb87765c144cb50d58776289c86a89970a7628a42c09705145543562d493b70776289c8af89972e0a51bc51543bb94720eec51d8a271446487451593b7009a013ca6a43bb94720eec51a8a2300e201dc86a8a27096e126c3ed8053009a454e7f4848f228544fe3929502a1ab570c3e483bb146a288c9db807100a6014403a8077144e126c25b913f21aa45542f187d322a50eee9db961714761f5c1dd56179446585c9db8a272e76161c29d8a28ae7701340298a270fd65abe8aa914b09123fc2b0bc04d276e289c02785a9077628ec90e8a2b29ab05f44cb43bb80a6289c02898612b8648f4a6a875d0f9228a4503840521a607e44cb83bb1381454e3239152ac0b1124a654c658d6a3192afec28912414ede9db8a2b0b22265aa60c6030f914ede51393b70b4a15fca37c53b0a9628dc029805100ea01dc2948a290976255c51c86990fbe249451786490cca585c2fd87c892af12ec2bb8a2328de28ecae187c9080a1ac4b0b8957298228baae1c6c10eb25ccaa37c7250e8212ec02980510d6a4bbc4b388d9120e13fc3b684050c021f24bec931d146a473451753b7944e265c2cb85950b2228ec5148cf714554cc685585e3212d062eb54818b2d5d4c8e314973aa57b10dcafe951ea3ef046400981e29ba3013c029852694c3298c53080309b9f2d642c38b4c9b874cc405d4da789ea13e482e4d8d82c6040c28484d709be570a6b7c30d03fd34fe08193b699f7014cb024c51afd20f1a5f4d1d120f52df60d1958492834af48f8489982ba564a3d1c641240a5a621e4c3c916f9196e47085388793196c1e48dd0851b1acc14646f58d6e1bd232dcc513036373c9078cfb1132369c1c087a30aee34fc9d8865b24da2fa46b7816904961adc226858511360dba3d1d20f19f6606c6e783811132369c3d1895311d245a44a08d6e8793165c1d383c8995715dc98f4899aff62df23d1c7a30e5a314232dc38d27622fa224ec5830976226424e837312ca196c3dd43c9a8de370c3ed93230f8e1f14ae28be90d4a1cec3ad8cab1ade36340fc91f112261ff444183c923ee33ea1e4c38905ca47cc18882b3079148b69169213127961ce21a84168f4f0b8439687a6a3e31d2c8f85747816a12522bac7992e8e15d2c38c7450f7508461089672b0df0524934576d8b6e5db2c26c0ad09011ffe3ff8370ae5b17042df8644a8471a3c2bb972ca3b361344a946f5a3b261bc37a9422b0df47fc37791d8b0db0e2ca82586ba3be085a3e7c7cf248161a634387a0b0cf0e7cbc252e58bfe17e41ee88fc851b0e244f081f925ca0a32c32c24706b9618e1f784eaa3e31ac48f846518976160c3a38650af7f45a49005717812a00c2b3bc7992e2d226e38086f9071a226c8ea5675acea5efcb3b87a0b0c31f5c92d56178d62585aa1ac1cd286a5022c2fc60512a15d663519758b0bb49fc97c4bd18e8210143588bd0b0b7061c1bd57078d565c1ac2cc2d50dd54d9635d9364acf31a5cb3c57a18f265e82a80c73f2a01615e34b8a9ab0ab0c1ca5f54e38e7a538ac29c605125d61465888587161d5a46597838d15dd53ce67481e11931538eb4894f297a31814a714bc797a2161c5e3584fa45e317ac26d169245d5c1e3079706ab1308acb594839ab1220e2c25d09d309316a4856584799a607846425845995a078467e4963871a258a63fc1e118fd608e1df86eaafe70554c1156f58d761fac34b96f52fe5610e22496b4a817111cb5a49638496258a8e6c73d2f32502ca794201a39a0802647cbd528ba323ac20c38d248553ae1cf94eab07f16145a746fba4861edc32d86fab07b092cb9a58178fae605ac1dc39b25b160e63a487bab06f1fac375540381ea051ca0158358b0a48fa445c857111560ce3018b76b0630ad425286d2b05f180c4a8582d82d215a2c15c0ef096d39463018e50afeb1f6c1d397f4a3cb1d248f251ad8d7e46b23d5c7db0f5560a63ed938cb01b0e6cc0658278fd65b0ab87c70d0e0a5c3ac11c34d303b222495758178d7a1f02c07c70b0e0a163c92b87c0b01b1f6c3e155038e7e1a1c3049502a9f71a1cb9494fb0f3d600635a85850f6533de2268cf6aff30eccbfac5970f895f9e2cb83b8a83f1cf4a0f9798afc31aac3568bceafbb18243018dbcafa7152ca93c7330f09187ea93861eafa310dc20b579587c6138abbac2d52ee957960c984eaa9bb1f749205401812e06429c7c12109c94dbe2449056a61b155c27785a0a55b1ce41fa847d2a1e465a67cc3a12b892ca622195e48f932ca4c0d87c899ef1ad49b04ce38d524d82666c74724c11f263e48cf694630e9c3e847c9946233e43ed8a3119f2165ca3283b9074e1f2495643b98772571265fc581259528c65188cbf199a5c146714ced8b224e3a66cc54b0b69333666687c919b212ec2c18a31197e11349068965243228ce3798568946328cc5188ced0e561f2466c8cf38b064b2a518cccd146232fc90e8a33aff6338a518c73907ea1a6c9c0950f19c61f2466c84bb089a1ad42c387471462) (q (ReplayFast.packedGroup 6 0x17042e280ad04fa087476f46078e221c2416d86010c0e1e0c9d986670cde2a6a303c27d0b7e170430387650fba1f9cc4f87e103f218ec6db47e18b821714056821d05b63b24767823307863b1c73f8ecd01be05541c0981d06a1181e2e085c5015a09f410e82db0b7e4eccb6887e114023b24767823307863b1c73f80df02aa2ae454f8acf1b7e2b4430391e2953f18143068a9f1546478a55cd6d10b7e170455a8ab91b6e372c30991e2940316fc2e081f91b6e373431dc68b2d1e313a16dc0ad312a0b6c1e08dc7158a18ec1c48a011d9d18ee31d866f05b60f1433c80ad312a0f0415485bf0b8262445f38be30fce18145f84ac58c761c7416d8679078245d42df85c119e21f2430286031a061f9c67f4a0185b60f042e0866f078a19e4056989505521c748ba8a011b8e2b1477382851c2a199caa282769b8f18ec16d80ad0b7e17046528ca90c0a180c65987e7195d2b161c489d6940318ec33782db078a19e4056989507820aa42df85c131222f9c5f187e70c0a604a4ebc7c903f22eea31dc71d05b619e41e091750cde0f140569895055218ec76e8f2f1de23d0c1418bbb174e275c1b2830f1cea396c0ae956a85b718ec7bd86790cce473c16d8a01067a02b433c871d0b820acc1df917505aa371c6578cff09d31d3435983892d7d0b6e5008ac5048613a40b280ad06ba0b6c1618bec85b7199c274863b0cde1b8c96982db259e11044ec9192958b199c31d866f0cf216fc2e286e527660d645624aa1858609ca500d6d1154217142df835903da1c2433387a9140219e438e85c11e8e0efc8ba8f33070253046784f478cf24b4277acedf1dea3d1ac4fca011ba562462df85c117ce2fb43018be289d318ec38887090f0213a4c4f58139b9632cc0fc8bf089d318ec333866f0dca0b6438487110f0202b438d9891302613a2c48c63b0cce19bc37186e501de0b6496980ad312a1c6c2e085c30e1210ec27391bd082a6242c4fd3b31ef562762ca8d3eb137626c74953b3ada216fc2e083c92766371ac4dce7f0bc63aa2c47d88f1ef5626621584311e99625e75d95831da162562e085c52a2d624e2e085c30829623e76f85e31ebd623650f8abb03f22762500c5bf0b822802c45cf7b1eaa17247614ac395863aa231dd88b0efa1dfc2df85c10c764d1ca52c4430b6946c633c871d2361308e6118c0ca4f332d4600838118d118eec45877d0efe199c31d927906b60b6ca5252798e221c6c2e0804f00a62aec2918a6b24f229fa31dd88b0c761dfc2e080ad0b8a091c10c95ef311a623cc48c0ad0b82013c50f8abb13b254ac0fc8a7f1dae392427c8ed2b11f622c1ad877d0cde199c37484b529496236337866731161df437484b50cf24c441ad94a4af2b1a14bca86ce9deb0a0c77a588b8b8202b412385bf0c8a02041ae587b888a61eac44c24728dd61ee122972cada737cc2328f4aac7306bc06551cfaa6209ca056d1cf0159581e2df85c1048e581a8dac66f0cee1c743338c0d140a46d2b03c43f0c8955b64eb89d92c7154be11d8216aa3b02ac13c42bf846e4892056c0ad05aa19e415f92d18cce09ca15fd56d25a202b436483070e221c742df85c50b8600fca9c81ed239254a410f83371e1e3bc4ab48f2f1d520afc0aa887311120d3417c80ab30f638fa15fc22f01be0afaa8dc47707ed4a0e01f823d2505509e2e085c30a16105a968d2d1015a1804333866f0fd61b928e7d2d10b7e199c33c85c5239d4b4616a80aca36358e490f4c478e221c742e085c5066a248ca134ac3aa5e39f2500d6d31b8102b656180ad06ae5b44a9886790cce5bb41e28272815b2b0c183956d015a581c5008c471e1e38fc8d8951b1d8208aca4780f301ee484473a8179161146c6a9c8ef123623cba623cac32c0e1c24b6887e925a12a862df85c1188d28062df85c1007e2804550951d156d61d638d87090ef6139ab03c5bf0e221704b0340ad8e2216fc2e080ad2c0f18fc68ac7e92fa502b601e956d023e4844c448f0f30ea3aa40aa80ad1a2a5bb2056c08708b602b4b038dfc9a2b05542df85c50b8634541fb8083083a10cc21d81ed1eb63d9c760804b01c200dc11592689a2b3dbc38d85c10b861c242718f530a7615242d485a5082e3d9c7ba8f5b08be121c68a5889958661d4b685887835e5632c42c6ad0d4e2f9a623cc470c06313ac41c6a70d5635b2bcac92d11f21c6c384872b2f2a1732c40c0e5010961fe170838105fd61f67618f1105f63902c3dc103006157be2e085c32bdd5b462e096d10c1e180c6e556d18b7e1704b688dbeb0ef1b2c77a58758e221c242a58786aa7f54fc7b755679d52559c740573b887a139ab0bc00d2cf92b0e2df83070cf2199c2e293eb19fe61d4b9d8ac3239f0d4c562c1ed04e52b0e2df8dbb15862b142e08dc72c2e3bf47448ee51e5e08cc0aa80df0c0a181c8e7573bb0ea16fc6dd85c11b8e1c4438482c330ee0efc1e1973ab0f31814b765877b0ea19e49f58cff0b7e36ec2e08dc70e221c7435082cf1ba64894199835718aa0f241c086051e5d61d62e085bf0c7e0d5c3f485c10b7e18fc388870907a261863c2844524e555be083956eae771e0c1e486051ef5585e3508dd32a070e0462a54d585be0c428aac5bf22a951be221972ca76f164c3e2527b8c122dea8c1c0d922bf053c0df515589861ce4a02514f8882) (ReplayFast.packedGroup 6 0x21244008e671952168c7a84e6781ea051c0958e13861e3cdc1df8e131dd121262e085c3083a308c4248db71ea61094706c4151e9136de123877f28dd212620e87110e3a1c5c2e087091e9a108ca958848984716fc2e08e671e950af6068975685770af479b82bb077e3ba215dce131da2088c611804910e200d415d8db710010aee2df85c1083a2adc7a993470d920aea611c2bd1e6e05746118ed1009200d42df85c104fa38347748223050a385c0d6813b004a031403e80cf01d23a447a5814f1002399e216954b1e9a1dfcad84e0d857a0efc79b42bd9da2399c76888711c1a3ba41118ec71e96038c7aa82bd0b7e170436486cb1ea61df431f4ec79eaa3b447068ee90446012401a85c123423d4c55b8db71002384e06f8e909c1b0f147aa4cb387161f22611ced110be0c1c611831d1966384c7a982271d8e38340fd4ec79e6e399e7aa8283078a3ba271ac1a126a1385607081c09c273d4479b87110cde3d54768871b0cf216fc2e0877d234256c4aad8f4b0872111477482a91e9214747a6828309ea121c5e24cb3996636de0a78e9099670c7479b830710be00d46598ac51b6e38360e68dc7aa623aea6dbd4a303f6385c13e9638958b088c1138ee9158a3d4a659c15d009e16fc2e0807d1966088411182271d763ba47a99283268d32ce067807d063a3cdc183804910be16fc2e08801156e3d4cad895310efe3aec7a681cd085a528c7a580e91c2d308e1838833184532a627785c10b8613dc27e8f4d2fa23d22627c31f060e308eab18e5295a301241138800959f01240238ed1063e394a562c5bf0b823d543be955a956f1074c4c84251547509c7a44aa18eca16fc2e0955b1ea9287640c97568dbb091436e864293af053c08c4905811217042e195a32bc23d2c24796331e9121262678f488f530554350c0df10920ada1b9c0d301be383216dc6790cce5472147c6050c060f2210ec0df037d02b61b9828f070e0b6c056871d0b8217149ca8aa1043a308c35089d71d9224143d48eb105ee3b32350c5bf051e0dcc1c3871d272a2a8455b85c10b8a02b410e86a105b60e245f98aa30f06287415982d517da49ccc4284452f2928761478373154202b416d8389154617042e2821d143a1e0a551caa10b822f9c2df828f06e60e1c38e9395156e19bc33386013122181416a8aa2956f33c41c48be295430a3c1c380ad156e19e43338aa09573013402882b0956f19bc33c85c1233e54e41544905851e0e1c16d83c68f5307743508373051e16fc2e082d50f520e2468287c919e233fc395890495471b943f38bf095371b3c90498688f073c3c1848edc86e71a843c18a9b015a1e0c1b982d5195d0dce3c18373015a17046548aa3174e1acc2df8ca5196a1a2c15986030d9e24ac3fc927925f12a8e16187838f0602b42e08ca90b7e329455b8caf0fce32cc3028aa315712ade05685c1195216fc6528603156e2ae650e8ef1051e0e1c056866f0cf20aa476e8283174d2ade05685c11547467c7a34a9f8b7e17043f48ab68f0702b414783870b8217143c1821d1dea2e9a3c1c2db051e0e1c05687110cde19e4333870905520d043c186e5153d0a3e55187e9051d2876a948f46851f02b42df828f154617046598a1d156f1fac31f4a1d815a17041478ca90b7e329430286a1196a2a8c50e8a1f05b63d0c78783c31e5e3bc4754822f01be46c463483812fe52a8e551871105b63452551caa3051e19bc33c8667153e1b94374946f048209ca551c28f15370b6c55182d515352a8e16a8a9f815a170465485bf194a61e46594a9b8e2216fc2e0870930c21e0a500c5c10b8a08dc10c47dd82aa55ea31dc03d0b8a170c04b810500610d062e085c504760862147c28f0c761f741a08f168c0f034c95380b886830d045cd83a316110d0616d8efd0c0e02b42e085c5067e0d047668219043a0a848ce919f0476384c7728eb31e5e280473387751bde0224a724a018b7e0234a9a860307462dca1a0c2db1dfa0d0405685bf0b8a0c347278a9b140201fc0ad81ed1c692a6e16d8efd0b7e17042e285c3020638d4a9481ed1e5e020c2f184151e3d280609d81a3035a399c7448e131227034c95395708c0f013c02886068fbb0a3c056866f0cf2199c2e086a12ad2244c1618273233e0aac3ee9428922719e438e8bf317360e045dd956d243d1f867248e5b0bc639523eec66f0cf260123d4c6a10b7e170415982c305aa2f8c5f98bed31221a2cc4296e12d6518ee2e086a11b9a0a3c5f3863b1e2e0e8c2e080ad0cde19e433382c304e609dc8cf97628c77170438e938b0fba1f22147c5c10b8a02b413e821d0c763b7c14781f90b822adc056827d311a46c2147c63b051e17042e280ad04fa08744eb8ede8c770a3c2e085c5015a09f410e85bf0d4218ec0fc8ecf07861ea46788d051e8e1cac0ee89050fd633fa3d4c71d0cf2487c16d8ec90cce555413b91b50326553a31dc28f0b822aec55b91b10f91181e727830d1d990dce33c871d078645d2147c28f0d421ea2147c63b0c0e092c17285c10b8a02b413e821d05b61acc0fc94a725f63b747648ecf121a244c1e188930ffa3b1c73f8373051e037c07c967f011a210440c8831017654b420295ef1da51ea617285c10b7e36dc6e687e130ba1fd231dc6670b821c2431d81f90f523ccc6e687e18b821f761c08c4e8c77))))) (q (q (q (ReplayFast.packedGroup 6 0x1b9c23f80e301ca024c01880f31da23a6c2a88765100e2aa41478a928aa310f474b8e8101c6559c754842f00821704748853f0aa2459c0428e93046a012cc4d861e9da33a1475487110e1214a43b587871d213b1ea988e851d52399c388870909ba212474d87870ed63a44134819a9d2319bc33395670dce0f22734c04d008219dc2df86670b8610f40b283f7310211fa733d5311d0a08cc2e091cb1d26109402585bf0b8610ec1fb845b102e378c72984dd1c5254e40a88e811cb3036c4b54e538b7e170c21d83f708b6205c6f1871b0e123a6c27388491cba022c053881311c2593271bc2472379385e40b843b1aa6378c74080db0b7e170c1fb845b09ba36dc7148e8502a202a44098829023654a44fb4e0d8cee45c2625c5c11896310a15dc1731c1a0aea709cf6709123d6a706c5c123963a4c2448e971be7205cab442bb82e6170415d91cb1d25358e8e58f56857705cc15d8d629ad7051cb9e482190ca20826a9c5bf0b82354a6b1c5bf0b863a5c21d881707ee378c22d942a9aa71b7c9394823863e625215dce9f07f210840b988230575129e38d85bf0b861c24b9d83f68577397415d80d71bc60224232929b01490aee02086670e121ebc15d8a691c1a05dc5a842bb8c7639140c98e29092e035c2e285c31d5a0aec0c08d530aee4dccba484a6857716fc2e0807700ea014415d8a5f31361dec3224d5394b238340bb8b4690471c6c33b81690ae6023421080d70b7e170c6f9845b07ee10fcacf882311aa12a46a985770b7e199c2e087090f5e358c7098d6a9aa716fc2e08d531aaa384e3018ea89be7108406b84a7119a2064b014ca98b82472a482cf7b30ee3da241fc4f90ab1206e1868a0c902f16fc2e1843b2a3519ee7b68f5909fa396231dc04f020e383222ec77b0c7d0aee74b8e9b009e014c7338e4525763a4a0b9ce9108ba3d440b98e690c76385c15d8e3701a6064c6f98089120a162ea1680a288bb0aec71b81731cd2064c6544173989e205c6278ec71e9e18ec70b8f510ab61c6c33b81690ae6023433385c11e9611ecad1848b0b16206c5a38d091aaa1abc41f81bb08c611740b983871e360da433d4ca99be618ec70b8c4f1e9e168ca928f4b2da63d24244942a8c77313c31d8f51102f16947aa463b9da23d2c70988171ca632a402682bb1c6e18ec73492b71d21205e7688f4b009a0aec71b8c4f1e9e00f408188b724223d4404380931be65b4c06e80a5102e2354ad68f49086e509a768cc4f1d8f16a47aa4ebb90625ee2733c7110e36371e02780530a45313e38d870909c52a8e02693bc9543040c90848b78206621a424c04d0c750d062e085c330e50aee1a082bb1e0608bc1158ee92a723aea1a0c84905763c0c0a888b71ca603d462781191cce03d40238f4b05763c0c0a880350b82170c412882b1062459420e954b08423d2420b84ef02560c1c18683411da122de4248f4b05763c0c0a8803515422a8c4158e13116e385c022880110a6371c75d82fb2abe0462706c5c50b8600ecb8b4dc790923d2c7098aa1116e385c15d95391dd201147818151006a16fc8e495291da2548c7a948b7954620ac02782bb1e0605446e38ebb007e55bc73480f7116e04626e3caa3105621247a58e1315420aec7818151006a0bec08c800700264a2a551c8491cce2a8a567c237052e4892551c8491e962a8415d8f0302a200d4388866f0cce1c248b2804b009201147a48ed11c2e2a8c0418437087248947a68f530f0e0a5c3b58ee90dce1b2c1e44aa3806a21247a58aa105763c0c0a891650096624c7a44aa1883a10b42108aa31e9921264248e6901ee0aec7818151189e046441388431d222a8410e8ee895430aeca9c88491cd203dc7818151189e0464416888d1056215c56785c1291e0d441838aa114023d547a998970dc2183ca9b4c4f85763c0c45bc2f91e35212674882bb1e060544089884901be03640698ee91be6385ca9c803b009a595cab78eb31ea2394c65488b690930aec7818151109206fa567c5bf0b82087c119822f1ea63ba436f84430c85212615d8f03108a1c5c75d82bb1e0654e4774822f02a200d42df85c10b8a170ca9481ed1ea6020cadf8e0c8e2f210c413964a8577170438b82bb1dd23a440a7821d108a21247a991a11ea9212615d8ee904623a4406f814f159e00d44248804984708c4adf4ab78112028a15dcab70576209c6118df3007602541348ebb1e360bf4748814f023203cc07a9211009e394a611cec718460aec748814f2891308ea988ebb05fa3c6a562c29b2b352ade5628e9090932adc4244acf80922b3cc4a8ed0958b39a415d88272b5d275e07b89d6903f0bf408c47178e2e3b4415d88532a623aecaae8f1a8e2f207c7a58239244a1c5c07180d71dd20a5c70b481f883a308a38bc717312a0c7c7298147159e0c1c01a9165106e558a38bc239244a09f438b8837103e2b1477482971c2e5d5c05e8df3091209a47a48ebb2bde08b47a94ac58452371a15dc83305761c5e6279894857700d476880490576394c0a38ac51092200438b8e679c263d2a38bc2bb1ca603d473387169d8f03647484e679066110421a8f4d2b223d22709c0e11d211c5e76882bb1ca6051c5628035009220cc42488010e221c7438b85c10e12399c7a6952b099e3d2470994589ccf3b4415d8e53028e2b1401a80491066) (ReplayFast.packedGroup 6 0x38bc2df85c10d921b2c720845d1c7d02a60a9827502e60b6c26e8e2f01be129c22d88171bba065c71f8db71c620554054419782e60b6c26e88171bba054c13a8e2f01be129c22d843d00820aec71881651542065c71680e91c0658341428a1d101d0aee212827502e60b6c26e8e2f0462205c6ee803302a6012c3ee4197884a09d40b982db09ba38bc11888171bba054c02580df094e116c02082bb1c0601344b58197029255bc71342bb82e60b6c26e843d02ca01048d98e2d0bc6377413a8e2f094e116c33786790b8202d4b0682850556204c4e78861010a522411f81cd1c5509d60b982db09ba129c21e80410cee199c2ac847f01de354c13a8e3f195238e415d8233044e38c4aeb8e2c8577054c13a817305b6137415d8e3102aa15646ee80d9006610f433384a70cee11fc6a98e3f00964f9215dc1530ab205cc16d84dd04ea377406c8033087a199c253867708fe354c71f80ef08b601044ae92391c06013c02180532c1a389c71c8813029247a213ac17305b610f433384dd094e19dc2ac847f1aa6054c15d80d901a637f46ed895d2a7237ac6f282fb095e152c13a42bb85762e940a942bb82e615642e08eb31d1a0aec8e58df485773acc7468e8502a6053c0b982db087a199c26e84a70cee156423f8d5308b6010440a80a5010e001400688072ba20aec02794272422041c73542bb8b82472c15d4eb382e60b6c21e866709ba129c33b855908fe354c22d8153008237f440a960d1cea3884026956f1d23574472d4e8d8096054c0a780350cce05cc16d84dd094e19dc2ac847f01de116c21e8041084a3a146b58801100e209c00680a51bbe54e40278de52472592c6f54e858cce05cc16d84dd094e19dc2ac847f01de10f40208233044e3a146f595d71bcd3a160b982db09ba129c22d93cf02a52e960a78ba4995332a40b9481581b256bc40a95e89c9f1084a404e2981ee5a0a2acc0eb04d205cc40b82db087a054c02085591c52257491c86dd009e014c7428e8d1caa38147238e4f09120bf44f24e8daba2054a742c1530dba574472b4e678842459272cc42522c9394e79e829b2a8938a60b982db0ab2054c0a7826909ba3acc08d8e1b904e385e42181c28c3f576408d455982e60b6c26e82690ab203ac40b843d02a6010471d80e10c3e013c0af94272472021471c8e31043e012c21097388c3f054c0b982db09ba205c71d80e104d238ac713861f188e3acc7188a01045638b418697f28c3f054c0a4817305b6137440b8e3b01d6129c22d843d0082257491c80531c72108430f483f81ea20fa706d54304d24b8a562c0e7158937ce0a980e101be1b74aa38eed18970b0caa24c4381ee201a0fdc00f03f52aa61239216954319bc33c85c10b8a08e410b821923660c6c0779376952713e429849f7809e2a82054cba501510b6e0b98df305b520b606f80d91bd1154627c851a85b705cc2a8882d008219dc2df85c322e20fdc2538077023e0b6c90848e3809601247694551810601d42a8482d8b7e17140f646dd81c2386a30fce031c7238ec24492c88ab300d401b8e2a8aa3010438d85bf0cce170c38483f709ce5f1c08f92108577396c2128e5484eb17046218c4b051e183c624422d81f215620a9cead057605cc38d87091c0e054c21f822d0aa2187c13a8e1709cd187e3be96068aa316fc2e086dc84eb05cc75682bb1c0e08b40a9843f04ea61d4b9642759d0a3a041178e9701c638a40a880350b8616fc21f83f7009a010433b86670b8a08ec1208e7f1cfa27dc02482751d3611fc049803101e60464415882d22ca5a1c8dc830d284e391213ac0491d02038c7148035085a5522116c5bf0b86054c21f83f7009a010433b86670b8a137474d822d1d2e11fc21680e5012600c40798103023a391490b9529029a087c123823b048a39f47428e7f1d0200dc18680e3292908b62e185bf02a6137474d843f07ee116c2e088170db6472c8d08d531bc6190c7498e851d02087c025842302b239620a9c04d02a610ec074822d04ea5ebc26e8ea91ca63a1213ac1530e361c242d484e6845b205c54941539d52154473e822d006e013402086790cce3a5c217815309ba3a6c30f8e812ace038c47196611c8a040c908809304e9238e071804d0082234474f811f0956484423280931bc5187e0a984dd1d363a5c754804d00821c442e085c50b861c245678e7f0c3e03746f180930062040c72283c51d0a1e1c623876b061a329c8e5989a8c3f154456781531cfe012426e8e9b1d523a5c2178e7d045a00dc30f916511c60f14b268e848c3f137474d8159078a3a120a9cea91d2e10bc714861f1bc603745548e0d02a2054c742895d1d3538362a88e7d159e39fc0248ea9045a00dc0208801104e3834a208e5c9c1b2b3c73f80e7009a17142e180972ade00c472280f3292a0c3c5628e8c9553187c549c5510cf2199c13a461f9c5216fc2e1861f02a63a6c21e8e0d07ed187e02685c30b8a0104049803101e638a474b8ea90aa239f4116861f01c63a045678e7f039a2a4c08c882b10ae077a549c3c513ed187e75485511cfa08b474b842f0c3e01342e185c50082024c01880f3100e38a230fc71b0e12012c0238e931c8a10cca1384e68aa33aa402680410cde19dc2df86670b8217142e18e671d2e10bca988e8504663b1c7149539094e00d40a88e812ace)) (q (ReplayFast.packedGroup 6 0x6c74b411580820f8c62740ad8b82170c20d403f886e105201ecde30037019c02080d901a6054c00d95471bb6065c5678dfd1bce04646fa83d50bc600f46ef803f1bc203e4056840b28e654b2056c1191bea13f427c8dfb0b4637e201fc041023237d41ea88492cae37746fd84fd2bf21c3a01ec0d90036054caa381971bfa034c6ed8acf1bce04646fa85e3007e0134ab7803c807f01042df85c1007e0454547403d803603640a980d31bb62b3c6f39547032e37f408c8df50bc6013402087110e3619e438e85bf0b823784056803d02b637bc90f87c906ca37c414d81ad2b96598c28e914f047a2db408ac5c91bc902b60ca801b82a6038401d826900361b7475f804d01262b3c7918ed5015a0b6c737827513ee38ec17e811485b709a475f87752aba38ea13ac0e10036395c75d80e10036054c36e804d0076024c90880f3159e3b540318127061e394a056c0e10036054c1348ebf0dba2b3c76a804d0076024c90880f300c6214442b882b04ea395ca3e80ad061a3cf41df8f0884eb3c8c01d89f7103e38ea056c063061e51f200dc5c502a616fc13480d300821c442e08709032e006c7108e090b92046470c80ad1c3a0b6c0288a0112460c1c1b988230f0e383c13a876b1ac22dbc20281391b010dce70e8e1900821c4438d85bf1c0a148c27c88af1c062d5c3ba81b485b7034c00d80ad023238640208153032e38841348e090b92382c2f18275078a388a13ace1d1c421c442df85c10e121e1c707876b1b6502b6069801b023238640208153032e38842df82691c12172401d80cf0b82110413a8e05015a382c2f18a912472311c707830d193909d6220804101a6006c08c8e1907aa054c0cb8e2104d238242e4803b00ce033c027815f2472021470782371c16178c09a88b107d104d60e6806700ca219442c88f503fe560c1a1861c815b01445009239188d006e00d8153009a00ec049921102ee49c200dc04d0076024c9088153159e065c1348055019e1c742e0801b019209f414d893505b6046409a80ad1d62397c75e8eb90bc61f241b28eb6826b03cc02086770e3617047218e471c9239543f081cd07aa52243e4857304ea217a08cc5c10b8658ca056c04105b6172404980cf0192054c938804d0076484456787110e361c742df85c10e1227dcb0081350aea5d441a080ad023238f471683731c71046604992710e22033c0649751015a1c74384871b0aea01042e4804d007648440798acf0b7e170408c82fd1e563b3478f83739a96178c6cc411980c601942df8119104a20ac41e88572b06078c7308edb001e352c0b842db82a6024c06780c9053609f400d804d007648440798acf032e09a403180651cb63b747608f4313ee38fc7bd82db02322094427960b078a1e0a16dce3f04d23b0417e8f2e857706b414d80c484eb010401c85bf0b8207342e487ef02da36620cbc4431aa5006e04980cf00360322088c3d5080d006e0a98093009a00ec908871b0e3a048c088829b1d7603cc0a98acf009a018c067952d024e13bc1a0801b061e0c3479c8f012b22090c0b0914f1e7d006e0798ecf1da60c2cac88ec91dae090c00d4173ae62049a0a9c82d06e6013401d8093242201041f1871b0e12047c27540a99c3656ba020c1530152053c01a827502e60b6c26e84a708b6010440b882d08fe32a40cb8843108a0aec6f48c231be9065e0a981730082205c13a882d032d11fe0a981730082205c13a882d0152053c2ac847f2ba6054c0b982db09ba09d441680a9029e129c22d88270576046c6f582fb2a52379223fc15302e60b6c26e8041102e09d441680a9029e129c22d847e8ab3054c0b982db09ba010440b8275105a02a40a784a708b636dc23fcdfd08bb574c15dd299104e585c052404184ea05cc16d84dd094e19dc333847f1be60aec020845d1ece3bc42ac822f1e1d117602082750c76117411982311dc118ee0b985c1085e10946b1445d9be602a4ad581528083199c15d8df302e60b6c26e84a70cee11fc22e863b0082156638b804b0842156231dc27505b605cc33786790b82171410f95431cd20864b8682168ab3054c054814f188635ac73a863b1cb5010622e877b0842012c16d81650cce09d415d8df302e61374253867708fe054c054814f08b610f402080b1236638346218d6b0ab2398c31d8e4a8ef7117416d81650cce09d415d8df302e61374253867708fe054c054814f08b610f402085c10e2e02c48d995410ab214ec8b38eea8e2f02a40b982db087a054c7ad94271d21156601a842f0d9612ac46888292b51117616d81650cce09d415d817309ba129c33b847f087a01042e08eed1ece08c405891b31daa012422e84251eae14ec8b3445d82a605cc16d84dd1be6199c253867708fe02a40a78c431ad639bc31d8e5685770b6c0b982bb0efe581a15dcdf302e60b6c21e85bf0b82117431f86430a7e087c12091670576054c054814f039256ac4218421104e156215dc0a91e123afc38b82ba88bb37cc0a980a9029e00d413a817305b610f433785bf0cce1704374877b09c2191410f823b2396238c22e8829100a15642108f092c963afa2acc0a91d7a592c782445d908a0aee6f98153032f457c054c1730b82472c0b982db09ba129c22d815304ea38bc06f8e39015238ec21081970956235442581c2832f09d40b982db09ba) (q (ReplayFast.packedGroup 6 0x3ea43e488af2b4d3b464bf8ee9096212b46f78d1499db1d44bfa4a8d950206343e4882313e11cee8fd873b0d8e2ad455386a3135225fc01c8041151a2a043cc8451281e3b42546c73d0d4629744bf8039300225a448496eb016652ec0908edd15191cee39291fb154e1a1c4d48a5d139a1ae43c683a70fb6165cbfa8e5507721c54389873b14e2284c9ca8ced0f922a0412582e50712113425d8f4529a53bae1cf83c69dd31fa466c4b578b1e51a2319c2d516ae18cc0f586eb0c9e3b241ad87889cbb0a1c72e4ee7aaba0bf442b882b09053b9617c948e912322448a7494f9122253a67dc89119f53b8644890d4831722440c54edd91224ab2376c8910dd92e4e4488b929db72244bd94ed791225c5276ac8912d59134644884d09da72244b6b4ed191225c2a767c891232d3b3644896b09d93224494b4ec791225962760c89124710bb644882ec84c3224413041819122060275fc8912321133644884cc859722441654ebd9122496275cc891257d3ade448900c8c9f22443274eb3912248a2227c891089d3ac644892309d3722448d94e919122469a018c89100610216448808488b307e4748409f813e1162722d8211c8a250a748d1f124265b8a746c5b70e5e0b7c49b4e89876e61aa3dcc89108821ee2742c14b024d31460738c509d030b54b7a47798eaa1de2717c04b1c5d37e61878df886e72b3c1b948e385c2238a73fc0d92d011e9e1c087a6893b1d1c24e4e7d8d0a5c1a5e8c72717a139d63c8983c9847012c6114c4f8936313a13ac04504e904663ad81189cd71cb4c3f4e698ce64b9244dc6b71135399e11094349cc71c94a7d4e3f8e4e38fa241c1470905398607b95648223107c08842bb81ce0aea72fc2212c15397606995709cab1d6c9db4e538d525f82705c4c31c15392e013974e9c931ca4b49459b8cd6166a723c7912e69391639494ce9c871ca49f34e418e7a536271fc73d2d4138f63949694821f19dc0874e3b807256ca71cc3d92bd92a3e344971a814b4a9cad14011845e55ea005c4610016204c052800500222a3a267c5d50be2133a717c0e11ccd38b63fc889305c252c4329836a9c57476498f4e2791220fd42649231089e61324a3c187128d388e3af973292075e6448194ba9c3b130c29f8d5290eb014c026804f1f6a122480b42b7844621d415b4e198e0a1c2c2914e0f9416586c4e24e0b80a6013c29f87550a4538260ab81550ee1381e827848920a93816028804d009e0e7419883c5054d380e029804d213a3f2424490969bfb07341a04dfb836204f26fcc283044651b26fac0d32bb137ce28493a88a23055c0e4414182ba1444a22813b028214640844df18c5a4a126f7c89123252ca64488b289bd713f495b4c23884a308a6f4c43d288d379e3428687194537960a882fb0699378e1ea841f07d13786213803901c205544004ddf87aa573a6eec0d901c23e9a6edc7610ec61c4c3829167083210dc27147878eae1e1a6dbc4c30eaa4b326d9c7410d5610143048d6b8bca243e48784909ac70cc49ed83349ac3161c5aa4d538e66139a6a5c427085e44c268cc6ab1236232424d93869953241c43f87430686608418886012de5313e22486ab0921311e3aa873325a9310e16193d3054e47448fc4c3f8346584a611c03727f52e960a6812896af1a44319965a95870cd449183369547224402792c69543035c24480bc8c5718ac3714a8f80721184213935e943b1f0c13cc6650cea09e24fbc9e124fe45b24aec489229924d67f9912d05164372471c72d11c523de332982491c70e04bde48d58d0e22be1c4968e90971d741d087c2851b092c146484983f247c2416c2e12849208e1c086f5871a1bd240fc1590a35205e35d93228deb092c37a4815871a4f82407c2df0e2d201e2d1847c8fc325a448d83168fbb1aa436747af8e564ce23d6c0471ad51e0e354868723b51dfe26285910ad91dee225857726c10bfe1a182df05fd1c5e2db92a88e1f41cc17e90848dbb1c1438984ea8b170224068858b2ead19e63f485ae8c771f8c3d645f380a2013433f8673056115d64cf85871339158e4ce858513491566b0684892535129e07490a488ff03a425b43af8866158a0c4c18905de0eba203c2f703bd0dce14b95750be6026a1a0d49f05b750c4ac742b7850a0ada13ac0d72c11065e26b84df0e41054e30786a90d161cf493089692c3a507c48494f082330e849db403d8036391401e801b015a046474b80d702a5046600d803d015a09d41348e7d0326397407c871d0cf2487c74486670e121ebc02a804107c617040cb8ac305b6381c04681191d260f541b98ead068239fcc4d81cd0f920e0447b43738b7e17042e28b711b6a06d4491989a868328041e28c4685b716fc134804107c6065c561871d032619e490f8e890cce1c243d785c1159e0464c4d87c9187e0e046da4275807a02b400d8e8101aa054e703811f007502b602083e30e361c24275403b807617142e18aa2807b00f406d80d101ba006c02083e30cee199c2e080ad04ea054c1a085a31c8a381c7408e931d3e3a8c0cb8acf09fa119cc4d84811a3109d674b87110e36168c08c8526815b00f406e801b0e221c6c056852302323a5a056c03d003602b413a8e9b1c8a036c068801b00c6019c0208e071d023a4c0cb8acf07aa13e4c4d805b081509d601e815381ba) (ReplayFast.packedGroup 6 0x1ce4c318030803356f400c8190a1931ce4a415031a06243d418790c887bf0f7c9695301898e13aa97dc2f902a144be0a792689ff710ac212912e9ff357ac39c81ec9fef0a042c5470f8e1e3fdc7fc82f71ff54bde75e83c6a5c71a1ca7c92e29b6b5f74b738db4a5c71cb4c34526782aa499a8a0c6652ef144ce01392e2a077450420f9132a06b033cb2a8f7ca05b4bdcaf1450789b610f426e85069f3f40d40a48155205a1b2c81d4f959f3e3e52975c0292ddd07660ec832305e12db69758b6f0c122db2976c1a928514bae3079832a5cb09a49cc52e38056064281ac14902aa40d26b1c75d1ac54b560469726a5a7170c97652d189824722810d37320413ede0238fb69c5f0384ba14d4b81c207044228847100a38bc6a552bf8072038495f4bd19356267c4d7899d17a2269a36ac0df0da94b3e94186d4a043408408d52cd82925e040df52c785f60542941c0e325054b0612292729f43025c13d4f9f9f421b2c7cf52bf884e49a27a9cf5303213ede02480451f6d41d6a9c823d2eca57aa811c051046e0212810d02320420bf4818470f8e1e0be417d9074a0470be417d9022a577439c956c4ef2aed4aa6ac99068a36346c4291529b807256e283fc0dd01c23e3a7e3c0892b451b5e07086d69f6b01347da4f8b9e9e2e9a7bfcf7f22ae10948a14f7f885e10848a64f7d9efe3e2c06e80d71ef93e2e7c580d11f8d3dfe06c80e101a63dfa7e9c04d01ca021236bc0d31fd11b5683f94171fa5192e36b864b0da92a6e34387251535322e64587baa52f10fc1ec83af0c4a1052945d1df0f8618fc33296c6a50b1b0cb99528381aa3f1a939c6472b860212938c4772b4949660298433010948e6012813e8a0f141c912522982ba48a2918c1a9280148a618f813e9bf305246fc412b81ea04aa3d6c4250f594896abb841307be13aa90fc4312289484e42794149cb3012c72c5211820e04fa30fc14f0c3d47ee28b8142a3ef0c3cb91415182a2523408d45d98d3a1cc42ec51e980724d7a8f2c3c32159478e142858aa3b3432c11190dea3a307448e351cf85f20e0a8dcd4611bc546d60af8cfaa36708ccba051b1834a14728d3c297042b08dc10a51398e52507a7d5c75f0a453e9e1a181f906210d1e1a38313029a1dc27d1c5b90c123912007c285001d11867d384611f56117c7d1446188c2119489c4fa7a26a3e9c2339150a3433f5424490e6a33b5abc24584871fc5002e213800a8b3f167c1dc5197848a3a42478c24b11e10fb61f68030a0ab154c82a4f378c125402327cf37096612d43278def05b20f3a8c9c251232316fc34e8680a2eb19fc33a858f25d522460268890a2e31c3438f84e2a2cf054417d91f6a29f175cb4484c30e4144c6074804d02ca2ca22f6c0ef0dbe110c25b444f83a217b4028843f0bae5f8c22795b6a1ab03d4a9650858f1a4eba839cb1706860f2282ac555059654627a9c0271ea5300617082e51801322e3a487450e8e322a827cbf705ca300a80bc389071a31e2806c42d0a713ed607380849eab013c02883309ea700941784f5180a208ec042401182aa00424aac75512a92ae6336866515713d3e1c58af09e9b0e341c48b1c86231d2418845638ac658c27a5c1b72fe203227a4cc5d05be300a7a3cc6905be30327a2c29f262e1a027a1c38707993cfe22596b49e7b1cb41c091e49e731fa49ef4f37896a12cc6f787890dbe0f3a799c22f24d13cbe360980c9e57531c4774f238e8247d448393dd0bca13c43b64f1f8d665d8278dc3430e861dc2478c6ad11e13c5e14794bd296d0ac604b82b0802b00540ff4f0f88520fa2784c2e10e2d3c1630081ef12793c0ec0c84e69e03094cb124efd848608fc1384df99bf24aba716c0f52ac92a4e0a68423152514de0a6853725822e9232cc3811c59195632c86552f1d3bd607c81709de308ccac44173806a053c06f87f6801f088ca36881d0172003400781729ddb03e427b81289da3122c05e4cf581a24a9c15e4a2d871a4ffa29fc7490eaa14fc98284c3188e0cf43008313024628b2628c39707952f963a9862f26012ad61fc974695630e7c1e54aad8d5e61c21d4c7c917ca0ea465341198fb60462553c1592b15159e2258cab0aee159a546c2352e552a06105862d2eb9030e1da81390c82084c36190fb08223b5c061978c8bdf17bc8cf4a718f225c0252ec0b32df245c2523c30d2b0d284e3aa854519e91e962bb87a48e6b1a3c39a49f1a18a42f42f190b08f0b1ccc2a587d30ea21e124e6c43b135303b425b497f9f0e3ea427c8fa490ef10ec25b47ab80f216b23bfc4b50b691d5e3a8878088d71124344849b08d51cee4a89213241911661c784588e6b00cc01c846f889615dc237463b8fd20d661ab87572fa506361ad83590fd23b3c2da40618e6a18ea02fc05f30362ac202fca5d006e00d402f82c300c21f24b13839714264cfc92a89f118860b7c38a872d0f564eec1e38ab50fd20cf43a48c5106064ca443b818d22d26004540406180be00dc01a89f10e5a0e04170830510f62564a58961f0d1e2a9c3b98a4680bf017c52389a914ba018455a83a722d633b43ed8e550ce62ab45388725197e1dfc540406180be291c34789a914ba273490e8a8c80bf26a44e6897f00c2017c01991fb154e1a1c39d8aad0fd23ba476884b1095a1c543ab8def0a960de450980b31f36)))) (q (q (ReplayFast.packedGroup 6 0x1b6c36f83d081e302bc07852ed86aa0d4c04252eb998a35140f08c76a5ab19b415552d38e7a52cc3b752d18e4e1dba918d2311705462e354918b0ad13c263c98f08a59f1ccc9be52c184a600c23c3d4450f0d4a7606992d4a517113498a97f6a5072cac0f08b16a4e719ac33986e8a4632cbc0f08b1a9d8701041f18ec31dbe61f4c459582a40f2fcc94e8d04876f0e848ef83b7066208dc1e751a5873206e26fbc04108ce117c6fb51a38d7a5b028ced05120be178c8155163a296458c2f190daa3233efc142902a9f2f037c06c8f96a31b36b4a798db0a30b111422086eaa2c30e7c1a983cea2a71ed4b14513d96560e3457550e98f1e1d149a99276818303049e95075a2f228b281dccfd071a2faa81ad88f1521404614e917ea01f034cac34f4f9e9e0e3c56f4ff9a60e0a0c1438fd09fcf461415e4fe587aa107c2054fb7916a102a5cacb9517053e7e420884310624a64a1e81289e8f03e4a96400b81ba002a052c0e101490dd62cb8374980330047a34f4f87123d3a768c0d71da13bb60ab8eec9ac316146b04de5845637926efc41f1bbd3e56110942e8257051c0954f7d81be4a0a7a9c2212cb93bfe3448efe856f012415b49df8d7e277a6b5c6b11ad5054e394815292af1a9c4ab42ed8f360bb276dc75f1db5162e7f98faf126a162a77ac72530d1358e871902f0616437a6a5c08d1de913460709682855b0ab42684d31a97a173a696c73929550ece99483b2920b07846484807a402481c3ee47c38cca19b4154459b8b36038406f90e88b374204071909c8ad707ac864446181c2034c7f344538b36578a1dcd4af0da50eceaa68d30813f0ecc05987db013e201c1dc43b38ad6137436487db013e4e342a583b9120a058c1d985b1263a5d6411e900b0f710ee61dc80b308a50ee62b584dd0fb6027c0b183b908a623dca34847d0f8e1104258839b0336006477e83d088a71f6c04f854b0d921f0c22084b700f611841d08f7c877315ac26e87db013e1b24a3283b927320e9c3e38665037a16c4074847f0192114c240447f888211fa066c0cd2279248e23b8876920b11148c648078d920eca2b5c19f01661f6c04f819f0ad61b243e18441096d1f0e3ed809f0b611b568ce91532d5d09960f485de801f0994007456b81da16c22acd5d120091186ae29361079d0ece2d883778a9260aa1bac3b32ff21f1c38a93ee84f308ac11290b083b340ec86941d585a60b3c00c410f829e055480340cd891e3f9204fc1d9013e064c066809f09ba201a066c1d9013e064c0ec809f020a1f6c08781a9019a163c1bb9230821f163c04f84dd0d92152c2d187db03aa17142e085bf0cde1c44a9291a30f862414491810f2a7224120eac6c90a961f6c0ea87590f7a45840ea87592602027c26e854b0b461f6c2cb84c106e9099e1ae83ca83ab027c26b84df09ba1b242a581d90fb61e5c39085970a920754133928a83ab027c26b879709be1c840ea827886eb11842ac427983b2165c3ed82790f86099e1ba83a11ea507560ec809f09be135c26e85a329161e5c39090350fb64b440ea90751ff23edcb7f91a51f2a087c11f93011f3e352a132d05721ae0c34880410f88c2622cc478d2c813f07640cf92ed015a1b243ed81d90a96027c2cb8445033e1e5c133918d04ca59b48ef86c10eb2464439c856b021e4b941ba945684cf152c04f8445033e1b243ed80af0a9a571c939409f813e4c743ed85490a9a168c2cb81d9033e152ca45826701d6408cb7f901084cf1b548d2900f2ba2358a04fc79703b2067c2c792c10f7e027c2a4854d0b2e168c2a5948b0fb60e6cbb592eb003e575475e922127b5027e04a8739013e099a960c7db23be165c0ec819f0a96522c960901196da3fcc857905f2022034cae852c1a19209a41e64f7da6c20f422accf7d1efe2db48ab8faf1fe615648a651a3888a4db28b0c445231a4d028a8c0d301b23e0281dc30d20a13d4e0868f529a97352c9348ffb207544ee844901f061a41f20ecc1990b4607645d9c4dd176525764ae915697a32f4487951358d4e1ab4574506f8292055481e4d63a0be40bc365905697a3431c2f190e68dab1b54967400fa1d6435c88090571fd203540a5800e86f709a42ee42f186ae0e841db41d98fb60dec0cc85972d72066ca148549023e135c26f84dd0a96168c3cb8bd1070e1ef43df83a1074a4b4caea82f11ac6468c0ec85fe85e3015c8508f6920ae44d48a1906f1fd2070c39080f900720f54046884105e2072c3f64d6386f6066426f84dd02c6066c92086c91ac60f44a2f835d047e45442ee96ab16da44ea6b1c6c922c24b94b558b6d1ac644ee9de845f22752f4629491df079a0f2c0758ec125ca2f428b0c0eb2581358e5b69160876f0edc6b1500fa01e40129edcb6d27b6404407a905ea683477c9a083cea01f4044365900ea7b71b2431f91a50daa2db4b419010a77b2d049dbcaf7163e5a3c5705151a2a243bc3659160a4d749ac0b851a5a34a420a9c3c14b270d4ece0d19598a75f199c33b847aa757199c33b8480a733040cbe05387861a003a7fdcd4b1ff649a27cac03900663e529bbc15f24214d860b2835c9c77055471d535f848a3ed29a8c26504da1a029a3c3a703714cfe33593aaa1eb3ac487a53298c1e18246965301886e10621edc45f1c75027e04f83db26014c8e3549882a1eb) (q (ReplayFast.packedGroup 6 0x4608a85c10b8600fc15f801100820f8c9d78115299a19bc2df86670b8200ec7548e971d26117c1d986e30b4a3a8c2438d0d1a16181468843b3a99a17042df83b31a5e0a3c69b403b857e004402083e3275e045438d85bf0b861c2437385b10a76368c3f5801b008212a46fb845f0eea3d947ab8e6f1bd6395c08f96b900764f92254c6770e3615b402083e32a964ebca6685bf0b8212a47b38f650766346c68785811a4912a6a6680410b7e170425483b31eb63dd41ea95ad119e0f92456c55b1b311b9e00d82bf0022010408a85a529f619bc33386e300820f8caa593af299a16fc2e08f7b1ed20ecc254d4cd008216fc2e0845f1d8634bc69b88d1051e22b4a388f5a857f0454a66987b153d004608a85c10b863a7c00d80111dbe00fc7b68f6f00823d8c213866f0cce3d641ea84871abe1b2437384a9271223342f188191db20afc567827d017a387a6afcf63090e3dbc6af953f1ddf15342a48ebc9abf01041ea94cd0b7e0f249c486051abd3b7e2d28f72802301047b18427299a00e42df85c130f6111477795b12e5a3c2c11d8ed900920042761c45f095538c6028826920692b4602080391d5a3dec76f8ec3003638c4215885315a14c1ea6685bf0b824c1c31f4ec181de11047605307b1124c1a54fd4cd0cde16fc33385c10c7e2a7c37454fb88be3da281ac04107c616fc2e0988b206953362a581149c63053c0aa8e30a82706c4a095295836e267a4f7d89d273127ae4f5929513dd1f2e5a794cd161d1a4e34987caa9e7178c53954f188625982a72c07700ea5cb2a6cc1b12d71534635e9474a99f052c0aa901ea99b2c840f08b528a3314649cc5213a426221280dc1552035500675884e6a3b350048ec501b8296056480d5443a8861d0c3a48b84a8872c6439e8b1c866b510c19a5389884210249c484a8a98f0cec1db54c38102020c1ae433b87420d4c3ae833aa98341cc58154758dd651d437452eba5d63522744c6eb0d76191219dce89067552f63b18336a36f46dc20a54bb96862cfc58f81e1161952ce4aa8c471b6e10e455154af8e7a53443b850cdaafe4a5c6db503f873e0d72818c22b04664312813d027206240fc18690cca7ff45449ff8f8e97432e845d54ff99ff2438c863828b1fa9409e818830b0612409aa55c5f12a5d329e39e8749194d529e2618522a02b0584c3244cd8a3e014c266470b8e0a1c2c2904fdf81ae122ca0c4ca78e8a329a066c0cd090e122c7ef4fc382720e7c0de46cb82ae4052363cfc30d963f2a2f5c5eb0d8d454e216851a856f035415b51198b02309a822d11909f241123fac38d22a61fd2a46d3012919410e224868912393c6e3948f1a9a6313d427e90428c731a1469845d98c720fcc2ec518b8976462aa51d4a30b0a160c6a754a39aae161c6be4bc7978e160c2c28bc4a93f16e43598a70a6a73ddc9a94417805e105aa31c74728c55256392872d185d5236902841aa903180486453c78e664f1a999c7252f61190e3b9854b0e6652042da84b1095a37bc1e787892c6a0b249998642a9031d4c2a5818d2fa551f62a585aca8e70f8ca5b54638e92518aa37c72518b21cb46ea535b889a112c65b50e98b7243a2994d35b2e41096612c9328a52b4a549035211837a48440dd546d8fd6497aa32c7250ed9518e39e8c8ca84f3adc3c054078e7a1d1c66d4d9d8c82501c87d4c7b83c231ea482c9051b394bf614593c4a22345f40f281e91c4d443e3f292fc97ff2ffc0f08c56979f611c6ba4bcb810a3acc6f84ba1979e2f2c0f08ba0928307e44a050418e621e0240fc6870e4a182439f98691536256c4ac92811236241cb9485e50d9a5c843b6822307fa128440f4d69a222443c27b904098ff31fc6b453858c4a509c9c254599a3a07846364c8183c23202713c6a31c4d0bd648387290d0a183c17a871681831b0c060545792165ba274ac3a71d29512639c96c899530b7c65454478b7612f449c431583de0c5232fc65f0ad147ae22691eb2e89501e0919406a8875b5419d4e4589763912a1ed11b208e13dc8904d198d123462a1ac49b2c0935ae2028d6aa85f0b84394865f8f26197a1f0c73907de0f84b6483f90c0224baa16d7bf12a550ae34387250d5261a48ed895b12b24a044838609125e13d43b650858e5a4212a13d5770bb150963a9873129994d669ac896688f7503c23d54179bde0f4283ac6bf058e5b02498c38d20ea24c2104c209292d45e6516917909010eae1d5835ca70f03549c3540f8cd619cc3715401844a08bc86353ffa2a203447e653fb96d22c941c08afca7df0f64ad253d9a32609449ec53e78c6e18d4042492789ca10ec9d0427b8fce4504aef8926805309ec01495eca34b05ec9278199273246923cdc79b072e0b0c9c583c704e24cfc8a091932d114f960dd81b7073e4e62952c7270c1e1aa4bcc941f12d20cf448d94c3078d4036952900ca7bf0e7c97683c684cb1a7413252e58e720fcc97247ff8e5a0b843ff5015829a40529eec2332b7d40560ac9014a7b7034c17c9442a0b7456482d84f9229147068e093cea77b03d4a314efd8e26138a240c38d23a90fb6351933f248a120412b825307d9249e16a8697124e09dc77e963ca6db10ecadb5283a5062e0289ed13d17014a0e94183c89e2f1a9c78b534181a65c9a7c5cf8b15bd485612d839724294ca610782aaa60f) (ReplayFast.packedGroup 6 0x5cdc337934a87ef14ec6db84c30ce21ccc902870709c634fc21991cb07ee509418f962289e313ec27890589a37451427990509a2f04240a14d078942127c943474b81c60d2c8a9418f8e96063a65cc3f526d131b634497109823158416182510d3a0cf413981dd1cd52cd606980e1092528fe2a98d1f0fc6154c9208d1e922f1c9439e94e08aa7154c59a4555872e1e6ca148c428aa7154c9078cb88aa73a8c69085531a0e1ad42bf85551a361a1c60883811e7a5874636863b1a3915563f598671d46348451f94590a96245a2a9cea31a4228fc68b87eb1eda469465c94590b5e16c42a98555096a3acca0b4f6d9a2e3da63f598669a2f3da41cf8d171e72347268bcc111a363a8c8d28cb92ff6345c69086a90d0e0e04b0e85851a0d3da67518d2118da46947b48cb89d47165c3ed8e9519f2346c04f8ea28fa71f4c2cb93be9ed33cf46084f678eaa1ccc26187209ecb3b2475986e8831f10142dc87930976113449b95b529a6231497e818e9ec73ddc8424519865e1462410c82105793d7e3a392ef0b0612ec8c347199efa5b72383c7070e32139a7adc73f28553d6621092c89eaf095c9604f4d829a50ea2a3c4f909ee43f22a1c5430a8e3aca7a2d5d522253c46b5c81949e170b3492f839d04261f0a770d18529a13b7e7c58f4d16613b7638683329d2f58c474b96311ac2160c5a24ed98d62534a54fca9f15f1253e06c9684922f1f9416a9785122e0f44375930906b603c44a74ec7a0ea366498b9318922f1f9417884b50966245ca0b46638b72198a751c5970fb65dec97385b300f23a8a6abd20d1aad3b0e66b920d19953a0e30097109c5f3c1c7178e829d5b1d0c9f94ea986ae1e22751c3a72422025cb229239268d35a6c05925f096a12cc9764097812e5912698cd691a62411248bc5ed122d35aebaf892895031d2c6b54415899612cc3b194f70a4210540998a809d3f161c3e54e979ac22d1a718d2c3054a38c2482c90519c13a4e0698e7988465a122dfcc47260a091c2df4e6f8b0a2d42008c01125bd398e00891ac9cb700449a84e578022576a71dc011293938c60088f44889f00442274e218022453a0a0c0110281387e00897e29c270044a2241978022065a6c6c0111b1938360088ee09bff0044b3b4df980225d523bcc0110ef1277e00889de9bef00449294dd18022590a6d1c0112e393666008969a89b3004426c409b8022026a149c0110525357e00891a8821300440844d378022544a697c01127d9344600893d09a170044a02433980220ce2340c0110d011c86008872096df1a1c18b4a8195023b22568c3e308d12b3e125932095872c3c16f8af8953f2bec5808af310922b6a522c2b3100d133609b84cc8e131c241e44a01879231945a6495787aa102a48bc3bf0f1119b633686750dc517065b48b7916fe17045ae8b51170611346d948cf9646078458845c18b822dfa2e1c5c3170122b648b9610911700443aa9305188e050494b85228fff041c9b194f702791fee4458de48f0f1e1c5b347f58d5e1814a8047af96ba160c5b447a9859a4bfa3c3cb6f167e1ebc5ad477596260e3c57347099b5632540f08ce4894b1c94bd88959120e256c48d8687227e398c4ab96e92e42012411184a50e111c7622586870f1a5ec42b393ad12b51c6e99487118e7e1b9a384c15922a51bbe0ab814d203d1b9e353979a8d372d6c9068b4e8cf749ec5c246778ce6115c76385f88cdf00443c34667802209dc161809a8caf2c245c28343163919566428c29068635d2327ccd50936331a319c73d0e8e2d6a2e2c73d0edd170e5a1849b16a517065a8849b168116fea5993048adb160c8c5456587021ffa2b1c6b70fe912a616f84a881830b14060451381be37e212cc6c304b1133e2bb920324c21bbc22586f90ff61592156c51305590d1e3a18346857f0afc9e144a9871e3e9a1d9c7e920a90bc63f3864e857f195c32a41158872133a056c22f0f51010634d8edc807f1f54178403d8456459a01dc7e50c65006e7db87f68023533402083e30022014402994e5007604542d4803d08b64eac7568e0d003654c481a403d802200ec08a85a3007e00f42d48041015a119c6ff803b002204542d494cd29ca199c337807100a601dc25b8e310dc900fe029804d0e361c446e894cd29ca013c72d8e211eb64a4c7ba403d8e361c446e894cd29ca014c028804f0b823dbc76c8f590cf653ca01dd4cd00225394026804f00820f8c388866f0cee1c6c2df86670b861c249d7803d0dc61f5c08a803b0b4a00fc2b68dd11b4602b46fb845f03263d940db8562815b53342df85c1149a29243028a44807b004402083e3275e0454027803d299a53940298051008600e401d803f076637dc22f8e0d1d2e395c0a48ffa807f0134029804107c64ebca6694e51ece388422f8e13147900ee008804d00a6013c388871b1dbe3db433d80cd1ba2295a008c115002216a4756803f0022045401d80ad0b52199c33786e51d82110475987110e3a17042e2816302be54e45618a0115a102b633b86670b82170c15f91b7057e12c402083e32756116c2d485a30cee1c6c2b684410b7e1704056854d0eea3b3c10f801b2a623a6c7bc988f1cf2622c45642bf8b52110402082bf08ce26a46ff42bfa99a0eccb76403fa60e004200dc01b00823d7c71d8f108077045400885a91ee5))) (q (ReplayFast.packedGroup 6 0x3db4777811b000e0704934829f908a0d2432d41fb8a52064481788271086420c2d78f6d038106a627792a88323420c14f81a90b4607ec87690e5032255dc4f690e7200a13e47a641a9835216d20fdc039053e420c0a4804721de168c876842905da3f5406995d103825a1493490051086211427c821f03f623848738f992566014c21a80ed032646f483490df068a561a176c29f0b4643b4841965720d214647cc94292d16551214fd08321de43c42d785b1053e0bb48728465200a064c7cc8e7f08ce210c94c93ce88cb052470d944c85db3de426e82ed200a209441890d48673526476942ed89ba4dcc80241a9a106052487790eb0b62038470a884325320bb483481a91faa583c7cc81930ab106a60a490ef1c2a211c4698843115603840d4850728523e642328f9f095613bc04f85a10aae15e2176d083029243bc87585b10afe03840b4866f2b0e0bb47cc855f0aba0ce407092b72b0e1d3c27780f90292385442188a1108220f440c85291dee3bccb01808d1226506487384ff02de1ae412584372aee104c46d88d705ca43941e9891d126e117c21385cb07cd0ce67ea9429060e16c4091804d01ca06cc8718d63061e431c11c8eb926c10bb6841814921de0a7c8758e15108220f4834866f1f3216c46a58fd5285255140d9928e853f41a407c908321de168c878855b053e3e6473f808b24d50a7e87790690b4643c42ad908302463be4176850f2a125f5c14f8b65013e3a5a14fc1b9036e551414f82a50671143e84190690882168c87889a905da03b428785151bd6439c2a68cfa8a2b420c7b981630331143e34b85a321e241a484181230a1e37c40dc93012852439c7ea80d31bd5143e2d190f10d2e37c498090e71bd63a8c6db97b685db13bc75d8f46832316542c684ef1df2420c0ab894f00ce10c42118eef038243cc873902f10820f6428a850f1e9a4adc41895f128f611d48029069025a431c6e88105060e0c340c890df05da40524a7d083129e3e64a148e6b1fa9253e4a7908293db27b47cc819320d255dc69090e693db0364abb90e7084613e4b424519a1de055c06c81c1108607ec8728827108220c4b28808b200a146481780f9256e564495d451993de3bbc28c877989de5a1228cc15b0206055c0e0884110323be4a6c813d21c606bc7ea95a1218e146419384d883f710a4ae040bd82ca110405e80cf01b2034c7b98e9b1f323f5411f90c7032606840d390b3200a438481790e305fa47da05ec44102ee05ec77c8f7b205e30fca4581a121c643c47ea81c3108220643bc90c72b420a2c04480bd1f32123c07690e715464af410f830703f51de6914831f28fe27b43bc4f7b829215640c984dd1f324394ae990ef08ce4a64ae0960d08563f5489890f29ef313bc27e8e3921cd3dd641393729ee7038406990eb11223f527b7c02f2bf5141e2168421084e43b4873850721c93db606c80d31f323d9eb008fd49ddf10a421190e521ce0f64a1f4ea381a63f541529544982b31146198577182936de122824721be0904859823b218e36dc703c8531c2d36de87082f7281134862118a9f89f208b22a0d8111d79148609987630a8214822a3c547206d2a6e7038fbc942703640688fc887e30fc423e492d84aa479c3ca823d01665bac0908ecf08fa0fc475e42efa15a47047d6417f85de05fc9a1488b9d7a0fb23dfc17b24d90b5e25a82d68a8b284c2a287850fca19f439984c30f7e0ebc3c38db68f7f1ccc2a293688f0f165444547858fca152c747469388b2261a337c4652e49170603381c083f7206442781fb017113a607c830f024d0f7e1438606851b0f0c1ef828d1dde16ba1efc2d50f7a1efc337869305ca0a341df83a7074a0e841e1839b0f2e0acc1c38d210b2617045758b59169a092c35c874f0f0a530427496bd16ea07bcb7f85ff087259b4209873907bd17062bf82b3013e549c75e92410b811b467e8830d1f7d170604f87c10b6a125c22184ad086a10ec91084c1226a17045b696ab0da224b48fa8a9f07022a6c3c34e6b81a65a12690c3c30a9a16d403c81212dd532a62c9980295bb39a4af1469f8a9a1524759469385aa1a4a084c10923851a4e1d283a707421a4c3378387162e1a1c56e968f15e51a4e34f8ca90e6e1a4a654c3a1074e2c6a34fc3a707421a7ca6e8b1a8d3f0e9c1d0866f074a0f0c34f8683124a2c6a34fc69f16361a6458a469f96362c6458b8add0c1e16dc3c982b304961ab43678929161e5e2434f8b0c8cdf0e9c1d0839b0cde2c2a434c545013d19be16a866f077e0e9c1e1839b260a1d44595809f2a4d19be16a866f077e0e9c1d283a107860e6c1c382b3165a2b7c595868710d21f24690892d19522bd2690c2b315be1a1c43487c9271a45fc356899513261b3c36986010c32185c91096ff2fb600ac57a91fb068640f48448fc530dd21a6a2b979c8cdf1f3c1d3839b165d0a361d3839b132e0efc1d383a507420f0c14689912b86348468f88690cde49044ea4869a4822aca337c24b03f21acc337886923ea26d44d786992d3e269a690d4dd136a347e1c0898c851b0e9c1d282b31a3e0a344c34d1f87420e9c4c8428dab860a344d54d1d8a525192306c3fd0c1a5042337c3cb07a20e1c9784433809e4c2a1fbc4c31b6e14ec3aa804f0e660fdc7b38109086610e48668d3f02b6004470992f68867) (q (ReplayFast.packedGroup 6 0x15dc52a8e030b5a11840a481c91086209c9b98bb31f6127e64b58ad90b0a1134026804f120229f490684bb12ca26d490c98150ad10eeec0d83bb15125fec4da49d7880a2aca1ddc901303625ac1dd8a8b14da48343a3858712ce259448389a5009a013c2d696cf036e380c294854b070e05ec2308a8714561c940f0877128ca196411997f28777606c4b5807300e201d403b817d0776254c8b489b7241a267a1ddc9bb030e16b41dd854b28d205f44d7899b1a3e45b20bec04d009e05f24b5ca6912d6275c52c49ed8fd629824ebd7fb133925ae53587eb14c6253c4808a56929f1aa401097970ef6259451e87f913ca587c51380b304aa11f41fa9420924b1a1495249018a7610ca46dc05300a2235e35d967291a7519c9ce84e50a3a0ebe39c83ae819b03347f648918e7a53b42a7483996ca2d9c3078b608c971824388890b0c952096394872718891eb6a58934f1e3515c62c785710ade19cc38987c08ef31aac224849b09250b163cc942903120b14995902c8d33094cb3c86bf28521a5c16397ef03a209ca32dc5d50e41063e125818e8b97150462b85cb0d310d9e2a08c570b960d9c49245418a82196c61c470b85ca1d248bc45418a8231643858b97160a172c973470b8a8231642e5870b160a240488c8c2e8e17150462c8b05247630242e597e70b2e0e9c5fe838922551b3e1ce928e8a83172c4fc923507db02ccb758121023e0fb444584ad0a810dd60bd83748cdf10148924661a4be37dc98b92148b97172c3f18c568b971f6c62c865b1872309c90e85cb1835196ebfd8b048c2315349c745cb984e11344fc892d181202cc3ed93b118b22e5c0cd8585071a05a491f889b262915e628f870b0986601c9b44015884a178c00a840a8a1f0cb4287455f87022bda286c22f04661b3a084c1090a1a4ea2208c39d2d3904de3b1927d0426190436194c504ba104476d8ed7026e43ea2a8c44b0ad90f6e17e89d684431c1477e412b9fb204ac7e641a9a372045a095c12b1f9e06a47c09151033e00cc80585c7009e3efc0a480531fc601447e8805704423f742eb84dd1fe63fac11384f90cc108860298fe30b9600cc02b83d51bc6228440083db22ed06a60958fcf2016014c7f180511fa2013c7df8269017a088c06f81a91f6615442e5929b1fb906a60278fbf0292014c7f18057006a08840d48fdc8443014c7f1804f1f7e175c3d68ff28257013c7df80511fa204ac7ee82210aa23b9c7d9455180a63f8c0278fbf0326172c26e8fc1153e3faa110c12b1fba01447e88221006e013c7df814900a63f8c02b91511dce3ecc2e584dd0aa23faa095c0511fa208840278fbf0292014c7f18057083e04ac7c0915112d60f6e2338fee82570f6c7d9819300a63f8c20f804f1f8201447e88221006e04ac7eb8fbf2b72037c05e83bf1fb65eac8c48365132d0f6e0288fd1009e3b9c7df412b80a2013c7df86d107b615e42af812b1f65157e2bc83db00a2013c3688fd1044a3efc0a5855f03263f347e088391e8d172e20f84231fba13747f54579867a2a5c7e7855f04d20f422afcfcd07b6014402786d11f7e454496643db809e3efc0298fe309f23fac0288fd1044a052c02b855f1fd210847f78fcd0dae4ef47d984dd07b63f722afc04f1f7e014c7f184fd1fe213e42d18fea8abb214c2acc887069904aea01812a8a330bf424145159eaa2642287c325032d141e41d883111ce21042e0853089ff13d4b42446581ea59f2220c1572941105e186814928350f9e21c94ab0be2105a088c48f022109d602580390353107c934419182ae10c4934418b847e46ac398835c831309c48a0933f27b102f605e818921da055c84141898a7602f4841815521be0644817814f200a040c0a28ef9027e05c618c8321032d02f60c8902f035243b4841817120d2522c2d88189034602f41e74189832240bc0d490ed02e241a40af853b27e905c60c59083035243b40b8929d03123f520c5c1a921da06448178275210605c494e83e71fa905c687781a921da09d42d190f10ab6420c0c8902f03160f9c7ea808d2942123c42090e7107a524c079817087cf168c07480c7004a600c9fb418b835243b41f381898a76064481781a921da09d42d190f121de156c23281ad21c603a4220815f009e13fc09f802b004a062cb2292e703120f3c5948e9b17a259c46498cb31b1513fe0c8902f035243b413a815f22c22242232c15f1122458495e43e7a1de06a487682750b4643c42ad8169210606448178fd503760234a50848f1082439c41e884f0a164c0495e81710bc20c1c194831d0026431c8ec81fe84eb420c0d490ed21de064481790eb0b6203843378e150a123e644208843108e206445088d308ca13fc0d881af21c63f548d095712baa55dc13e828b005e0f4c87290c708be09d421383e7295612ac30890f289ff057c09e9429005a57548d04465a10643bc8758e15108220643378f9901c216c40c8902f28323d9a0d4c529032240bc84185af0b6a3db477787792106064481785290b5e3db40e08845111206a480289ef060e16d40ad81032d72564c6fd81af20d2438c7ea851912263e6414580ed218e0c7c86f966721e607ee2218f50835314a40c8902f03f6057484185af0b6a3db477796832d0a03dc0d442ed8986249a0fdc1fb21be00d42948191205e420c2d785b52cfa) (ReplayFast.packedGroup 6 0x25d439297c32e421824b7483fd20364cdc3b68f7d0a351efe93b896912121efc1b3872d14ee014c0278e1909864cb4271947315311efe93b868712d2246cb7482b328f1154e2a9801f003a008401189ec8aa70adc066857f06f249dc4b2921912ce23644b488c90d5e1d142a9921d089a1efc39d84bb080a532ca8385031ebe125421780f9029a035c25588d1119a20d440c812708b255c23dfc7e90f7e1fac1e447bf819a0adc1bc8553243a15fc93b87e912ce241c2d28053009e1fac5258a7509864cb42ca8523152a27d43b190732689154e3f585528d972a1c2c68a768aa72a142c889ac86f31fa406683790aa61f342cb89b486f31f6c03a80cd00ee01cc038837914fe19d62ca89b686f30adc569873f0fd62b1c34385b900e601c403a8077140a26dcbfd896b15165eac25d817b210a28ea15bc7eb0fd20adc52f95c306f229aa2a9c7e315b10de61bc87e314d10de6532873d06f2033223eca590b2226721bcd5c30afe014c0288a6313ca1aa434392612c3a259c1c08907144e589c50598210c0259941bc85fc856f03342d2857f00ea01dc15b847d0fb62aec35a87e30fd21fac5598aaf1556191c392873d18ca1a1c8ed896912ce2324483855314e627cc95c815315224c74b138a49142a313c27c8f1a8b9716444d545538afe163443a8a8288fb0334ae1847d093e1ad42bf805300a21f8c3f487eb159a0f242a98a190e921ecc4b4891b0b961804b3285fd06f228dc2ffcf3d06cd172e343971f2e220acca3c8a4c8aa70f24343805300a201d403b86412e2659cc4e986490cea4fac51b88230b95127e3f48ad288fb570c2bf805300a21fac23e97132ce6180433a849f158e1f8c9f58ad914761a1c2a9892b0ff2587c5024553ae3e5c44159924514a9127e3f587e300a2014cb3986a50ce619d43b2807500ee5c4c32486010c824fac63289691236127c51a8a390d0e5c442ff449f98ca2594449849f1582274440a89f4893f31944b4891b093e49446368a52893f31944b287f912ce241c4b4891b0e7a0c1c02187250d0e5194a5892d3062e053428684a1093e25c4ac5447d8fd6570c029805108fa1804b3296710bfa17ec3398553143e285c4df87e306f2286c50386871046276a2a9c5530fc607843898379146a28e43078997145e5c64515921d0bff494451145538b4a15fc563860f0fc60de45528553147511f63f587652b86014c028807500ee17fc32496652ce217f436587bf158e2a944ec87e30d0a11f456c88af14091efe0f087e308fb15fc1bc847c8d971c142d2857f143e285c50889bf18ca1f8c1bc8de70b6e240c4b48a071cea0f8c9be8a0e8bff1fac2d28053009e1f8c3df95c30afe014c02886cb0bfe4a1473486750d4a27744a3847d03c22b1c4ec8a0511aa2b624a3c9470b4229761cc89f982f65eaa4eec765143e286c50b94630f661a1c4b4891b2e22494450446cb8afe0de43658a1f1436285c50386b50d0e58741c089da8d97154c23e43798e2a0de4bb385a08aa71c4c039807100ea01dc0f08ad914fe08844db83f52e3229549708a8a88fb28ec51a8a390e4a507c1a189dc856f1fac3f480cd056e11f42d2855313d21f8c36549e980a6013c55d8a7f0f7f130c7d546cb8aa61aac2bf86cb0aae21d453e8a7713ce1684343921d2c3a28fc1c087bf145121d6029804f1c32130c9b48fab07c62abc5598903243a2a449968a488d97014c02786cb0b1a130c7d58a828d971aac2bf8a7d14ee279c53686870e7a31942c8961d12ce25941c0887f0ff228a40c389f88aa7570c2c98a7288fb29d42ca89ac856f13bc3ed82b7158e0f24906874712ce259443f87f90fc62b044fa8553149602cc52e847d07ea402a2a9c68f243a52c45428a3504aa061c4f48946856f1f6c2a98ad3241a25943fc89691236260435580cd0b4a29bc039805300a20134027807506ce606c56686872c3e28dcb13835d0d9621d48258fb920521b4c1fd82b690eb12848068874952f1f8c5664a6f80a6013402790531f7612248264553819a1f6c2a980cd0b4a15fc028804f14de28144b8920d12d2232448d939713c6126c62787790dee414c81483fb0a5a0ada537c0cd0b222a5c90692ab14dd2a5e039807100ea01dc4db4a6f804603342d284c500ee4e5c9d087e30b221d04277857f00a2013c906896912ca232448d87f913f205a40c3819314de288c24d87790dee40a48f18f8494df0b840f0961f22f2286c70289d493f3014c02895e30ce627a44cb81e12c3e2accb398a1a93d301449fc976723121c541c38e6927e628522a9c4ef0afe16842a98a8b13d248344b287f90fc62a24b0f920f1455154e25d844d0e821f8c2a98ad9140a1a1c4b597ab02d205eca838a3b070250ba4b5c39f07460e6450f89d9115e28ea2a9c44d0e8248342b6896712ca05a443f88932f560e1c1cf83a30732154c4ee81e113b5154e9f989bf1436205450340cd8fb603321ddc54720710336c0d83bb13f225ac066890100a6010c026804f14fe25e42c2921d0aa62a6c70185ad28fa11840a4852914ee1c9439e8c6512ce241c3b8876d0466180498e8a6f0c2649a2066d81b077625ac2268581019a48344b38965120e4864a83804d00a6013c54d81691c0616b40db84610a52152cac389af1e362632066d81b077627e44b5804d00a6013c2c08a9b019a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x167c33786938d26165c4d6469388fa167a337c053009a027c2c986d48b3f007c00e8021004629842cf86458a76027a2f9c05300a2013c8a6915d09f246722cfd19513390cee19d859f074e26b22cfc3ad013e16d22ceca75133e027c8ca447d80a6013436a43ad80a6013c2c99652867711f472a833b2b86014c4ce899f0cde26aa173c75d075a0b9a19dc33b0b3a29744d6459d8b3a0e1c19d95c300a2013403a80770b3e191c52e89ab0d8a26ba2cfc3870ea20b9c52e95c3135626744c881f903b116761c3833b0f7e17cc55c8da28677570c029804d00ea01dc32287cd0eca191c19d89d1139e1824095914d22ae12244e2433b80ea570c03b87cd0eca191c3498725009a0cec365812b0516076219dc3872b8600840278aab146a1acc1c48a17135a3d542ce833b19f2167c4fa8a8505ba15fc53a8a630702063a3e6c645070e1f344c387d313a51f363e68387071211f436389ae8f9b0e1c51b93bf0b2e265a349c6930f9e29a2365d5c30d96182452f46cb870e014402689348d8b182449a4693ab8601d403b86c5147228d43e4869329ba28da362c6452b86013c03a86c50f9e27545668389007e286a362c6c530362b02362d5c30d8a01d403b86938eca191c34946c5b0362aca349c053009a18244ae812a8c8b0e1c2f986c50f2e2ae412886808c1b0e344ce8a5d144d08061c682008bc701340958053009e178a007c00f019a5e122f1d36f20a112368938489224912164d586930d8d11f62cb85b084030adc51c400f819a003c2bf85b080bf0a34374400f801e01cc038807500ee017c4db80cd0d7a5b0a02fc05f1462017c0078a6b074603340ec8053102e0e7cc4641d9809a04ac029805121a6122486b405f801e0334039807100ea01dc02f89b705aa40fc1e8405f819a01d403b95c3051a5342007c0cd2c5a1b2c066804d02560e1c028804f00ea01dc23e923f12d2259c4b29281120e003c3e688cd00be2a740ec848920ae435c1868a1b11b619144a38ab283b3014c028804f03b2614c50d88db1565017e39e89090d6a1e3c066804d02560e1c0298051009e01d403b85e300be1804322946511b61aec7118485091210b47ae90d303b2089450889730d160802242c05300a2013c8a1905721ae13e440d405f8d6a1e3c026812b00a601447bf97d900be2a442db868b1de208048a190d7091a248414496b7139d0806026812b00a60144021804f01ae1224242905121a60764490814b051208022f1d281019a0134095805300a2010c027807500ee178430693370c8a46740a5894712fa23542f1914301ae46cc401881310b20334026812b00a6450c06b805121a61bac7a989f104d22adc7d245e38912178c86b48d591aa50424a3c60530a623562449156919b0334365800f0f9a0e1c91f89650ff225a44848acd15324be44668aaf0d2e2352466c05300a25f6430096b305ee0d9a3e6c387247e259c48386b5009a04ac02987190f9a233455786bb2d85233603a80770bc21914c1147cd8e7a233439287cd25a523360298051153a4b449a286012fb22aca007c387247e25a494086cb019a003c5668947119a1ca44fe4947870e0334a6b8ab30c1a1a4419e93371306014c066804d0256010c027925f13aa02dc9b3906f24d1003e06694d70d96003c55789ab14ba0e7c3e481e11429003e3488387247e25a494086cb019a01340958053001e235438c925f13a626bc1df839f0dd64f0450c48d58d96033446a925f13a523561c3923f12d24a0499b833d13021d1402980cd009a04ac021804f016e4d9c837926924ce0ff478f48cd8d6a0134095805325a61c643e6c60130451efe52e8986801f0e1c91f8967120e0334007860130b11c66880848921fd003e06687250e8a01340958051009e1dbca08833d09120b54007447d809a04ac1c38a6514d20ec44b4896712ca242448387f90e32296ca6b8a5f08fa48b483a89c5050a0b5405e447da9ae297c300940f00a60144300916314d2494451e920308f91c6639e805300a24be438c86010c0a5f6452f47198e4a1dbcb5982f713c91b2e0668cd885cf0b9c98146c793220d5c28a460b87020d9a2a9ca2b141e586c4e4437980a20134bc142b7856e0e644da42b793f226d20a6ca8b14560e344e440cd829a03343f187eb158103360a680cd056e0de43f4857f0b4a2a5c3f1860924ee259c4838969250201440278a6913fa5ffc394982114fa507c50d833d297a1d8c38f8dc6829b033415b83790fd2154c363814d0c1650d4532460b8afe49dc4b3890712d24a0435787450f1e1c94bff97210c1250ac79182f313c905362bf87e9029a1a1c93b8967120e25a448d92810b4a010c026804f0c161c94bff97c32e421824b74897707fe406c99b8719062d182e3f4857f24ee25a49408a65150e2934c1793811531053693b896711b225a494086af0e8a010c25d894f089a1cec20297ff2996182c7af85031302053468346c7819a0adc1bc87e90aa616942bf86c7099e1efa363c075056e178406683790fd201dc2a986c90c8e1a1c2bf927712ce241c4b4891b25021d142d28043009a013c36587252f865c8430496e920361db418b82b31efa1f34211858d14ae25e42448f330d8d1f36021804d12f629641fe8f3309123f2a3dfc68724ee259c483896912364a043a28043009a013c3df8a4d147a) (ReplayFast.packedGroup 6 0x2974bad8a35073e078450b42ef80ee003c03884b708b60b9c029804f05de168c9ab847d016647044bf42ef80ee003c03884b708b6076402790ad20ba052405982ee8087007c173874703b2003c24b8053009a013c354868724c225a448d86d30d9a08c41dd812b01aa10cc4e2896f0086168cc25905d22965a040a48e59108d010e17380530086013c9ab847d24d20fec90f447d8292055c82c4433809a04ac17381d9001e014c028804f23220a1486d90d30b4613e486c43bb803e1a1c354800f092e0764173874724c225a448d86cd0fd20eec53286090866297a1ddc7e9001e169c00f86870d52125c0ec82e70e8e49844b4891b0da60acc94083bb086611f4557961d0f2a4ae223ec2e703b2014c026840523e20a147f04433801e007c34386a9092e0764173874724c225a448d86cd0c021b4c159805300a25dcc2fd43bb8fd2003c00f86870d52125c0ec82e70e8e49844b4891b0d9a18044e9860f263a272a173c2af05ce267a1b7d3b1096d0b9e00782e70b4e490415782e7001e169c53e836f2fbe271a1b7c2af14ba28a40ec801f009a013c1c6836f02d206d41cf8a0d0e9228b44b2889327c2279a1b7c2af14ba28a4125801f071a0b9c2c88a6d14ae11340ec889b06de0e044f342e7855e297451481d9003e0b9cb678169073e0e8c506870b138d0766157801f0afe07642c182e7133e05a40bd96cf14520e7c1d18a0d2c36271a0ecc57f003e013402781d9134a29740db96cf02d20e7c1d1855283b30abc0ec43adac3e26321bcc6851ca10abe15789008677007c1c3838d06f2261a157c595055d0cde50d8a3903c22b32157c57f001e0abc2d1858d248226744d289b500a6013c70c801f001e125c90e899b095e26b43438e0b26d24cb44c6887507c6269c3968f1685cf01340279294855f16a42d38432849f014c027915b1b4e452a0ecc01f0afe05f42ba41d580a6151440b803f14f901d62788d1a80e7094416386bf262100fe4eb8a68803f075401f801f001e169c039807100ea01dc0ec8a8b02fa26da0ecc03f001e12bc535801f0b52169c24b81d90eca127a0ecca0500a6013c28f8a7f0b021134563807300a201d45698db315761f8c56c81d906ba59cc698886d070228ea0eccad3140a014c027851f14fe014403a807703b20d0c50f87612e260cdc324871f22dd0766029804f07750756007807100ee12dc3f5801e807f1f6c00fc03f003d0346867830d21ed00fe0689199009e570c03a803f075a33b40298051133a26ac4c88987133e07e497a40d180e601d4068976905aa0d741e840d1801e01c403b84b701a20a3403980750166066c1e5835d00e601dc17397e719f2163c0ea40d180ee003c03884b700e601d4059914107a2212c1ae401d80a6014400e401f803e003c039807100a60134027807500ee04ac19d80d10b46456482c9145214e052406981c1136e210c2c88595253222845358a8b14fe15dc1fd840114aa58341f2897f08ee44da068c33b001e01cc038804d009e01d403b98030b5e29fc2a589b715a605f40db817b0e4a1d045458169147612ec2b38a55095e2b1c53586870b023d8c502401f801e03442578a55067614a4039807100ea01dc2d7824f14fe007c2bb81d91515093e039807100ea01dc33a40d18a52003c02780d10dde093a068c04d025601c4029804f00ee034c06893571f1e29fc70c936908ee12da127c00f092e2b1c19d8a050e5a093c56982af0d0e14a44c2807300a60144021804f00ea11f43a0935724d218641a493830ede0d744a5891b0d9a1a943539673157511f60078497158e0cec502872d049e2b4c1578529130a010c03a807713d2146c2f0860900d2191c85742af809a04ac294805300a2013c295842313d2434c828871b270e192a127c529001e0cec026812b00a6013c705824f14fe2a2c00f93570aee055c06981c9055e210c94c960d016625fa19dd24115b10abe0388077096d093e03b807300ea01c40ecd7fb136d03363998780811f2a0c2028a58803f014c027905a803b188cbec40198b2205f2007c33b001e0064563801f003a008401189ad14c21ad40474019849e033419d847d0afe0134095807300e2014c03a80770d5607642f1808f136e0064246828b061e261c4c886c70a2a19044d7833d135626343948609283d0066039807500e201dc19d86ab011e26dc06685e303b211f42bf804d0256014c1c3923f12d2246c157871902960c349c389910dee0e741ca899b130e4d9c9cb80b3016e291c8e080191f110abe06685e303b201340958053077e4d9c05e814904460a14350408f819a178c0ec833b08fa15fc026812b00a629749b386d7029206fc420881910620abc246839f074616741868719077e02f41429649017227644e0808f127d16760a481bf108220c4ac392cd024e287c50389bf0e8e03ec8bc42af861e0abcad0424f819a0cec23e857f009a04ac0298051009e29ac4ce86a914ba289c2ce97ab02d2093c5058f5513ca0cf41ab8a650e52507c30086092e26297a127c38b127e4124849824f02924d022ceca5d144e0e7c1d18a0b138a078453294dd14d21a1c45789e488fb01c4029801d009a013c36a8a6b133a297451396cf1e960e7c1d181691c1d0cee00780cd2b8601d403b833b0c8e167c33791950d2611f42c989af0b3a26ac30485f28cdf)) (q (ReplayFast.packedGroup 6 0x137478c87bf1d9607fc42f884f114221042e083e88f7f0c9c197819682e3375c0b8406b9bae3a1c0a7815702aa05247198f251df639340b88e87029239340a78e330206055c792806b0b7616e42db93992a3e13bc26e8f1d2b2e3c623dcc6a91cf51cdebbd809f0e6d0fde1fb924c8dcf1cfc34486090dce242cb884795a41239f23c2c8111c291dee93481570292498a3adc6a729bd1cde3ed91948e3312bc3c28e8911e51c4625798368ddf0a3c6e546ed8fe6556236acd17275234fca3345418e5a1c942a046c58a920142058c0b100a11a863508b890e521b145d686d50fb61fac3f18bbb17721bb45d7858325961bbc5d446edaff62b7a36ac6d50dda164456f470b82420662376cbaf15be1b145d6859717562eec35a924117721dec37646d58d8a2eb436a870b175e16045d5470b8daa1b145d693250ce62eac2c38bbb22d62b7a36ad24117721b5456f46ef976a1a8439486c5175a1d04bcc815312ce2ec4483859c8dab5fec5d786d50ddb003c5d446d58d8a2eb497086a08d8b1b545dd86c50f9e2ee236ac6c517721f7c030c6a1176a1cf43628bb90daa25a44b38909120e130c39b981f00c22ec236acbab0d421cf4c008baf02ea2b7a362cadf0d8a05d45d746c58d8a1b545d4921d17551b5629d86c50daa2b7c2ca85ad092e1a8439e8bb50d0e4cb45d88bab0c1e1f84c0046c5977614ec2c984c32ea60fe435086d5176a1c943ed864b19f21f245ce86c50e351b564de8bbb0fd61b1c5d78bab243a14ec7478ba88d971facc0146c78fd61634c0146c586862e22350cbb70d422b7c5db8bab0d8a5fec5d746c58d8a2eec90e8ba90fd2003a362c7512fea2b7a350d4dd17711a7e25d858321d11a4e57a81e115e519d625d8f08840b07a478096a5040a45ca15ac49728f1081e10397ee83e71d141c6927512d2246c940868710461c9430481e10e225ca4b7488911c8207cc15a8423154d146e3ec985688fb18ac35d847d00f6146a315c6bb096618aa337c5930eb6007a325c5933051191e0db947481b73e5c84080db1f19190e0af83368c1b1fac166946d0dd63c143e145fb8d6e61022f9c54b0ea6178e0c68d148b970fbc018456585ca0daa1f6c24b0ac9003e00783ec826f003c09b459f801e1a7a2cec00f222115d6007892c8187003c0614567801e222a2a9c00f1ad1150e0078f568a3f003c2a14415801e105228dc00f1ec914560078ec089e3003ca00449f801e509a242c00f0c8511f60078bca88b3003c9f34453801e5eba219c00f25d90eee00793de8773003c22942ad801e0ab21d9c00f21e90ec600792f6875b003c1d942f1801e0bc201dc00f00750dbe0078aa8831b003c0c6433b801e389a19bc00f0f710bbe0078b2885cf003c71b42cb801e383215bc00f1d0101060078040855f003c3764261801e2e4a127c00f1dad08060078ed483b3003c76741d5801e3b320dbc00f1d910606007826082fb003c0c0414d801e3afa095c00f242d03ee00782ca811f003c75e4085801e3ae203bc00f1d6d01ce0078eb280e3003c7584053801e46f2018c00f006101460078084809f003c6f7404d8a523c6a021c6891d0500fea7c959480471aac40f401f87365dba00ec6bd0d010066300929e801f0074039800f003e26b400c8a84801f003c364801d00e201dc1b7401f803a01440268023003d008635483b8803f00fc010801f05ce1d1cc0d81d9136a265c93089650ff20eb201fc021003a0b9c00f8a5d24aa05a42b6844d1339008600e804d0042297490a89ac80430074028804d0042008e1d182c3054d008617384bb003e1d1cc0d800f136a26b44cb84af067626744cd85770e050076c0d801f003a27545e682b7303600845608077001e01c425b82e714d2007c10096e312ca48644b388d912d228e412589b51192606c534801f05ce1d1c0ec878f001e125c026804f2e0a2a2422684bb2a0e1244bb68169007e2a740db81b50b4e0e7c8e9833680430b9cc0d8a69003e0804b718969119207640078497095e294c224849103aa00fc4da88db14ba0cda00ec0fb001e010c257801f05ce1d1c0ec801d138a267451e86b70c1a16443dd935514b100760078043095e007c173874703b200744cd89c314ba288c5168965112620544f1401d801e03ec2d18043095e0b9c00f80530042008c09596e3011e236c00e93652a420882095c0fb00860abc00f87b1025616844c3833b071e265c9fc89908257007c3d88a5d0b2248740a6408f8892007c35a82e703b2003c24b896912ca232490c8491256210142e5808e81f7003c02184af05ce076400f849700a603ec40b812b070e05f44e289c3139e1ad4b718449080a53220bec053102e003c257801f05ce1d1c0ec86b70f7625a44b288c92432093c0be899b1492443c22c8a0882fb0b9c0ec800f092e11249588491080a023c0be89aa849f0b9c0ec899d147a05f49588a588257014c40b96cf05ce007c242899c81f7010c3f581d900a2013407d83872d9e04ac86d828b130d03ee0078043095e1fac00f82e703b203ec5328a4d2dc6259490c92b1135e05f454340fb803e0b9c3a381d90f1e014c028804d009e1c941d8812b049e42b482e90db22963ddc4b380d32d0214a427d890710821dc449c8831061a03ec7424043801e01c403b84b700860bbc2d387e9079226b400f8071009e) (q (ReplayFast.packedGroup 6 0x7f442788610fee207400080b8812b087c03f807b1d0e10ec01e8ee3000e16f42dd91ef027634fc732802501e638cc04a80351df60dbc74d8f2d1d9610c402480c702e6384404687ec812b38cc01285b90b6e0254796824103f63ad476582fb28aa09f414280c51c2102567198e65066624544139650807b3a1c01e8007012a4e64719806b026a116c23b8ded01b2117209ac03d01de3cc43708876825708ac0f194312c95025601e81351df610ec04a812b1e490256077815f0c860534811821f047a3cb476580951d6904d61218202825700f421d80a709de04ac09e8431026a3cb209ec06b0a6104d6719803d1bae16f42db84231e3a04d4a1c8eb4826b0f64a3d95a508e2387a095c529007a10ec05384ef00d6239446e88e110b223d445a884506663cb42e08e33007a16ec2dc812b0816019406c8f1d03c637b41ec92711d69029e27780ef00d6056c229814d00a2408c77d8f2d043e08f47658eb5012a3c943b58431115a0cca01ec0a7007a13bc7438f211e4a10b4070812b9e4a045e743806b28ed045604982ba807b3a1c79080e1000e01ac2de85bb273238cc01a803d1c22011408a80f3020e3994046977c822b00f47088045000e4e6471980351d0e3c840538f25085a03843e78efb00d64abc0358dd72c9e2014796822b044a3ad42278eca807b001c9cc8e331d0e3c840538f25085a03843e78efb022a050c01e80e6822b00d4003802b234e3b2c0248225225d039eabb8f1c814f3a1c3e78efb1e42001c03585bd0b76057c21e80a71e5a09149af812b1c2203ac0228ded00660224073813f273203cc3768e3281cf16ec27785090a163ca478e8fc72936579a053c15f01c2001c03585bd0b7608cc21780a71d6a08f40288fb501d638446f680450066174c04481710fda03cc09f40a78466001c01b817126ee4e647328e3305b6078a04ac0370b7216dc3df8171026a22f201ecf251e4203840d784ff1e51001e035803d1d9602540ae831d1e2a029c78c8007043e089c1118f2d1dc604ac07380eb1d0e38446f6828b19e9001e08a8e33006a029c78c8095007a3b2c02480071e4a0c1c03585bd0b7207fc4328117047e04f477182031e4210b440180e11d0d080e21d80ef154504f604a8117047e0c1c2de85b9007a3b2c0ff884f108204547198035014e3c6402480071e4a01acafb8f2108762a8c74380ed230637b208bc3070b7a16e401e8ecb03fe217c42985b71ea63ad208ac0a71e32025419083191bae1362053c095063a3c540ae803d1d96001c79283070b7a16ec2dc85b70852029c7198103022a089c1118f2d1dc60fa445888a910ca22d4101828b1c224d7c21c8f1d081613d42778f29035e04f2053c0071e4a10a404a831d1e2a00f4765830700d616f42dc8237116222cc432882f03fe080c111827d05163b8c70880e71c6a1f0a04ac03d1d96001c79283070b7a16e477d822503fe217c45080a7012a3c62053cefb007a3b2c11283070b7a16e40ff885f10a608ec71981e31d6a001c792886711fe0ccc7968827253201acafd802f2b4a116c05981171bda003405341e38b7a16dc17d81e28477001c7928efb060e16f42dc803d1d9608940ff886711fe0ccc796884f1082056c08a8f191d0e01ac10e81c91dc6033c122812a822b0c1c2de85b9007a3b2c0ff885f1142001c79280958b7616dc787403d800e3c946eb85bb0b7216dc18f8327065e3bec01e815b09b23c6421483e9116222a445088f5116a210c1998f2d012a175439084c31cae045478e840b09ea3ca40d78e870882384204ac0071e4a0c7c77d85b70b760c9c1978dd7007a136478c842907d222c447a83331e5a2284421815b00d63ad41158e87012a033c0df409584763a440fd8f1d1e42012c6f0403d863e3bec1978327000e3c941838e33007a221c48a80951e320ccc79684991bca3ad2199c5b90b6e1dac11984310c39025600383e309c900f67198efb1bae16dc4138853007a3ad40e891c90e721c840388e331e4a59447328095033d08de2dd85b707d105c62858f1d009601ac3df84252bfd054607080df1e423b8c085c237066d001e0b88e33060e375c2de85b91d0e001c26d84d51c263bec085815105f63ad419981ff0f9a3b2c24c8f2c8667213cbdc40079d0e05c471983070b7a16e42db8f19000e0c7c3ec8ecb0fa607fc42f8827114259f46f180f329263c72003cf19000e3a1c0b88e33060e16f42dc85b71df6042c27587050e1a1ce42828ecb066607fc42f8827114256bc6f18e651e3a142c9d94505860e47249638eb489d73c64003817109d5042e6eb8225046608ac7658f2d1d6a0c9c197865a800f3a1c0af806b0b7616dc085850527ee1f6477d8007043e01b411783e91dc6228419b88431c2a3c82003c50502164fdc2638e8702e238cc01a806b0b7616dc3f083e9114222cc41795af2cfa399400381a11002034c70847e1884e107c79095ed1e391f6674381711c660c1c2de85bb0b7216dc18e831f1e2a3b2c3e981ff10be218441388a1103a56bcb3e83e91cca003403381a12b4238423e9c2231dc61f3e1e28f308f9b0c1c6eb85bd0b72136c26a8e131df608cc0ff8ecb064e0cbc39047c3a88239923dfc5bb0b7213bc2858f1d084a102a0b8c1710f863a1a0b8c1711df6375c11287bf1d951f0e183806b1bae16f42dd85b90b6e) (ReplayFast.packedGroup 6 0x54b400d9562808b0124708806f1c66000472680f51d0e384479080051e3201ac70a8841116a20c4a9684ef01ce1084022406f9d0e3c8403581931bda3c9c3c2960e80933c840008e4d1cca03e40378e11011a0122037ce87000239347328f2101c2001478c806f011637b495b9587003713bc0738f211d0e01ac18380e1000a3c640178f25087a000472680471c9e087c00d8fd31dc655140b2829b052e409a037c0011c9a03e402385bd0b761fbc4218e870002393479080e12d0101b6000957d1c9900be0178e868093035c0028f1900023934023806b0b7a16ec3f780491066122409492ad1e3901262de85bb1b85001e0028f190002001c726402f9e42038421680051e3200040178e4c807b16ec2dc84f9081500beb42800789de13e40734005800e3c942db85bb000a3c3a003ce87000239340038e3301ea00142dd85b72d06019c1f44007800a16ec2db80071e5a10ac1f44007800a16ec2db83e900da019c213841f1e423c74743844500d6001c70880e9009200f2003c163029a3b8c22280011c9a001c1738f511df64e1c76540078b7a16e40768ded000e3b2c142882103f9001e0768ded0002393403585f12be24c0401784ef2be652ac183827d1fce04b2002c8b111522284432881910863a1c002841d00da019c21484270856107c7928f211e5a3c740038ee322be38cc01e80e901da38446f682bd04fa0a1476595f1005e52aa01ec0011c9a16f42dc816305ce3d4477d8d6f1d95001e002842b1e5a109c79084291e4a22cc41780011c9a01ac0a68163289a38ca002ce87115220c40008e4d000a3c9401e8e3302c601bc06f80e102a2001c7718f211d96399428a84171df501be74388a110860004b408e4c808b16ec2dc8489081100f6459882f00023934035944c803708bc1188efb2bea3cb2002ce87116620bc0008e4d000a1194719400781b2064c6f64005807222a44598e87000a399474388a11086000472681931cfe37b2002c83100023934023806b0b7a16ec7a380f91dda13bc27c81270fda3ca478e8307010e02340458e111bda0394a1480c903663c542748ecb052e46ec7718f2d01be08c40374001800a001c73281a11c22000478c801b1e4a10a4743806b046e228442194a0800f000478c801b1e4a10a474380071c6608dca3095ae800f000478c801b1e4a10a400385bb0b7216dc9cc84ef007a565c78e403d800e4e64743803d01be03847718f21086a029a01ec007273213bc0008f1900363c9421481168037057c003801b273238cc09f80f300023c64022806b0b6e06a200dc0011e3216e427785090a163ca478e841f12ae229c47d801b1cca00f42c4855b1e4d00f678e84871e4216a4798401b80023c6420f85b912ae229c0028e8700d60684b178e10800b3a1c0038d3f000a3c94ac28198800b001c69f8e3300023c640358429046e228445988df105e14c4ad784ef246e3992000c03d1dc601ac7438001108e0872000c00500023c8400385bb1176006c9d48df309de142c79495e71e39006e45d8007000a34fc7198e87006a0004790803d1dc601ac2dd85b91e4a10b405c8f1d0036102c77d84ef29f902e60008108800b00f477180011e42038c03580050342068c0d28e871c223c547948287254e3b42002c03d1dc6000479080e300d639940028f29035e06c47438e111e2a4a9c72e400581723c74000800502133c9401e8e871e4210b477180e300d6071c42288e1255a14c205cc0011e420014792842d00d616ecb34400581723994002809481730004790803d1dc6001c2dd948b020e2df49bb81a11e52547c78a84ef1c223c7414395e729362a82002c0351d0e10f40af803d1dc6000479080e300d602e4002808d011638446f68fd3043e49a42108de91e3902e607b8e87006a0004790800700d616f42dd8e1510821fb40258045a57a3c72000ce8700023c940038dd7008a136c084404580023c94022809589ba38ca022c0451e3a00f477180df00023c9403581c11086209c42088b502be001c2dd85b92d0656bc0798e65027e522c0d084ef1e523844247840c808b0004792850b1c71000621d803d1dc6001c0358e8701be025402280011a7e38cc05c815d1df608bc09d847700363c7409595ab1d6a10c49f78f2c803708bc06f804b0846006c8b284ef1056050c079967c827710ec04a80450002001c09acd3f033d006e2dd85b90846006a05cc0071a7e01448f780ed0329011601a80331c6637b40ad80ed00a100060008f2d086200f47718231012a3a1c06f843b02763c741ec95ed026201440748e11008a0642000ce87007a3b8c0038dd70172000476580c71e3a04d409d822f04523bec75a815d03a2512c2f78e211c7504d601b81351ede3ad209dc04b01be001c03585bb0b7245943fb8847116a102c277939922be38ca09ac03700663ad49388dec818f0f64a3d8475018d00061118000817300f47718e8701be001c0358dd700da108c78e83d928f611d40638ecb009202e2063d5f30be2075c9898680817316f42dc80c6812b00f47718e8701be01ac2de85b900f601fc10f809501723cb40fd8ecb038e210442780c783fa0a0c1428f15035a384205cc21f01be01ac21880011d9608e477d833311724aba000c0df00d616f42dc80011c2206b478a828303fa012643181c6800301242de85b9050a)))) (q (q (ReplayFast.packedGroup 6 0x1f9c1ad92c481eb03d4772413b93d6481a095c79311e100561138014822f048c2a3410b8fd6154a045c73901150166041805882131ca417f41078fd611f2079c6bd0a35039e261852081c30bac01581070669034647c82f4818f1fa424240bb898e0f8205cc79123d502b616a827a81531e6415640a78da23f5a04acb1b15e60e04585408b87e61164b64406f961201b65988381170d01ae0a683370f11016e1838f4f1dbd016639c83f32bd61772022c7051db900f60598566806b14ec2bc402d8d92129a008c0d72ae1002e0059047005a402407a8147211e00448e2402d805a002c823908f0292004488f80351f3a00f426e85a3221a577488b403da23e423c008800b208e052488d85b5007a595c83692b72e4a13bc27c8467222655dc886403d8016411c84781491fb20224a994035a11e004400590470292447c01a91170b6a137429d910d08be00f41e983d51e8900f621383e51142574a01ad08f0022002c823803d256e00d201ec02d0b46446c076800b208e13bc27c91132aee10d48868039085200d484780110016411c0a480470a2249a4ac38845043e23840298539068a43da01ac19320d900b684780110016411c8908149038221044218831253200d427784fd222600b4ac3812720da00340c9911f0b623e74add8e39221900b6016803509de4484005904709fa444c022908f029200440e0884302c6011c01e9269043e33ec26e910d223e16c4ae080ed1f39011601c910d1c7216c201ec3070016411c26e910d0856448c8dd95f501a100d60059047211e052400881c110864a644208831005a4adca96906d001a064c88f8f9d2b761374886402d801650f488d908f0016411c0a48507174a3d1c006906d03263e7473f80d92c75002e01e802d211e002c9cc9377201202a4836400ba11e004401a832f0642433c87b822502aa070c005900909ba443413a8ddb222500d6847802d002200d40e080590016402455896b88017210c4138841103200b4005908f2d0656bc006906d0176011202cd08f005a004401a81c11086209c42088191e6a0c7c18c831d219e442c0cb90092d0656bc006906d2b420116ae68fd8806b423c79a8155029e43dc8048319032d004606c80451f39002e0059121002200d401e850b00b2444c2478fd90342066202cc01100b200d400591210a16444c2478fd928523e840ce4059806a002c89091170b66121c2859112806b002c2d78011006a56640cc4035a11e0044804814f0016448401a81a30342442c7ec80d30916123c88b9113086a1064a508841103216bc9bb9683001a067cad080ed219e082c8da4035a11e0044804906d01ee00d4008900920da03dc84784d1222d00d601a9682802300f426f84d71e6a14ec9cc8e1300220f2a01ec00b0b5d00d679a80df01b2034c8708f9d1fb2016caa2847308f20a4a016c00b300500a603380630a61002e036908f1e6a01bc889800b1132504c836910b0052022c7ec802d029e3634804402d92260a2c867831f257900a6847806d001622648369413221601ac88d81570382210440c80291fb202344898e5d2b4209f487090cf04860c7ca7f9228805306bca148f10801701bc889806d211e01ac87b8155005a446c01e8095035e55dc01494292d72443488b8f9d006a0164005409580de444c016911b007a423c87b815500da01ac02b8fd9006a056ca6c93992b26442c183906d0382244c422827d05162224867966707ce448a016c06f222601b40af95d5005a37ec1e5408b886e06bca27958c80df01bca45906d0116402407b908f00d65a0a045d48b20da057c0368f3529b222dc8858fd91b1a023484790f702aa4a7430383df09120a2c87091170216433a037c06d211e01ac88d815700de056cb5c94d92732564c0d7910b060e41b40e08fd910822114489881911120a1c145960321c2433c88b831f029a43dcb33912280df446c211908f009601b40359009006a2264714906c806b402488d908f006a055c93490f7211e055c0e4829f0c3d01b6847806b09de142488d85171cf2444a035c0d901a63e74b008fd8807b10b401e943f222d016e04980e5019201ac34b84a72226016c05e826f216e08a4072887708fe01bc886406b84a209f402d80bd01ca3cd4139806b221a01b4891836d0462129c23f911300df446c84780df02ae09d2036c05b017a110c1208fd3211e051406f80ad038243dc421816102ba209c8048465208d01ae21d887706da36642eb95b680b7039413490b72a8a17b413e82c7052e448c43b84a7219e443488981cd0093597ca199488808b037c06990e118963f6201ec4230852444c1ec910c805f1b2443b401b8b7616e42118408800f11dc4e640058986234a000c0011c9a00bc71980f5000a3c940038ba510660004726802f1eea38ca002c03d000a3c6400d80011c9a168c79484fd28a63c7201ec02f00da38ca017c0051e32137479280070036001478c80011c9a01ac6eb85b9007a37b474380d9005e5a1496681c11e3a10c41838841108a3e7c1ec8f2d018e213c470845b2b4a3b2c2978eb51f2a1d9480a8efa807b001c0008e4d0326399474392b700ce08b2017c42300b600f200dc0051e3200bc792801b006a025200dc01b000a3c64017963f1e49006e7908e870092001478c8045032638cc0008e4d01ea01ac70a88411062) (q (ReplayFast.packedGroup 6 0x61146e940d58b1a05d4a748117019e1fac06a41178b1a00d206dc58d01b600d206ed4bb09361f2a06dc6c902ea03562c694e729d256143d591ee819f56142d740c981aa4cea04dc7631bfd024e1708729127102460bc96fa80ef1ab4c184067889a10142c08f2b2a0d00fe343803e80c7045c81b903909ea40ca02ec445088616b202ac055233e10cc31a91c880ab188c8e4402980520a7a024c163011d00a606d80cf005202ac024908101aa03247e4404980aa036c13480b3013642ac033806506ee16bc85183c5210e0a9c02e402981b602cc014907b013642ac03180651d4e423403b81931ffa024402490808123024c04880da8127036c03b81931ffa02cc02a80670126420406a8fc9094e068484b847f203a20fc851409381b601dc0c98ffd211a02cc014907b013642ac03180651d4e0126134829920ee396c02482fd286e079a03bc02920f6024c03b8297052a06ea03bc09301b602cc02a802920f6033c84080d51f920a840dc84b701060fac03b947e8127036c161908101230354a148fc880bb1dacad3405580aa0b6c84080d51f92036c364802920f60194067954504fa0a848469091057221cc4388829113a0e0c1b290612cd6064c80e84831ff9015616d908101aa3f2406d8ea70d9200a483d80a1013642ac02e805500ce0194067809303ba08d48e481d12a8a171c13e82a10546464c8469091088e0ae4439886f1172217430d86210bc21ca49898219212e0c1c1c9839124ee0d8c1b2836112d22594830809121d2073cb3583d70fda03f480e409385b6420406a8fc901b600a483d809b019e41dc15380931d360ab48464093887655142ee82a12d3901262e385c926da4252014c0dd0136036c0148fc901aa42041349077039a42ac067815d21220a2c04984350876425c024909482bb00a47e480d523ca420206ec0291f92035484080dd0516479484840dd80523f2406a908101b609a404d90ab20ee397c42f885301ba597c84a40dd81ba00a47e480d505b6420206ec0db019e248a049c30902ba421c1218050805300a404d933101b6024cb2280dd0d7e129c05980da81bb036c049809b00524cc4b2285e126263a9c6888d99094d00a606d954501ba421c06d802921020a6c8488269061241dc1538e66805309f406e90870052036c0f782b304a20aa4a1481a7035a418480e830d01f25054b978e8481bb036c625802903de037412882a9078242b206ed54501b500a6856939b01b6551414e9081054a4244361827d0d4a026c855806300ca033c7528ea10fd21f8c06e8263210e423417887670ed20bd4a0a886710c2239c451839307221ecc1b2836112ce418449c966b203a13cc01442f581b6551415282f521210bc684690911b920bc417ac30702ba0d72178c60b0751098e3b5830924260d3a06ed39b013642ac03180652972421c3b58309069e4994b2640dba15a3e3406e909d1426036c04d90ab00c6019c0328ea727360f141e1908d210e42443b595a72c9a0bdc4729077111a098c135834f0cce0c1c1848be885b71b8485642a7a0ee421c17b908c82bb0c3c184901d02ba421a04dc29f00c6019404d8a131f923e3406a9081029a09a483b908d055a0a9c84398490b5e0f0c3f490912cde171c0f3885310ae221c415834d2c960c2c7fe815b20390a9e04d8fc901aa0a9c840409b8136036c16d954480ef01dc33c42db8136036c059809b01b63a9c14f844313521b6c2d7854d13bd026e161829f1d4e0bc4351957905b6033c064809b004e23dcafd950c85e317b414f42db816617b214fc29f0586166a14fd09d01ba3e34aa2829e855b0bf417b8ffd02c2421a153c3c521590a7e230909d01ae3f22149c1590a69053e0a792a2850742d4860876b218909ee29e84c32fc909be0f18c8904de327c58a85950d95078e1378c9f0fbe2c5413d8591192212ec2cb8ca50e8e09bc64f8c7d0afe328c3f581e318e215dc9c9870319420e1c1788cd883c709bc64f87eb162a09ec2cb8ca518fa1ad42c88c91095e1a5474781e30a523d7c202859f193a37c438c427b962a09ecbfd8c9084f709bc64f87eb0b5e09ec2a58ca084f72c541378c9f1d2a32942c187eb04f6328c97097d718e109ee13787df193d09be1378ca50fb62c542cb977b04eb027c2d7426fb03609d46318bfb1946587c4a99169162a09bc64897971912165413d97b5194109ee651827518c62c545fd961f12a645a41378c910e7a600463e426f82ea09ba13ad20f162909be644920d18f909162a592ce84772c5c3078b1484731d4c9e342378a761634b548035000a34fc20a85ac841b0e1c10642318fca071c3c4422792124d7210fc66525a90876a1482a68313094413b86690311082e2bb8e2a83fb07f461e4203a40225943fc820b1c7e2e0c1018b6684172dc45b082038a8215dcbd841fd99360d0c6d741e38d2a10f4222847a803b1e5c00e41d78f5e2e1a0e4ca3f0b062cda0d4c1a90a96071e3f285b5096a12cc02741a98a961f94be9932728ce18f40d481af824206da0d4c7e519b106962468fda833b01ccbdb402b804a00ac3b184cc832b16540d180348323519c27384e5075e17da0b9c405121e21220b8c7e706b105462ca85ae828f1d4482041458fae23ca0a1c93b18e504f61c0800a815b04f435e82d50fce0f448d197b7015a03b4177413d8ea2) (ReplayFast.packedGroup 6 0x16841769290856f0f4415b82d10c8e06dc028903f05e203c230ec61d03325e140d585af0b62167c0db82d107a118762a681210b5e06640d59784840308040bd870a810b5f5c9378e8e81075a3c57e407d810601f43f4808508864f1a30dc7eb0b690f6666f810d12762cc2086cc69181a33541ec8cc7084204342bb817d99d65fec598410d8e8605f4300860f19e204344ad83d9198e230454783e309810f663a1817d0c02183c98e8cf0821b1084396869d021905f635584210d0e0d0c39294df30420acc4a5891b0d9a125ca3c864e821b043498e8cc6821b10846558ceb0bb64cbc0f483ef02fa04340cc42ed89860664a3384e505da0f6461f852280bf1af402f433782c60cda303c3df05ca10322ffc78d2771045ec0d81168407606c10141d7b036075a2f7d81b261d1756c0d87b880db606c03645d3b03620922e0d81b182916cec0d8bce8b53606cc22459bb03619522ccd81b28dd164ec0d92ea8b13606c8c64567b0362ffa2aad81b27f504eec0d813a8aa7606cb484547b03648c229cd81b207514d6c0d8b948a5f606c6da4521b03649e228dd81b191d145ec0d96aa8a2b606c9194511b03626ca285d81b13611426c0d8ac88a0f606c5654505b03627ea27fd81b14cd13e6c0d8ad689eb606c55e44f3b0363702275d81b15a913a6c0d8a5089bf606c63344dbb036326226cd81b17b91356c0d8b9889a3606c5ae44cdb0362f52265d81b14f5131ec0d8a788933606c669448db0363542245d81b16a11226c0d8c28890f606c5774485b0362c6a241d81b1b7911fec0d8d4488fb606c6ba447bb036364a23cd81b1a0111dec0d8cdc88eb606c6054473b03636b2238d81b16d1119ec0d8ce888cb606c6bf4461b036314a22ed81b19091166c0d8cb4889f606c5974447b0362de2220d81b1b9110f6c0d8cb0886f606c5f74431b0363752217d81b16fd10aec0d8bf2884f606c6c44425b036365a210d81b1a09107ec0d8dcc882b606c6c7440db03632b2205d81b1b711026c0d8d7087d3606c5f543e7b03635e21f2d81b1a910f86c0d8dd287bf606c67e43d7b036356a1ead81b1b610f4ec0d8da8878b606c6e243afb0362afa1d5d81b18b50ea6c0d8b068727606c6184391b03630ea1bbd81b18990d86c0d8d1286b3606c6a04347b0362f0a19ad81b16810ccec0d8d28865f606c63b4327b0363072190d81b19890c76c0d8d3a8633606c527430fb036367a185d81b16e10c26c0d8be085ff606c69942fbb036360a17ad81b19dd01bec0d806e81cb310c072818885e350a4808914085d30b843c6896712ca24e43fc908a85b715342a4808e858b16bc19b85b085731d74c0b42ad87360f32154d81b2dc90a9e96185b4854b3a3c2cf88f285471f6cc2d42a18fb616d214fd81b170d06f60af81bc853b4dac481404b8096011c281419d8e161aec028862d03390a661fc85291ebd0a5e2dc86af14e10a2e3c791692746202a11dc73f047509d62dc873f1db1098e3548d6b0d9901ee041807b096d08ee304875a821b047c1dc409ba9d21634086809a80431d1c2c38020841f5faca6d820f1da5086648387710a5a1dbc3c785830976390c78685a71c5d082e71f94b52952538c1a4874a84072da47378b8681bb51ac20c84b30dd502561238ee128bd016e02d8b6b163a074c3928687012a2d0c0c084c516a603745988c011612195c35583812c3e1eb44fb803f12b214a457886010cf621ec36183010226064204ac09527622bc204acb1d0d0e2c2445781811661016e02d81d3162607845929443012a2cdc10185550ee9080e5898afd05be074c1a181e1164a268c35487250d0e1e748ff8e41040625a44b386010c2e186439c891b10f621fc48394830aaa0c4c1a381dd15ce0c0c03b973c812b074c58981e10aea2c9202dc1d32886082c0c086a90e4a1a1c02d91db01aa3a7c467405b870e1e7404a805b058a310a105c18103a6082c10c86c90c1e08ec0f08b268433510c35491ff12d2246c3438317092e4e5c06e420ba8861aa48ff8967120e21ec4b4891b0d0e074c392937b0416180418b88910a524cd406e420b83a61c943ce8693012a0d0c78d82df0a521314a9e41d3841608643f18b82830b163426591d703aa06140e9421984322e14354868704c60604596828b071a2bb41c38275163213141b3961f12b6254c48d91690d3616348eb87630a7604dc91593130a390a2e13a8b1904322e1435486870a82098c0c08b2d06ce0e04411865926f62bb449587450c660e7409b8b7684eb08645c28263030217fc59642638a8208645c28b6704c661a44a9916904ea510cc1f926084eb0d9c10c8b850d0e589c596827510460e74576427596ce08645c282630a8261a44a991692f2e2d6c1b3895b12361a1c3548b2d10462bb409b8b77307e49da131c219170a0d9c1c08b2d0aea090e59f921d169d082e1b3981b1706082c09e8b2c84172e0c10c8b8503022d9c39685752c4e4eec59f8b1904162bb210cc219046b606c5c14219846a2d3c2c98b5b04322d9c3ed8541197e003c59f42358fb619142d742198fb6163c2cc8274840b24648f0950684030e640bd83cd0796090c1d5400789ca001c0cf41cf81b6163c13a410d8e3e0ba40868200834f01c41308121023e06820aec25302b9068639c803100e20fbc271950f0d8905761748204822f))) (q (ReplayFast.packedGroup 6 0x1bd42088bd283db063c66d81af1b2a11ec0e981ed147e1a3c37a94b117a6256443d821798222d6a0f6c1af1b2a063c66d81ed071a4ec45e941ed831e336c0d78d9508f60b840e996750e8a54ec6c341d3831e336c305847a837b0e9401241af804a0e9c5ad41a58fb615c20c7d20f16b5038600f80df830a60ea04fc28d0049025e9368334812b074c1e440258fb64a3c3ed8e55012a165c3e297e70b5e16c401281bd2421009604b96450372009443e4095813e4b640c287050fb648f42c786bd109a477c72a879701c21b54a468095224a44a484990490292037c8bf919b21a20aa40c78577095e449c0d28f5881bf1f6c04a9093013e4b643828797247a395435e884d0daa41240a4912923be5234892858f030a038405e814501be0704423818f21a22a34bcf90b9184644b20c7c2a90aee2c3457081f91675025604f92d90e0a1f6c72a91df291a1e5c35e884d0daa1f440c780bd079e4e9c04a8ff903da4264828851321a5063e2cf82d90b6a06bca3340e1964a2d545b18ae7168e2c4ca4684050712449204fc09f01c209845b240e1803e027c3ed91df1caa10bc5758b75169a2d6459586b90b020384581418b96ca15dc59e40958fb60a9c96180950dd503861c0872d05c2063a04fc18b03361f6c72a809f0b6a03b43ed80b300f601e425b844327920384133418b8fb6395404f85b5000e007c3ed8e55013e16d40c584ad09620f2c22983cc83171f6c72a809f0b5e163c2cb913303261f6c8ef8e55013e16d403d821700f216bc2cb82a701c2542c1e582ef10ee162c0c595150eae2db20c5c70503162872070c7db1caa027c2d785970b1e16d49f880e1076e0d4c1aa81d9054644cca63870d0e3e542c43b84e285471f6c72a809f0b6a03841db835306aa07641ab83070b5e165c15391df079a60ac2f6819b08760dec5b68ff320be41c480790ae81c31f6c72a809f0b5e165c9f8875d0b1e477cb5c81992d720384bb542618fb6163c3e287c70e26495a0f6cae515d2101457141e3a69a0dfc9a5401f830a3cbc33781850fb6007c04f857527e20e6c15682a105a60b3c1e593a500f217b424f835c803f1f6c1ba8b75030a1f6c1ba8b4d05462d943378b590b0247b4575801f0aea2cf49f892b112822c5a0cec5751679007e3ed8375085e06143ed837509160a8c238844d23da121c35c866f0736007c9f884d1013e477c2bf84850b6a111c24b8172830b1c541cd939480770614660803b18ba3da458f4185830a00ec31d8c5c830b2c7c1908185198e330c0ce8cbb0d9200ec62e893b147e160cbcb89652432300c0a98cbd01221a7439c815d26b6541c0b481990336047c09080af03410676bfd8b1e807707b465e819d0f9232dc1838185198e078c93b8967120e00ec39c8cc318060984c1081dd290109861908725120e21ec1838c031e9217fc1a18f1b09724924181403b860e32dc0f1819d0f920614663927712d2246c4b381ed197a1ad4190873100763304343854b180617fc25c8d5309c60f6433c89ef23961d5451f87e900e907b60ce87c9196e0c1c0f68cc303c60614663927712d2246c3f481a919820de424b8cd883c7061466385850b0e078c65d41ed98060c84395819d0f9206146638cb70d6a0c1c1a186050e764b4c51f858501aa32ea0f1c0d5147d06760f18cc1033a1fac34b9621059a5e2cbea8df10d3207b20f1c19d058609441908307030a331c15a8cc3163e5fec1f5968b074632eca6197e90412078c5518261147d0ad63f497df163d06760c28cc70d420e3c0ce8cc12a0a25a448d82b519861d4c0c28cc7064233043438cb70d6a0f66399854b0fd21e04a7a85b4856b06746608185198e1a841c783212a0a259c483872510f60c1c6018f491c9238f41a18f1b0c0232f429484c121921ce41f981dd0606044ca33939d244a489a130c5952ff906760ce82198fd65e120cec185198e1fac350838f0e920c1c1de819d2cf628fa0cec19d2ff632ea0ceccb7030a331c2c384bb251605a410c84b3096a1fac0ce42198d76609a0c2cb1f0b2e3a5439b8cc0820b03541ce81848137026c06a40f18afe00142c687e9280e49844b488c912361de405a8591098a169c0e98c6d0c0239f40788b27017f13042b5826107e6048402840058fd61f6c67f83df000a3394bfd8b2a800b1fac90e8ccf089615dc90e8ce3000a0186664893b16410016267857f089615dc67186a9243a1fa43f5868f08b61f6c6688cc9144a1f2c62f87250a76130c0028035094a38ac65585ad02621f24030895b092e01ec3af97e50d86246c3698051056608640ca81052362531405f8ed28433133c2bf844b0aee338c90e845b19a2332451287cb18be1c94252853b09864e443e485ad2fca0e1cb66417d8fb600f466387e9084216643f58cff1a0633541ec8cbf02f900f605996eb0242047c01e84ad07e1078ebcb8967120e12ec392873d0f1e08645fa8c5d01a216740f14219af2e259490c896712d2160c25d82190e7a1e3c15a80d11c8632f432e8a32856b246c6018c07124a183c1e182b516dd0866bcb8967120e1c9439e82190b3a300a10cc7390e7a12ec2c1979712ce236402589652432241c392878f0fd20d0c72198210cba180430c8569263a05a4510819904321a74ac042f1af925f2c107410d9a06043467f42ed8c3a5e142da85af1d1e) (q (ReplayFast.packedGroup 6 0x52c42ba8b26808302c40204019800e1aac3648019017e170c5a18b090e5a32fc5b5818100de02a497183e30c02036a054c00716121cb465f8b6b08921a1c3558b3100de52c4170895b12a62304464891b231e11ac36982b3015215fc4dd932503aa05a4335867307da4dc457883871c9502a61598493092202d47fb840506d60dc45bd8387050e05a457886c30151036e2608b730c1e091404a40bf8032001c06d920d12d2161c0bf8af704ba487424d9605098a02fa0bfc17f241a25943fc8969123623242c386870d56587c01d921d093658146278b250f920fe499281d5041a19cc108805a82ff48344b2921912d2246c4b385870e8e1a1c35580f104ba05fc59b849b2c0a589c5b1820d00b505fe396878d09764b2c226950702d205fc9a194910336066416e80ab015e048438b81a11671097657b921d15f903c60c389ba81b70064003920d12d225943fc891b1192161c2d08557098a036c24d9605189e0fe407880bf9602246c63686010dee0acc34386ab0d92083404a805b1cfa1d8457f8d19017e02bc8a040f198da180437b82b30aae1a1c355961f03021f2407883cd07a2083402d831b2e2508363a983d881b72bdcb0f81810075006600386ab16be28fc90e8b55003215fc06d4119893611244ad89531182232448d91692c6e11b43bc8c4f0dee48fc93b8287057a526c7f240db8d0e2bec06d81811645036e3968f3d07022c448ed863b0c6500660038a3f243a2d5434389bb264a05a433980191f42061c06d8afb16460fb410b8ae5070e0b0c9e94019800e28fc90e8b550032036e99284570ce619fc4dd81690d0e07540c38afb16461cb41f68f3d05c20e049b88ae5041a614200cc007243a2d544dd849b030e2bec59183812229001e2458019169a1a1c12e80070ec604645a997cd15f21cb406d8b212962208c4ad895905ae2b8c940891b120e15fc1ce8137169616e43a2908509723cdc31d8b4e81b7589c003c25d00322d342458b0f01b60a3c29d8b4715f22d4c79e8b21058a15fc91580351a7e001a162c48b099e15d4599425d80322d34245878d168a09743ed87e916a62d3c1628b0f00b61f2c57c85572f2e160c25d82d9068616844b38e4307823c32162d627091609743f48b4f0e4a00643ed8b532f9a18cc5a28b4d0d0e2c8457c8381105a476c7ad8ae30afe3a5c5a596a92d310abe2bf82c484bb122c00c8b4d15f209741579627027a2c82157cb4516a61d1c2458af90e5a1e345878ac31e7a2c840c08b471d2e1684bcb84bb26a509762458019169a1a1c01280e1074a0e845908ae3115e2c3a113c7db19f100661138b3304ba14ec5a2854d0fd6167c00c82af0b4612d499297ed05de0f42157c25d0a762d141138b330fd600642cf81a9169e1d042a4854d0a52122c15792730c024c94a32857f0b1e250c5a991691e861eda113c1a9169e097429d8b450e8215242a68529091612bc3f5859f055e23cc93986012dbe4944a3283e31692252c345822684bb097459984af0d2a0b9c3ed82eb80be0092173c2e704ba5eb459942e783522d3c5a9873d04ba2ccc245872516420b9c571977112d2259c48489070b3a2d24345931a85cf09743b98b3284bb122c0d48b4f0e4a116c1738b45098626f411b8b53168e1cf42bb8cab12b625644a99281120e45a417987632c4e2c84bb88ae3059a1afc1ce825d169649dc2bf82eb0a390bce5a9848b169e1c9458787cb1c560b641cb8ae285d70fe439e84c309161c942f086af0fea17948e58b490c025122173c7eb0352006417382eb03021f2a175c5b5096a12cc219929085cf163c2d7401989de122c0d48b4f0e4a2d1c965857f1d2e496c91e86bd0eba4ad45a28387161e122c3c681bd051a0e6c0568ae3028a2c845a78b3305ca092c392868f05ce4e345a586b305d62d1c4dd932502d20064bf642eb8976112c33142e789161a3c2c78b470aee238c57c42d9969e03845a98b0f15f22b0c1a182d915c648bc1c7896710fe241c18884a9304209549ca81ef1696180412f87150bf2491c3328b4d27d2060c5a442d9969e2c3c245872501c22d4c3a482eb169a016c16c942d05cd0bae3f582cd07990b665618af909162d3c3928b0f16a61d2402d855705ce25644a9890722d23c6c93085290afe3a5c26182d885cf122c65593b116650b661a1848b0e4a21fc48397a330422d2c30097c52fd6048c18a42d78d0e256c4a9891b22d249dc9218ccd0bf62d2c1c38b45026e2b8a12ed4992d76440c10982eb04ba3b6a15acaeb16565e4458142ad8b2a06e2153c295238e52441de42a39c3a1ccc29d936909861df421f82e70b5e16d42588786851f1f6c65441838d3a05fc99783ef0062060cb7d41678242059a133c39d1d8d09962a585e284471ce41fa82650676138a071c6870f1a1cfc30486a70e52153c916880704c6390444889670446038c1a582f31e46454a10bc65912ca0e0437d927f22f507b68bf95c904e104e609c87631f862ad429341d38dfa1be491141a18d3a068202ac69705aa094435f836d2fbe5884b3c82d700aa5d8a0c7c1af1b2a074c0c78cdb08f60d9ca4a8f3d191a07b41e486872c3e1bd44ad895917a6242448d887b2db64ec451f82171b0e0f240e98d810c7e0a3c130d4b706f2117c88e41ed831e336c0d78d9508f60d9c79e8c8d292a074c0f68d810d16) (ReplayFast.packedGroup 6 0x147c388935918c903f625780fb8b4216c206ecb37095e1a5417540db81b6002c0c0855f0075036e34a84af01665d32067cb670016033c0c08b2c819f182c11a40cd830211c202fc54b00be03341c383ca80bf0d5c066801f053e12141c5844f019e0e3c24380db070e017c06e825f2a2d03769c5835b0eaa1c3438f87810a4610e407d821d0f35036e06683870796071c217801f0041033606d8ea9090a03343c440dba94a036c9e5848481b7017c22380dd260a134400f829f0f12180407e80db155903f600f85ef053d0376183801f053e017c22383a905be03343bb80dd01fa259c43f853e81fb0d6c00f829f00be111c357874524021eec217857f0cfa37e43c540dd8c02007c14f805f088e1abc26880db0bde322a06dc9692502254400340cd803e033439887810eaa08c4010842e819b0ea416f833d003e0a7c02f84470d5e1d143c7830b0e5e311c2688231085e4804301896912ce4a0443f93fd0bca13ec189405f8ea6017c06640cf890a007c14f8387071e078c12d848680bf0ea43a9801f053e1804314862f0c4a10bc18586850e5e017c9f184850e92033c90089691212173c0ee952706b6013c047827101da16d2067c05f27c612143178631003e0a7c1c3838f090e1b0c067835b01f647f47e9879a819f017c9f18485003e0a7c1c78c51090d017e9e583a9089e0b84312830b0e5e18a421786850c02007c14f878f090a1d241c5920112d2259c48487170b9a12e41f1873309c5007e00f9281037a121c02f842f004a1f6c07083a1089e121406787590d82192c9c680070f8213442bf84711a32113419a86f30409033e24287db00be10bc0de84870d5a111c154874d2f3a5a342f38235061618044348146803f017c00f844f004a225c0de84870742121448c816924da1f6c04f83d1004a0e840cd80af019e1d4403e804e819f017c21787db0c8a530c25b85b481531d3c4064073880a111a02fc0ad00be037c227405faed2017c19a800700e611c422589bd09a208d43a084bb0f221f6c012848505ca0e9404f8487049602a435c978b061616dc346872729a502a64de84d100e611c4003858108961e443ed84470b721ac420280a9229221240b9890d08c62482054c7db137a027c06e4073937a13443ed80250f2e155c15c98170b1e0694b5484850eb2033c9ba841b088e001c2d884051c6241447f19149024a15ec45588432942426202fc0250fb61a54257805e80b701cc15b9784807f0a3c01f842f16ca2cf490e8b80807f0a3c05f80fd051e02fc06d828f007e1d5402d8b37093602a42bf83f680b70a3c2c280a9092e3ba201fc28f017e1a1c355853b0986025401f805b166e1614b0e9369273a0fcc090825d070200ec12a808f0d3a09cc2eb81e90305016e04a86870d5613bc90e89a31342016c6858555164a09748b689171046008c4ad838715ce2d8c48d8136807f025435584c30232126c90e805b1072342c2aa803e82332cdc59c8585053903f638687230e661ce404a80fd04ba046459b8b390b0a054a08cc0950d0e1aac24d921d1072098c9718387272a155207ecb4316d62dcc2bb8795263d036e14785c3041a2d0a05fc3350406036c24d80be81b7001c14783350406126c054c0a901b60844261853b1aa60584399936909de1df4123836f054616d40ec80e91ed6389494b8e6b08463d8206dc7551a2902a600380210d5602a43aa80db1a2a1ccc04d847102321df439987550eca387426180fd12aa3a9c7098d3e81fb113429d84ef0b4e427c74c909b0282529c80c83f90a6e08b424880fd11d6231208cc73325ae3abc15140db8042001c05487550a76036c08c822912d249843a4863b1a2a063458642298d0e001c355891b0d9a1804108c7e9188d04663aa82651685036e054873301361d54261811901b608360bf872d1611036e26780da82331a1c3aa86ab12360f6206dcafd0e5a256c4b4986924c215543a48d2f162502a635586c9012a02fc05481190aee01b463289692d4e036a036c72502fe2c245b58739030253a45b98b3100da05a4307961f05c217d208cc0a90d92025405f87250d0e13bc3cf895b0232246c0bf8e7d0e722dca0bfc53b26d2026c1f18b6b08d2482c65540db8d92025429d84c312d2259490188c90ff2016c627916d0ec60fe428e858d16c245542aa40a98d92025405f86870a76130c35580db01521ce49968b4318ca25a4464891b0d9a18043048b3b273a026c3af8b37089a1244090811f07f259947d585f70ce234da054cb3916e631944b287f90151036e343860f0d9a24a48b49799007a2d0a05fc6c9012a1aac14f8c6512d2246c05f8335265a5c2418540bf8d92025414f8c6512d2246c46086ab089205fc37b4021800e1aac3648019053e13442f780bf066a1a24224849b01b60254632802112d2230448d817f98da39f4300817f06150756c2585a50b4642820bfc2b30e72545434e83ef1dfe02840cf8277023e150a06dc007003202fc19a849b0d120a7c26886ab241a58144b484471236083205fc019053e13442f78007017e48344b492810be6111c39d982f0c024c7418540bf8752116c26887470f1e144436480950e5231944b489671212246c48380b106161a143078903239a034418b87dd0b9e10a429684bd094208a48f440b187521ca42ce4019807a0062054c68715fe))))) (q (q (q (ReplayFast.packedGroup 6 0x41ac2da8f4701ee4294031414783264dcc80340f79e8e4c346a5405d877e0f0c00a903d2112049408e8f9b02823f5c06981bf1086209c420881901d6002c1678269216a146480383370326058c880906b19f6580c87f4015877e0f0c8448125023a3e6c0a08fd701a606fc42188271e26002c00a805d1be6522c287814720d5017600a83bf07864224092811d1f3605047eb80d3037e211c1df83c3211205047eb80d3024a057c07583c3077e0b3c134808f236a42d402e90ff1846442200ac3c30b5e0efc1e19089024a04747cd81411fae034c0df8841109e20f445a828d02ae41ac489808d04fa00541af839502de34fc07b9006802b0ef41838329002a432a0a3d00707b6051a00ac1990b6a056c08196b9029a58542779109002a43fa0abc3c3077e422408e8f9b02823f5c069800b0326401c30f82fd028f09a485a41418536555a092cf1302ae043c83791050a1e34fa08ec3bf0786422406c81c310864a64aa880a320d602245628fd682331a7c1e240fd9b9e2e0207dc3a70049037e00f829e81970804050c4310fd60f2434380cb1a060d9cb0f838112b602845f8824b0d5a2e1401e97fb0002351c5388dae8143032c68184310fd60f241b3961f12b6246c484838105c2150434393b10586351c06e80df01420964a4c838707464dc40b496f681bf36fc1e48dcb0c7e1bbc13040a1a762351c0658d0308621fac1e483672c3e256c48d80a118da35da050c2c30fd60f2421885410196340c1b382e10702587c4ad890912b221ec06e80df04e202ac03880af014247e4a2d8dbf2762351c1288953231e2304343860101f6044c0c995e3060a36bc2e4846e81f706640c881690a9a152499e8051070e082206fcdbf06ce10c41e4868703ba0c142e896b302260f8c37786dd0d86544206ec2c304a21a74b10827703d207ac06dc0af0156069a065d20f170901fe03f849701b501fe4de81a9009a155c03f90a103aa0372040c0fd00b501fe4de80df0e4a01a427781a9009a14ec74789991686001c39e844d01061ad44b489671192241c59a8491092638240e088451d261db49ee877080d306a40678725009a155c2bb931f2152256c4ac89531182241c47491690e6a001c0418cbf137202045af92a10a761be42da91591c12125cb9f806903ea508a00ec01d011601fc5a1873d0e4a06a402680070106259c48383d1067a1dbc3009856803b01fc00380750d061a3c34586e90dca007459c84b504ae094c31b81a6811706a40678b3f0d1e01d400340818afe16bc29d8e9680ff06a40268007089a1af406787250d761afc3528665017a0464065808b01f6020403f8b4315c22cec041858512d2232494086110a9a16d48a084970db202ac2499487050a069cbbb8b3882331af40d4804d0aae12d43bf926f0b61022e39280070d761afc35e80bd0196022c07dc5770d1e487498f8fef16f62bc44ad8281293d022e35d86bd16862cec8fc978507a20e1c19e823f281a01440458b38819f1fac5c280df009a033c2ab80fa81bf1fac2a28b850232033c06dc53b0b69033e25782428107161463240758d7a027c0a28025074a01d439280ad01be1f6c0268387137a020c5918ae52d1e2bea041ccbf276d01d605680df0fb6013401289bd0d7a06bc59683a5054a2bb459f86b9049615dc7b880b8809b001c08c80db01921a3c0678075009a020c5b58e970d6a1554b0e4083964a1a3c0128387074a020c573404d819e036c064811900ea013406f8b6a809b2d54224868f0f1a1ec435a8d61241a16844b489671eee241c48e824927d616bc589804d15f901d603a81810d6a1ec439282d52f0a0f441c3833d05a20154a5783bd0a520d540db85b480eb1a3c392807516be0094c0b82b90ae20e1c0c28b1102d22c8c1729371020f0e0457d407583021124347872508b60494598811d15e2092c03a816907da2c2203ac4c50ae619ac33980750dd2167c2da4075898a15cc22a866b0ade112434787250f1a116c2d195ed124e5ae403a81211612041c170827516f5047626286bf059a05040b4856f0ae615fc33f845524e65fb424b84b5262e168c30082ab124e2a040fd811d16f609641dc414196621e641338b1d05ca3b1c1c3806f26e104962b898170eb245d49ba980f098a027c07982732eea1384af241198a7616d44de80db08b608dc29d80dd81ba03f609082ec81bb12cc02d40c981b6116c0678471046e1a5c06e86bb09a2007c14f8007241a259c48389691192259435a84490bde1e6439e878f08b618ac07e830b0b6e1a34393892104921a0422a95b70826032437186010eda14a42da40c9803e0a7c35a878f0b6e48344b284490d1a24844b3890712d223242858511092e12d4248849307f60464393873d0d92180436f92d30eda02f4117852d0502032208cd7ed2c325f64110854d204503f600f829f0d6a535cbc58623092e12441fc96192fb21c143b09451059a52fa06ec4d1003e0a7c003920d12d24a0446489650d6a11242f787990f1e111c2dc873b2c0a101430291f10c02125c24a830b0cda503c34886810e72523435f9149090e118cafe40db819e036c19a84710d2a12bc22894e72e9a1e64268800701ba4e0418540dd803e0a7c90689692502617c22386bb1cb623ca06dc0db166e037407e80cf16d61cf42578725000e5f5c2da857f0a52) (ReplayFast.packedGroup 6 0x418c07c9551251a3a1202bc0571f12291cac398551f25015eb4088432532210441880a32aa6021c00680c51d0a0e7c18694bf20cd0146004826907860054a67901f1f0e03640df88432532028caa9808920262b147df4027860e474489d4009802a0f0c005828d077e0acc16782d500120d7c1ca8399004e015c028805d02aa034c0318099054e040c80082f9239e227c414811a8133034c0aa805700160e1c13c90b101320be48008d3f204a0c349338485162e2c744c792690e7a1a1c30b880681330d7c0058383113a210cb3f4063801600dc17b822b0706227c4448855100a0d4407b81e7281210743b286130396171c32497db21b901760058fcf05ee0e0c44f885501ee50240e597db1fa10146005907905ee0e0c44f885501ee50240e597db20f9009e0048399058607b2004c2d505860b3c00a83c300160a341df811102aa009c028805d006e0bdc1158063013205041cf81bf10862114429888901ee079ca048351039600242e387652fb6201420e86130c92437204cc063002a0f0c14682c30222009c028805d02aa0efc0df822b00160bdc42188452532214c44480f7235e50241a681cb01463e4c18397da80c7014401380150222055416a82c3059e0f0c06c80631bba0294b2284a701325432052cf871f4a45fc5628f8901f206cc7d684fd2afa04a47c1883b066e239c5498fa880c70b0caa2805080bb017406c80ea80bb409456290651d8a05540df80b3148e21044218307216220c494c83bd1e8e55440d98f91218609b427e83732179014601380150222055416982cf0786002c03180a5060e01447e7805d0207034c0c981bf10220492028c05702aa00dc17b822b069a2214443888d024220c4429805101ee1074009880301a63a147df40a580c60f0c02b8027002a04440aa82c300160a341df83bd014a09e4087803705ee040c05380d324d21074090808e821f055481290b11f9e0c34069805d259a06fc0d58841218658ac2c38520814b0b0c031802702220b3c00a83c30016085410d81cb03862104421884510324a6442988e101ee3f3c0698125014a064c02e40f785ee08ac0ef40a580c60054088815505a60b3c1e1800b077e064c090805117ca029407b833f068a0d9a07bc6d700a2107402b8155080e49a47e79065217e00e4b01810f217502960058443066e10ec81884070506430495990ba80c7009c00a811102aa0b0c1e1800b077e047470b83070016209c42990211fea400418682f70456077c80181cb0429009e00a811102aa0b4c16182cf0786002c1468027060e0ef40d181ad0362045405280f700c607348338fd1200637d473040f787860b3c169828d0586009c18383bd0362056c9cc80510a7a16ba052c1551f9e419407b90c3011a4a740ad80a5091e014485f8435217904560d681a3001656740e5806301ee056c9cc80510a7a0542031c00b05ee08ac70381de804f0054088815505860f0c005828d00c65674194802703960ef415d811505ee08ac2ae81de822b068c0a480f680c7005408881550786002c13c811500c64bec8004115802a0f0c13c811102aa0b4c16182cf00160a341df815b00a2107408a8ec5028e0d3c0a483bd0a1e0a0c0a685b482930e7c0d898032731051e447888911ce21140a381ad037e034c7e741479d8a0ef4b5c850f09de14c4860411582aa00dc17b834d110e214c0ef94090012562c06980d91fa204547c94111802a0f0c00583bf1d5e41e417b822b028e0524183832506520cb483e8111032e5024853885302b215620a4c0150786002c17b82d305860b3c14683bf077a068c0d681b120c63f34856814920fa37f4a048fff10a2216c0ad93991032239c02884ef0b7e130c29e8fdf083a5f9485390a12c820a4c8574149afb6086c0e583411ffe056c9cc827b00a1051e00a83c320f208ac00582f7006e0b5416982c3059e0a341df83870566407c023814b028e0c1c89d830d05225f6c0e591e703be214c42a8857110e227c4158351070a0e0c71681e11ffe31545cd8c1f02421ab4343805123e610743fe8801126601da0a3c0150786407c0a590790456002c17b834d110a221c418885303be004c74241259f9e2adc7c8411d82aa047417b822b069a2214443883110a6077c009948f1d0a3fd208ed0251f9e4004069814e80c70bdc1a68887104e214c0314111a0f241f47ff870f0ff65022087d2592179040e1a68885110e20c442981df2812004c742902a81ef41947e793db200103aeaa28f9081674094ac3906480c7077ca0480132aca400a02ed079204a3f3c8079064802b0efc1e19089023a3e6c00a805d158a068c7eb906f207a034c0df8843104e051a02ec015073e0f0c1df908920d6017481e81ad03623f5c88380d3011a018c05993412832043c40e81032732229ca8f84ef21fe044426e90f88167123c95e90fe80c70efc1e1801500ba40f40d885ae80bb0efc1e1906b002a422400583870566048c023814901f201740d98fd701a6244c94e808d037e561c35c8841108e20c441e8f4702de13bc3a782e506d25af40f8819900c644149c195732aee43e2031c5a309ba440495f90f880bb0f0c1df8123002a0474be78f9a802b0efc1e1811d1f3603ac844800b051a04940a08fd701a606fc4208843106220f44138015207a0b5413480b300ba42d428c90070326)) (q (ReplayFast.packedGroup 6 0x483c5c0921d033900263ed8005004e00245c08057a43a021a004c005004e002490e85850fd20f243928c650e7a015c01e8a3f007612ec1748c1880af002401380050fd20f2490e805d03c2015a02ec03d0075015e01e814280131f6c67f805d00c6002493f805680c7540c013405d8fd20f243ed80050aae009c6c8804725c200f46a140578fb614ec49d8595195e16b44f08bed05860e8c3f483c7007a0624a6189a88013001401392f90f4a0022028caeb037a2e02024c0270d1e0672004cd43008236ea002c02700ba0144672805700ba0014183804900a21c241e4802719ca00941d28bd904960e1c39285650f6a257c004405180ba0d7c028405d83025fec0248005060e4a0c02e858f264a027c99f405d8fb615c4c078b570b1e13140c985b11e0626a2024c05d0302012202ec05d00c61f545958027027a2c0a031c06300ba2caa031c05d1702009c0028f3d16060176bfd8049804e2d94024920f19ca015e1c08c3680930124028cb65241e3392024cb65000a01246be874f00a236ac2a587e90cf215fc61b89312fbe2f62028c0fb16c901260248b65241e0a3c0248ce5009236ac00280271e7a30da024c005060e0352002c005009205d458b8b03004e1634028863b01e22e041e48b2b020a0e0415a4049800a325449d8b64800b001464a8049249e2d92024c05d004e30dc67283811afa1cb46d5800912a645a46ab4009804e4be43d08d9b0d1e01046924005aff62c5c9fc805700a2009c31d83c90e4a03f40318a0112ca1fe40448049001200f4037839d058603743678005078e0e0419e8c4918824b4a044c02722da021e01e8b3c80df1ad43578d6680c701445c0405780ae09f402880270c760f240c0913d17021cf493a8965112600f4002881516050016002803a80af0604028805719fe009c09e8c5480af014407e827d004e589c89e8b2b042e2c0a028c58f044d012601396db0011000e1e8800307950106020917d03d20cec6964041a63a01042228222808345f40f4931d04820fd439c833b09c6058c0204047a9465b2c6b9402780a21f6c1f087e90792011c2d48027073e10ba013c40900a21f6c1f087e90792011c2d4873d009250741e980270d6a1134c00896912ca232490c842f0b2a460409c84b930590146013967b085d0126217941d07a603ec1f085850811009e217841500c60f843a3805707d2009c2068051249e0f7c29c8a2d12ca224c0248169159e1182024c415004e10341cf806307c21d1c028805707d201240f7924f07be252405a8963056606d418f83c680c7009c02e840c8093009c206804907c201761d0802480931054028805d082a1d1c02b83e9004e1034230806f010e0f7c51682e112d245e49408169085e018c1f980490981021e0139627081901be230805707d2009c2068415081601bc1ef924f085d01be3a38a2d05c225a44b391791e1205a425d83d306fa578ca05835880bb10543a3805707d2009c20683c50ec210bc230924f07be28b4170896722f205a402e870d00c601bc2058f0909762b741e9406f8c4e5c4cabb951480c7018c2198065815e066a031c39f066204bc1d840598c4e016202ec4150e8e015c1f4842f004e10341e28761073e493c1ef846105c245e40b48a2d12ce259429c878f09ea0ebc96e83c90e52511c56e83d3097605b40b589370b7a07147454057885e009c206863b00ae5fec1e94057882a009c206924f08c203ec1f083c90e520f7c17096db0231009e0138047a41e10ba013c047060e009c08b83c907be0f841c587930c0e10bc20a874f0fd211842a597fb0b6a0f4c25d849d081205a4b7189670e2e066c20585d9135101462c38408808f0c1c013811707920f84217841507be0e2c02396e30811011e4b489652502011c974931d078a012630089510811011e20583df0f261d3cb8283d309763a34230402781f610ba00ac0cf0469004e259861a801b0eac2b3847480134f3435040038012000c009839f001a5ae4134819e801b00241348013000604cc1cf832d072a0e74004800d0786002c1468387056601bc16a808f002a011c01393d70129011e4c583811329009e39e80271606262457a8adb0d0e07cc4038b010c02103c2fe40278702264c59580e3296a1f24593840f0c4e17f200ac3a900be113c11a8487085e1cf4125920112ca224c99081690335004e0018013001209a40d1819a8027000c00482690269003614a8329297d000e028800904d20b5416183c3002a533c11e800b051a0efc02b93ff00063abc0138f8f1f9a00cc04480a3102620a441a8e2d025a3ffc277800d215e004c9ab85eb11fa0f7470f4013888a0122006c047046646cca7890a1066e429a001c04704d2002cb408841108620c442788271c5a00347008f8300ba4b3474280030026018c7c981d1297e0c8c195806504663ebca2594ab0e42135c4bf40659c0249a4933852b032e3ea2031c4ef044a07fc93485e107fe107420c8fa480bb0c1c18694bf1f2500364219299108220c4051800d01123a1418394bf014d015e028800904d609a4161801507862b1402b805d01b237747008f891c620e7ca5f8f931d76105a02ec3c3001209a402b907f00ca01441358015047a002c1df8eaf004e428407a8e311ffe06cc19b85ae80af2b14028800904d20b4c161801507860efc02b80271f1e) (q (ReplayFast.packedGroup 6 0x25a4940892f000e100c1fe802912ce241c277805f046a1cf4288850b08e205b40b587ef11be0ea4394876d0ede0d2c29840118022092c014800700de05bc008824b000e01bc06f838d005205a44b4804500a2007c2388203089a391c34180730616610c04b4073919221ac08e810307f24d240af406f8052130c0b48967120e25a448d804501be017c11a873d0f1e31b419a837d08e21134bb6830b07521ca40f2401182d225a448d88c9008a00a402f8051003e121c361945d0c8210e41fc8007002231b419a837d08e2080c2268495016a022499680d8802300a402884870c820fe44b3890701be017c11a873d02220c2c39392d10eda01bc0b781010e0205640038969119225b4022801f0a22142c2388203089a05b425f8491092a10b400880d7103a1fc4402824d04560894404406f80be08d44b380df0e7a1e3c04983a8808b011406f402981be00a4022c6b5000d00a6014855700be007c01080b08053001c26880b700e6001c26880b708020fe400f805f046a01bc010852b0a5a11c422680df0bde48344b29219097649742d08967120e25a44648909008a1cf4028878f0a22142c3b0809d0c82057409e848703de040c18585b70e4e4b4449c80ff017a00a43fb88051002234445080bf092602343f682e3075102fe6ef84ab08c64d72014cb35005102f606f805f046a1cf4028822f12c6589c22740b7803e134403780210a52037c2f78007241a11c422685a112d22324248849701a616aa04ec01f004203d4028876109a212ec06f8007241a259c46c8969119217bc022805f046a1cf418385110a161804a2e85f7090e0fe4abb93c50a06050c05b80f9024e0c2c41b861522c901be06f800709a248342388967120e007c7af83f9080a111c01080510ec2037c02f82350e7a04f430081030eda1c9c185404589a2007c05e89652432011423881d700dd01161d4805109a202f405f80c90ec2113c4b2889312ce241c06f805f046a1cf439482e10902121ca2e82130c821b0c3008add0ede1db419e8529073a0114902809c819325a4940805f046a111c064855700be02c2064d7ff000d02fe06f85ef00a202f44b2921909a24fe4238806f80de541a05ec0df09a24834003409d89da093c04e82b08163034c064407189e201c408f85cb09c501be226800680a3014402f806e80a30ea424280bd066a02c405f8967120e03f411a98210c02014205fc0df0e9248bc243825b0272001cc008470816302f419a8485003e037c05f805f046a02c4101979881630ea406f874912ce241cb4b80b10615017e3f4805e817f02f4a568334817b060423880cd01be02f424287490f1e02fc26897970976259c1d494910332066c407811f02420c2c05580af034102fe05e845b003e02fc00340cd817a116c06f8169030e11c42a884d1007e001a05ec0d3017a112c06640bd81d60c2c34680f101d60c2c2db8163017a037c24287490f1e052c24386b7071e49d412a82772d4625a4aab94bf123a0a0413f8fd081d703f411a816301be12143a480eb022a052c2238487071e49d44b383a910fe12a207ec0fd00bd001610c80048027004c002404d809a00120b7c6c7000900fe364803e803b0074002407580ea0012045c08b000901fe03f800481930324002408181020012034c0690009058e16a800480b7016c002415fa5e60012086c6c90219015602a8004810b0214002415d91ae001203dc6c900f5028e051800482b706a400241578462001202ec05d000905560b88004815b02b400240f381e60012028c0510009029636480a4829f1834002414b8cc200120a4c545000901e63648078828f1ea4002410b821600120a2cf0b0009050ea248004828351d4002413dac32001205dc0bb000904e67318004826b461400241338d9214d2097d7ed000904b61b68004825326f4002412585a2001208ed7bb0009046ec04800482335bc40024117af0a001208ad78b00090446ba58004821f06dc00241038c46001207ec7e7000903de35f800481eb1aec00240f18d2e0012075c6910009038e163800481b31b2432440d38fd60012067c4b50009031e2598004818b1b9400240b98dd60012059c7290e4a1352054c5852515029e39682e8814b1a740ae40958e7232e2009c5490025005600a809480ef1a2403b40678d62019a051c2d529d502663ed81ce81130b0410340878e4a174a037c54701bd018e2ca97b480bb1af40a2405185aa1c42024c5770e39011e8df8676804f15fc2d740098d122442002c005241e0122002c009199e01440048d73000a01242ca97b5079224ec0048c80800b009c02e83c900a200240028557008e353c970803d1a1d01760248051001200142ab802700ba35cc0238d4f184a1d1c3968381267224c46878bc90746031a02ec009199d015e2a5867880a303ec024c009000d003e17280a880130024024920f2cf60144002802700ae003c90e803a80af0144002802700ae003cbef921d177d015e0028027001e48741c68027147e5b8c4b28893102a3062028c0fb000a009c907803d19fe350cbef868f0aee2fb435c824b00a202e4b3d8d9080a3009ca818000809300142ab802700922cac02b80511702092c0128387007a2cf40c5868f0f4e2c0a02bc00500ae009a024c0050aae009c0708b81007a01240c5921a8013001401387db0012) (ReplayFast.packedGroup 6 0x14a416d8771067a3baa02fc06d0049008e026805f009a007c012803b00420e0400580d30d0e587c37a8953177a45a4bcb807f000d007e00f857f009a0094011806b0fd25ea40e44023803e013401d802100460e0402fc06f1825008e0038069004a007c2bf805f0046160c03fc93b147d008e0268021148629046938d231eb6008c6844069adb6009202fc39d01a603dc0aa816300d25e1c1a9810f0b5a051409a8140803f001c00f804d1a12009401d802100d6349c63289650ff20464b0f8c12803f017c00f8d0d0e8a009401d802124ee24ec51f84bb014e303a00fc025076a030c32095770c22007a02fc025076a017c0618641147e55dc25d87470c820fe435a920d1ebe259c29488d922e2367202fc02500d600842a086b5004a00ec02f83671a720e043a2878323b61a0c085405f889a00941da803b00421cf40418969250224ec51f84bb014e305ca6597ff092e053a012c03b0042017c79e802500eb013460940258076008402f8f3d004a01be2c28c0e804b017c01d806f147e00941c5849d02d2008479e81e106ce152c4b089691236303c35a815b0d0e066c77483d9015e01ce017822080df00ec02f80211e7a07841b3896112d2246c3aa81490d521a1c1ec405f80762fdc02f804d18dd017e01087b1000e017c1c39017173e31ac2c2928f01ba04643f4826f02a631d202fc021042e16146354021800e00840408326804301fc010832f00ea0ed4128827d00de28fc02683330b0601cc3d880e302360d8488181ef00be17a418e408180fe11fc394807300760b84010832f00ea0ed4128806f147e013419984bb0b061d1c3c786a92f320a2c874896712520c74049864d24f901fe010832f00d601d61a3806f147e1d1c02683330b0601cc01d8a2d12ca224c4b3838d00420cbc27483190f1e0e7c79c847f064e12ec170872901262b3ca2397a680d71fa41ab815525b60eb416485b500f201aa039c0212c4e0cba037c021065e01b649d800680430c1c197802100da056c3f486a900e660e44b3887f00de0d1cbef800680e701b42bf804d2f6a0ccc2c18a3e80df0cbc036832705be056c35487e900421d243c7806f0c0201341998003067a57d4a6a92890b6a16bc18e84970afe18941b0983905fe11344b4976d0512232a037c3270fd200843a48003067a53540fc8239063901b63d880270b250086010838b007501a60b180d3079d00861c380212311016e1aa805a80bf0fe451f83470b261014320831c80bb5934932966680a311fc636847c809b5fec0034047807a0c9a012c03b05c2413a008c011004901161f28e7d07cd00fe0698003002600ae09293608027004c040402989765c0c2b64027a41e001a010c17b000d007e128864128ba17c40609197292d0066392872908e900569ea82712efe087a008c3a7000f001c00a82a10032191400a4007803200543ed803d00f601e400f800b0006005401283a10fb6006432285af0f7a32a401380070d560264008868701c200a42aa835d256255841ec401f8032005401280110d0e0e941c380e1276d006600a802507421f6c04f80110f1a02b4094805d009a03cc3008007011601d4326868f15ee28fc7228b0c802b00f400a80111686007c58480190e5a2e143998ee9092e05fc0104019802a2d0c00f80190041007e00880d300d10066003801516860044355803f0936155c03640158022005400380190a76130c01e803f01aa16342b7863b01ce00ac8eb809b2d5200d491587ff0e7258cc03d843501b2011a00ec53b26d2007c2d64015808a00440ad80d3009a005439e80073002259c483921d0b0a155c0b1801d00fe04bc2d086011a3a16ba022c15b01a601342ab8084805300440838b22803f125c568401180a2037c02f82350e7a011400891ff0f6600a400f8553020a080a008c011089e0146b1380508023259444980df00be08d439e835f002201bc238808912ca00440378073011a0e1c238889312ce241c4b4891b008a00a402f823500a20ea439482e1012a0dc4329813723ba111a04ac0df00a20d8c9d896db01ba0cd42238517052d023601480df09de017c11a85110a160ea410580dd061501ce037847100220d7c4b2889301be017c11a873d00e60226243855309021c04054800680e701441ce89692502037cb6d811b088e07bc49e860101a604b2037c9651126037c008802907520b842408105090d00464b4804500be08d402880df0f1e0044300806f000e01cc30781330616517498e8487066a092c821407381e2037c02f82350022180401484c312d24a04028816300e619c433980f5088e181418591410e7202ec05582ca80e7058c06980c480df004430085b9088e00a400385b706164c7439c816900be007ca42805929d214ec01f80d3010100464b3890712d2246c06f805f046a1cf400886f10eda1dbc19e815907520d2429485b706161ce42dc84470c9a00a426180510ec613bc288850b01be025419a806f0e4201cc07a816302064ed419183c680e7128c18b406f8b72111c2db830b1bb2040c636800680230ea44b3890700be08d406f873d0e521dbc19e80510022111c4b4928102d224f40f78089090e02340038073049a01bc0698146811b25a448d805106fa0cd40038c6d073a046a044c0df12d24a040088447127a00a412581f7000e01bc0b7807381be)))) (q (q (ReplayFast.packedGroup 6 0x784003804d17f20e7c49d8c2d00de0e3401d8c33124a161c610406f80be1c940038e4100de2242032c7390d3a01c2010c00700be3bd49998027007a004c2bb804d012230143928065199601f467080dd0d3a1ce4010807f0c0201c6997856b290a036cb1f807080ff009c003804d180a1aa402f86870d9a39244948c6122d224ec9068cd680fb1aa430796a70c72252c17b85c480cb126c2bb8cca80bf0d9c02f8007016e01f41c080a10015017e34380070d52017c0268367104652c41c08f3d12a645a4032818f0a76165449d85ad192e2e8c24b83a32f964b8cbe486011906083c653980080cb1a1c02f83672962254c8b4804d2f2e48346ac405f80be009c0268ce7228e334202fc027007a004c2bb804d19cd0106354850d0c32390201bc037060500fe300945d017500ee020873901ba004c01f804d00fe017c05f82db0a761524003803b077605a403240bf8e72031203fc739007e013406e80410026150403f80bf00e632ac4ac8907018203160388091000d030629d800701161d04034407f80fe2f6c2a08cf300da063a05fc5410082004c344962701ba1a8439c803f009a02fc5c88cf300da2e3a05fc73d0e7252c44ac8007120e024405ec06900e10046008810c81770044b6c40a180220282006c011001902de00880ca816b00440fe40b180221622057c011174102b600893228157004460040a78022148204fc0111ca502760088a02813700444ff409980222e9a04bc011077902560088be6811b004466f408b80222f5a044c011190d02160088d6c80ff00445f8407d8022340a03dc011173501e60088cea80eb004461e407380222f7a035c0111b49019e0088c9a80c700446ae405f802210aa02dc011185501660088d84809f00446b2404580222f8a021c0111b4100fe34e80a503d2094c0b18272807713342a884d8804b009426d4035809a0c3a018c04d07ad00b623392ef08ed00962c2845c8043483c350400f802217540038021001e05a4008842108b20b94009804d07aa112c3c9802508621d0c1d5872907ce00b421284bb00621604a83865f11de5bf41b1976d007500b6008801302d205dc012843107561ca422c834302f21a242ca8195006a48ac091813100f600b41ae83c702760acc2f6820f0476107a018c42108b20b9409d842b040a475444a887f120e3ab427b8f1a804b108402683d500c61164212874f09760eac22583e70936019c2c0841f2a0e23b4784938509e5003e008802108b2001c210800f004a018c3998ee90a964e642738079099204fa012c011000e008422c8421001e048c012802d87ce10c41d580131d5a2204441891b129a01146368f1b09e618042948739290a02440384025809a0f541c38025097212ec21285950a7648ac0dd802d01d201cc28e4025870e10c41d584590f263e8c20f8025084a16543af84c30a7648ac0dd802d0a39009627793990331003e1d5804d07aa1e4c27584f9002600c421883e7001e0e1c15681b9036a10942bf80b509761de44638e43007e008c021805a801f0eac218872906861d0c172804d07aa112c3c9868907ce126c007804f037215fc012404f809a0f543c983a3078210ac0cd824b2f9e16542d384251e0e12eca694025893601341ea82ad037206d421285a7016a12ec79d84d30ef1003e1d584310e520d0c3a182e5009a0f543c984eb09f21a24b3d803f084a12ec2c0800f0a6639d40f78025085500c6009804d07aa112c02b87e91dd215fc24b83e7006200bc076819a805f152c774804f005e088403e40318a960544be99327084a1d4c3008a81083d0086003893b00221084010842b0496004c003804d07aa112c3c98689084a12ec02f817702f20eac170863b08621ca43a094d30b6e16e4279841f0e721ca431d839f0d3a02941d9803100e20164089812107de01a41d885df128a0cf40ee88790605017e008842500421084009842b04960eac31d82e1009a0f5425d844b0f2613ac27c868908621ca43a094d3007e008c02183e700b7126c2c08e6d0b4e39ca021c5bd0b7601341ea84eb09f205b40b5855b0fda21040e18ea10b4e2e341f3403f8b7a16ec7558e76804716f42dd8e712f4a3a72010c007076a004402683d5002601ac218802102d2460421283e7004616043738c4f083e230ca2e89290085008602683d508961a24010893b084a541c2c083e680430e74010403b81ba13ca012c8c91236313c1fc8405083e010cb38402387f21014320841e80430eac476890711de246c94796db0c76028420f872923b9004e009802100220f92010c00701f600840ad80d3009a045c1cf803e8043001c07d920f007600840098c1f07021fa40054021800e03ec011807f000e004c07d920f00760084b0f895905c20e046a38725009a34ac3c684bb0e82000449c40238026351c3928687241e00ec63c82e5183e0e04b0f87ad06862564294887b120e0c04b4b98212e42044c69a86011a7a1394a338739244e4e7cabb40218026307a00fc15501a6016c0014013804e009431d801f007600842a0802300260e0417082170ac60e1c5e0873d0f060012009c07500460d9c02f8a3f0076007c5c585fb12ce241c010873d0a8200943d885570ca2001c1cf809100d2020c069801281070d9c49285c101031ce4052807080df1cf419e876b01463bac3438a4480d3) (q (ReplayFast.packedGroup 6 0x244300860f00ca09ba008c00b001e0784000804d00120092007c00b0002009c004800d0e52013405884df0686003ca0f85850b65003e0038091004e0004300860f00ca0bd2004c01100161cf4036801d0046003c010896912ce236400c833d000e0e7c183800b0d5200041bb800909aa5c3c32082990f4500260008505004e11d400c84bb0016160c48d838d0496122467b80a902d605b400485bb002d00260008019001600240234019809a00041c8400f804601b4013804d00161aa400080310032259c2a79797001e00b200cc90700621ca40368011067a001c1cf800b0e7a009c02680010a2a006423384d905c245e403483c702d224940cd8167011e4b9418740198016008c483873d0f1e12ec0688019004612ec000800b009a01b428a979912d2246c46088d90e520044183873d0f1e0b840498029288e0afc0b5816d002e00e401984ff08d601c200bc5bd0096000400b87f3117e229441b857d1d0a1404281805d18da006a010c06d009a002c00080208063001c008833d0ac1008e00e806d00220cf4003839f060e002c39e804d0002119401a83930e521234c008967120e008c266851b2e1e18049bf87a2804700041c987290996131c013847700161cf4003838d04160bec034809101010076036800b0e7a0004304801d091a00040268465001660044b4891b18da01c200ec609004e002c000873b003a1ca4018849905c21a7a00ec60900161cec000848880230004003801d002200d4011872912760e4a008c01d0022001c026800b0002517406186010726145489c40359276109a011c007073e013400580010c125b1438d941f03de0fe42bf85250a29008628a9798803b13bc00880dd010e0044026800b00020374b6d85150a5e507a008c00b004e001c0268001002201b4011801d08ce0e341c88e3f01221ca401a80211c81008e0088027001600040038477071a5e4c1c98e3f12ce1ca417d890701221714010c60100c90076008800b2f2e259c48380070b060e7c492801904960e3425d873d11b2012c4b2921910f625a448d804d007a0244009868900124a8403b85510de21bfc7458e29283e01a40208617010600dc3bd401980161cf40138001000e0bd439c80190122029405e40118016001c026800109b224ec05984cd0b06507c307803b0611003e1c684d880170004013803d001d0006011805f000e01340138021002200744ac839f000224ec01e803b0026002c01f808b00f601143a08674807f00f40098001002200ec02f8007009a009c010801d12b6246c3928959120e0e7c34391dd2db600fc636808480031ab4011805f000e01340138021002200744a9839f0e4a1a1c49d803d002615dc22580010016092c095804906ca3d02005c17d011a000c1e6891f25c20d4c157400180160004095817c8047017c003804d004e0084008801d12b6246c3928959120e0e7c34391dd12a601e403580752db60e04039800107da05a493680132f42018a00ec687266600f4009857700f252c403a401180be1c940118011003a32ac9d88012803b0084011805f12b6246c00e808901ba4ec41378e7d00250076038801d00be1d0c4ac89070022008c0108725000e03742b0833d29de013c65f8058803b017c3a18959120e256c48d88c10022001c01183a300421c943438595245614ec2bc84c30262010c05681db0c0202ec98e8739003a004a021d7cb2f921d7c178851d029a0ce2008c021004e02ac0088023009a017c392868700ce01d405a94b107021eb44ac852910f6241c08483012d2e6084b9081dd0226010c300806b0bba519c39c83f326f24e7491240238042009c026805f0d0e0044030806f004602240538ef512b6000473a40238042009c008806f04961a1c0268061013e017c39288af00b6027404d803d002615dc655804912b605a40118e7480df1a1c0268021004e004403080ab00be1c9404c807b0e8652c41c083430f5a256c4ac8529118221ec483810906021dbcb4b972103ba044c3008045012a45f42ee85db2496519c383873900260fcc33285f71abe0074912406180ce01cc45780748043009c02f873d0042254c8b4854f00fa6004030806f015e0e34c27406f8042254c8b4805f00de1804bcc857f0a9e0e1c00380a105e201fa050c0610042254c8b4807d2f2e017c39e9801004e31ec664407f80c200844a9916900be1cf403e980100de18240138c7f0f910186010895322d201f4bcb805f0e7a600403786090c02001c030945d12763532030c0070042254c02f916900fa1cf4c00979700c25e4c49d8bc480c300844a9916900fa5e5c02f873d3002009c030407d80fe00844a99169004e001c026893b1d8601fc343805f00fa001c026893b014200844a991692f321bd45e340a180fe017c03786090c0200844a99169009a51746bd920d1aa901fe003804d00be01bc3078027120a180403f407d80be01bc3078601004e001c026807d00fe241203ec68700422564483805f0e4a256c48d8007009a254c8b4854f070e4774013807d2f32332c2c3893b19ad01f61c09793186a5b6c5c8406f80be00844a991692f3215fc4ac890712b6246c39e86a90e4a1a1c0ed4021800e017c3928ef500420e0403786010c1e01f40268c3300ff0244032406f80be1c94037807d995601c601e801280df017c77a80210702) (ReplayFast.packedGroup 3 0x25a000c0070002002c354804d004e002423c85070a1211cc006800f087a0e7c0088437071a092c23e878f0b0a1134c1a81d312d2259448e92190b7616f474597a50ad100460008009001e10f4003800b27625b6c23e80130882126cb02893b031d003e00483670016009c000800908f261b44b4891b000e00f4048800f090601943008050801f0004004803d0026002c013847930da259c4b48749060e001c02684731e7e3c2421b84bb0746158416180e5031e530cb23859524550036344807080130024005802700020034394803d00260044bcc896912ce246c483800f0b8a31b42cd400f8016003c0f080070012))) (q (ReplayFast.packedGroup 2 0x24001812500a500260d58198800b0004069800b00120d540b281610b5e00140cc81ab001900160008004801b00040698117004e015404b40098002034c0058247021e00241ae85b5088a007a005c00101a6000a004c15b000300043f4863b004e3ba402b803d000600bc077950b01da03a40cd80150356) (q (ReplayFast.packedGroup 1 0xc00280d306aa0d4c08780b88007000400280030a96055a001c00101a6045c00080d3000616bc015800a8007001c000800502c6034c05c80c7019e) (ReplayFast.packedGroup 0 0x70002000c0b180a30002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37326 : (runProg 6 (evenMask 217) (s37326,get4 s37326 0) p37326).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z199 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [51] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 39] [48] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [48] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 46] [60] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h48 h64 h78 h80 h86 h90 h96 h103 h106 h112
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u94 := (R u96 (R u86 (R u78 Z1540 78) 86) 96)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u112 (R u106 (R u78 Z2387 78) 106) 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37326 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3351,(R Z7094 u64 64),(R u1 Z4 1)⟩,⟨Z942,(R Z4310 u90 90),Z942,Z942⟩,⟨Z1776,(R Z5326 u90 90),Z1776,Z1776⟩,⟨Z2666,(R Z6028 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R u68 Z172 68),Z3577,(R Z7431 u80 80),(R u68 Z172 68)⟩,⟨Z1132,Z4629,Z1132,Z1132⟩,⟨(R Z1975 u110 110),(R Z5460 u103 103),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2752 117),(R Z6302 u80 80),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z405 1),Z3763,(R Z7722 u64 64),(R u1 Z405 1)⟩,⟨Z1311,(R (R Z4947 u15 15) u90 90),Z1311,Z1311⟩,⟨Z2212,Z5584,Z2212,Z2212⟩,⟨(R u57 Z2928 57),Z6498,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z632 78),Z3962,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1507,(R Z5053 u15 15),Z1507,Z1507⟩,⟨Z2412,Z5804,Z2412,Z2412⟩,⟨Z3099,(R Z6730 u64 64),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3388,Z7204,(R u65 Z26 65)⟩,⟨(R u4 Z973 4),Z4373,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1825 4),(R (R Z5365 u90 90) u103 103),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2692,Z6094,Z2692,Z2692⟩⟩,⟨⟨Z228,Z3606,(R (R Z7478 u64 64) u80 80),Z228⟩,⟨Z1172,Z4690,Z1172,Z1172⟩,⟨Z2040,Z5496,Z2040,Z2040⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z6337 u80 80),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z3803,(R (R Z7767 u64 64) u94 94),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1377,(R (R Z4968 u15 15) u103 103),Z1377,Z1377⟩,⟨Z2238,Z5679,Z2238,Z2238⟩,⟨(R u121 Z2945 121),(R Z6545 u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z742,(R Z4089 u15 15),Z742,Z742⟩,⟨(R u96 Z1586 96),(R Z5211 u103 103),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R Z2453 u103 103),Z5827,(R Z2453 u103 103),(R Z2453 u103 103)⟩,⟨(R Z3180 u64 64),Z6861,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3469,(R Z7250 u94 94),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1012 68),Z4481,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1862 68),(R Z5404 u90 90),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2714,(R Z6166 u64 64),Z2714,Z2714⟩⟩,⟨⟨Z315,Z3675,(R Z7560 u64 64),Z315⟩,⟨(R u86 Z1209 86),Z4716,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R u57 Z2102 57),Z5528,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2843 117),Z6394,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z544,Z3854,Z7821,Z544⟩,⟨Z1397,(R Z5000 u15 15),Z1397,Z1397⟩,⟨(R u106 Z2272 106),Z5703,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u57 Z3002 57),(R Z6585 u110 110),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),Z4200,(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R u96 Z1639 96),Z5255,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5862,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3258,(R Z6931 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3501,(R Z7304 u80 80),(R u4 Z151 4)⟩,⟨(R u117 Z1069 117),(R Z4538 u103 103),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1937,Z5423,Z1937,Z1937⟩,⟨(R u53 Z2735 53),Z6242,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3727,(R (R Z7651 u64 64) u94 94),(R u4 Z352 4)⟩,⟨(R u57 Z1242 57),(R Z4925 u15 15),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2182 106),Z5560,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2905,Z6450,Z2905,Z2905⟩⟩,⟨⟨(R u68 Z586 68),Z3880,(R (R Z7851 u64 64) u110 110),(R u68 Z586 68)⟩,⟨Z1448,(R Z5030 u15 15),Z1448,Z1448⟩,⟨Z2308,(R Z5740 u103 103),Z2308,Z2308⟩,⟨(R u121 Z3040 121),(R Z6652 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R Z887 u22 22),(R Z4267 u90 90),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1706,Z5301,Z1706,Z1706⟩,⟨Z2613,Z5966,Z2613,Z2613⟩,⟨(R u96 Z3305 96),Z7019,(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3357,(R (R Z7136 u64 64) u94 94),(R u1 Z10 1)⟩,⟨Z950,Z4324,Z950,Z950⟩,⟨Z1788,(R Z5337 u90 90),Z1788,Z1788⟩,⟨Z2671,Z6046,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z176 1),Z3583,(R (R Z7443 u64 64) u80 80),(R u1 Z176 1)⟩,⟨Z1141,Z4644,Z1141,Z1141⟩,⟨Z1984,Z5475,Z1984,Z1984⟩,⟨(R u53 Z2756 53),(R (R Z6310 u80 80) u94 94),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3780,(R Z7732 u64 64),(R u65 Z427 65)⟩,⟨Z1346,(R (R Z4951 u15 15) u90 90),Z1346,Z1346⟩,⟨Z2222,(R Z5655 u103 103),Z2222,Z2222⟩,⟨(R u121 Z2932 121),Z6510,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z637,(R (R Z4057 u15 15) u90 90),Z637,Z637⟩,⟨Z1564,(R Z5194 u90 90),Z1564,Z1564⟩,⟨(R (R Z2423 u15 15) u48 48),Z5809,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3103,(R Z6778 u64 64),Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3415,Z7221,(R u65 Z30 65)⟩,⟨(R u4 Z982 4),Z4388,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1833 4),(R (R Z5371 u90 90) u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2697,(R Z6110 u80 80),Z2697,Z2697⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3632,(R (R (R Z7485 u64 64) u80 80) u110 110),(R (R Z254 u14 14) u22 22)⟩,⟨Z1177,Z4695,Z1177,Z1177⟩,⟨(R Z2055 u48 48),Z5502,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u53 Z2808 53),(R Z6342 u80 80),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z515 u15 15),Z3826,(R (R Z7793 u64 64) u110 110),(R Z515 u15 15)⟩,⟨Z1384,(R Z4974 u15 15),Z1384,Z1384⟩,⟨Z2242,Z5685,Z2242,Z2242⟩,⟨(R u57 Z2950 57),(R Z6557 u94 94),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z746,(R Z4101 u15 15),Z746,Z746⟩,⟨Z1590,Z5223,Z1590,Z1590⟩,⟨(R u112 Z2497 112),Z5833,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨(R Z3205 u110 110),(R Z6877 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3473,(R Z7264 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1023,Z4496,Z1023,Z1023⟩,⟨(R u53 Z1874 53),(R Z5408 u90 90),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2718,Z6182,Z2718,Z2718⟩⟩,⟨⟨(R Z330 u103 103),Z3684,(R Z7578 u94 94),(R Z330 u103 103)⟩,⟨(R u96 Z1213 96),Z4721,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5533 u103 103),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2859,Z6406,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z551 4),Z3861,(R (R Z7829 u64 64) u110 110),(R u4 Z551 4)⟩,⟨Z1409,(R (R Z5006 u15 15) u103 103),Z1409,Z1409⟩,⟨(R u112 (R u106 Z2279 106) 112),Z5707,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨(R u57 Z3012 57),Z6602,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z4224,(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R u96 (R Z1654 u94 94) 96),(R Z5264 u103 103),(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨Z2576,Z5866,Z2576,Z2576⟩,⟨Z3263,(R Z6943 u80 80),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3539,(R Z7342 u64 64),(R u4 Z155 4)⟩,⟨(R u86 Z1114 86),(R Z4548 u103 103),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1945,Z5430,Z1945,Z1945⟩,⟨(R u117 Z2739 117),Z6262,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3733,Z7675,(R u68 Z367 68)⟩,⟨(R u121 Z1276 121),(R Z4932 u15 15),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u106 Z2186 106),Z5564,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2909,Z6462,Z2909,Z2909⟩⟩,⟨⟨Z599,Z3884,Z599,Z599⟩,⟨Z1455,(R Z5034 u15 15),Z1455,Z1455⟩,⟨Z2321,(R Z5744 u103 103),Z2321,Z2321⟩,⟨Z3066,(R Z6670 u64 64),Z3066,Z3066⟩⟩,⟨⟨(R u86 Z897 86),(R Z4284 u90 90),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R Z1736 u42 42),Z5307,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2639,Z5982,Z2639,Z2639⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7026 u64 64),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3373,(R Z7172 u64 64),(R u1 Z14 1)⟩,⟨Z958,Z4348,Z958,Z958⟩,⟨Z1805,(R Z5354 u90 90),Z1805,Z1805⟩,⟨Z2679,(R Z6061 u94 94),Z2679,Z2679⟩⟩,⟨⟨Z199,Z3589,(R Z7458 u80 80),Z199⟩,⟨Z1156,Z4676,Z1156,Z1156⟩,⟨Z1998,Z5482,Z1998,Z1998⟩,⟨(R u117 Z2780 117),(R Z6318 u80 80),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z436,Z3789,(R Z7751 u94 94),Z436⟩,⟨Z1363,(R Z4957 u15 15),Z1363,Z1363⟩,⟨Z2228,(R Z5660 u103 103),Z2228,Z2228⟩,⟨(R u121 Z2936 121),(R Z6530 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z651,(R Z4064 u15 15),Z651,Z651⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z5200 u90 90),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u112 Z2431 112),Z5813,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6805 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3422,(R Z7238 u94 94),(R u65 Z34 65)⟩,⟨(R u4 Z989 4),Z4402,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1838 4),(R Z5388 u90 90),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2701,Z6126,Z2701,Z2701⟩⟩,⟨⟨(R u78 Z269 78),Z3639,(R Z7500 u64 64),(R u78 Z269 78)⟩,⟨Z1181,Z4701,Z1181,Z1181⟩,⟨(R u112 Z2071 112),Z5506,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u53 Z2818 53),Z6350,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z526,Z3830,Z7801,Z526⟩,⟨Z1388,(R Z4978 u15 15),Z1388,Z1388⟩,⟨(R (R Z2264 u42 42) u48 48),Z5695,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u121 Z2974 121),(R (R Z6565 u64 64) u94 94),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z750,(R Z4113 u15 15),Z750,Z750⟩,⟨Z1594,Z5229,Z1594,Z1594⟩,⟨(R u112 (R (R Z2504 u80 80) u110 110) 112),Z5837,(R u112 (R (R Z2504 u80 80) u110 110) 112),(R u112 (R (R Z2504 u80 80) u110 110) 112)⟩,⟨Z3211,Z6898,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3488,(R Z7277 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z4507,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u117 Z1905 117),(R Z5412 u90 90),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2724 53),Z6197,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3691,(R Z7604 u64 64),(R u4 Z335 4)⟩,⟨(R u86 Z1221 86),Z4727,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u121 Z2126 121),(R Z5539 u103 103),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2882,Z6418,Z2882,Z2882⟩⟩,⟨⟨(R u4 Z560 4),Z3868,(R (R Z7839 u64 64) u110 110),(R u4 Z560 4)⟩,⟨(R Z1420 u32 32),(R (R Z5010 u15 15) u103 103),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u106 Z2284 106),(R Z5723 u103 103),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u121 Z3026 121),Z6618,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4240,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 (R (R Z1658 u80 80) u94 94) 96),Z5277,(R u96 (R (R Z1658 u80 80) u94 94) 96),(R u96 (R (R Z1658 u80 80) u94 94) 96)⟩,⟨Z2585,Z5870,Z2585,Z2585⟩,⟨Z3295,(R Z6970 u64 64),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3546,(R Z7397 u64 64),(R u68 Z160 68)⟩,⟨(R (R u86 Z1123 86) u94 94),Z4601,(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨Z1951,Z5448,Z1951,Z1951⟩,⟨(R u117 Z2743 117),(R Z6277 u110 110),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z384 u80 80),Z3739,(R Z7686 u64 64),(R Z384 u80 80)⟩,⟨(R Z1282 u90 90),(R Z4936 u15 15),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2191,Z5576,Z2191,Z2191⟩,⟨(R u57 Z2916 57),Z6486,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z3910 u90 90),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1472,(R Z5045 u15 15),Z1472,Z1472⟩,⟨(R Z2345 u110 110),(R Z5748 u103 103),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3075 u64 64),(R (R Z6697 u64 64) u110 110),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z922,(R Z4293 u90 90),Z922,Z922⟩,⟨(R u106 Z1749 106),Z5311,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2649,Z5994,Z2649,Z2649⟩,⟨Z3321,(R Z7035 u64 64),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3382,(R Z7196 u80 80),(R u65 Z20 65)⟩,⟨Z967,Z4360,Z967,Z967⟩,⟨(R Z1816 u103 103),(R Z5359 u90 90),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2684,Z6074,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z213 65),Z3595,(R (R Z7473 u64 64) u80 80),(R u65 Z213 65)⟩,⟨Z1162,Z4684,Z1162,Z1162⟩,⟨Z2031,Z5486,Z2031,Z2031⟩,⟨(R u117 Z2784 117),(R Z6328 u80 80),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z464 u42 42),Z3797,(R Z7760 u94 94),(R Z464 u42 42)⟩,⟨Z1370,(R Z4963 u15 15),Z1370,Z1370⟩,⟨Z2234,Z5675,Z2234,Z2234⟩,⟨(R u121 Z2940 121),(R Z6537 u94 94),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R (R (R u78 Z701 78) u80 80) u94 94) u110 110),(R Z4073 u15 15),(R (R (R (R u78 Z701 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z701 78) u80 80) u94 94) u110 110)⟩,⟨(R u96 Z1582 96),(R Z5206 u90 90),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2439,Z5823,Z2439,Z2439⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6828 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3428,Z7245,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1004 68),Z4416,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1854 68),(R Z5394 u90 90),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2706,Z6142,Z2706,Z2706⟩⟩,⟨⟨(R Z302 u15 15),Z3645,(R Z7538 u64 64),(R Z302 u15 15)⟩,⟨(R (R Z1204 u22 22) u32 32),Z4707,(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨Z2083,Z5523,Z2083,Z2083⟩,⟨(R u53 Z2822 53),Z6366,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z538,Z3837,(R (R Z7814 u64 64) u110 110),Z538⟩,⟨Z1392,(R Z4996 u15 15),Z1392,Z1392⟩,⟨(R (R Z2268 u42 42) u48 48),Z5699,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6574,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R Z754 u80 80),(R Z4119 u15 15),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1598,Z5233,Z1598,Z1598⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5858,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R Z3235 u64 64),Z6911,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3495,(R Z7286 u64 64),(R u4 Z146 4)⟩,⟨(R u117 Z1062 117),(R Z4524 u103 103),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1919 u103 103),(R Z5416 u90 90),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2728 53),(R Z6218 u110 110),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3719,(R Z7626 u64 64),(R u4 Z345 4)⟩,⟨(R u96 Z1226 96),Z4732,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u106 Z2171 106),Z5554,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2891,(R Z6434 u110 110),Z2891,Z2891⟩⟩,⟨⟨(R u4 Z566 4),Z3876,(R (R Z7845 u64 64) u110 110),(R u4 Z566 4)⟩,⟨(R u96 Z1438 96),(R Z5025 u15 15),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2296,(R Z5729 u103 103),Z2296,Z2296⟩,⟨(R u121 Z3036 121),(R Z6638 u110 110),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4252,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1689 65),Z5288,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2607,Z5946,Z2607,Z2607⟩,⟨(R u96 Z3299 96),(R (R Z7000 u64 64) u94 94),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3564,(R (R Z7410 u64 64) u80 80),(R u68 Z168 68)⟩,⟨(R (R u86 Z1127 86) u94 94),Z4613,(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨Z1966,Z5453,Z1966,Z1966⟩,⟨(R u117 Z2748 117),(R Z6290 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3749,(R Z7711 u64 64),(R u1 Z398 1)⟩,⟨Z1300,(R (R (R Z4941 u15 15) u90 90) u103 103),Z1300,Z1300⟩,⟨Z2198,Z5580,Z2198,Z2198⟩,⟨(R u57 Z2921 57),(R Z6492 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z627 78),Z3938,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R Z1496 u94 94),(R Z5049 u15 15),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),(R Z5752 u103 103),(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨Z3094,(R Z6706 u64 64),Z3094,Z3094⟩⟩,⟨⟨Z935,(R Z4304 u90 90),Z935,Z935⟩,⟨Z1765,(R Z5319 u90 90),Z1765,Z1765⟩,⟨Z2661,Z6010,Z2661,Z2661⟩,⟨Z3331,(R Z7071 u80 80),Z3331,Z3331⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3352,(R Z7106 u64 64),(R u1 Z5 1)⟩,⟨Z943,(R Z4311 u90 90),Z943,Z943⟩,⟨Z1777,(R Z5328 u90 90),Z1777,Z1777⟩,⟨Z2667,Z6030,Z2667,Z2667⟩⟩,⟨⟨(R u68 Z173 68),Z3579,(R (R Z7433 u64 64) u80 80),(R u68 Z173 68)⟩,⟨Z1134,Z4632,Z1134,Z1134⟩,⟨(R Z1976 u110 110),(R Z5461 u103 103),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2753,(R Z6305 u80 80),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z415 65),Z3775,Z7724,(R u65 Z415 65)⟩,⟨Z1312,(R (R Z4948 u15 15) u90 90),Z1312,Z1312⟩,⟨Z2215,Z5585,Z2215,Z2215⟩,⟨(R u57 Z2929 57),Z6502,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z633 78),Z3966,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R (R Z1521 u14 14) u22 22) u32 32),(R Z5054 u15 15),(R (R (R Z1521 u14 14) u22 22) u32 32),(R (R (R Z1521 u14 14) u22 22) u32 32)⟩,⟨Z2413,Z5805,Z2413,Z2413⟩,⟨Z3100,(R Z6747 u64 64),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3390,(R Z7205 u94 94),(R u65 Z27 65)⟩,⟨(R u4 Z976 4),Z4376,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1827 4),(R (R Z5367 u90 90) u103 103),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2693,(R Z6098 u64 64),Z2693,Z2693⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3609,(R Z7480 u80 80),(R (R Z249 u14 14) u22 22)⟩,⟨Z1174,Z4691,Z1174,Z1174⟩,⟨Z2042,Z5497,Z2042,Z2042⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z6338 u80 80),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨Z493,Z3805,(R (R Z7768 u64 64) u94 94),Z493⟩,⟨Z1378,(R Z4970 u15 15),Z1378,Z1378⟩,⟨Z2239,Z5682,Z2239,Z2239⟩,⟨Z2946,(R Z6546 u94 94),Z2946,Z2946⟩⟩,⟨⟨Z743,(R Z4091 u15 15),Z743,Z743⟩,⟨(R u96 Z1587 96),Z5219,(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R u112 Z2485 112),Z5830,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨(R Z3181 u64 64),(R Z6862 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3470,(R Z7252 u94 94),Z88⟩,⟨(R u68 Z1013 68),Z4483,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1863 68),(R Z5405 u90 90),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2715,Z6170,Z2715,Z2715⟩⟩,⟨⟨Z321,Z3680,(R Z7565 u64 64),Z321⟩,⟨(R u96 (R u86 Z1210 86) 96),Z4717,(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5529,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u117 Z2845 117),(R Z6398 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z545,Z3858,(R Z7822 u64 64),Z545⟩,⟨Z1398,(R Z5001 u15 15),Z1398,Z1398⟩,⟨(R u112 Z2273 112),Z5704,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u57 Z3003 57),Z6594,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),Z4208,(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R u96 Z1641 96),Z5256,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5863,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3259,(R Z6934 u80 80),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3503,(R (R Z7306 u64 64) u80 80),(R u4 Z152 4)⟩,⟨(R u86 Z1103 86),(R Z4540 u103 103),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1938,Z5425,Z1938,Z1938⟩,⟨(R u53 Z2736 53),Z6246,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3729,(R Z7659 u64 64),(R u4 Z353 4)⟩,⟨(R u57 Z1244 57),(R (R Z4926 u15 15) u103 103),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R u106 Z2183 106) u110 110),Z5561,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨Z2906,(R Z6453 u94 94),Z2906,Z2906⟩⟩,⟨⟨(R u68 Z587 68),Z3881,(R Z7852 u64 64),(R u68 Z587 68)⟩,⟨Z1449,(R Z5031 u15 15),Z1449,Z1449⟩,⟨Z2313,(R Z5741 u103 103),Z2313,Z2313⟩,⟨(R u121 Z3041 121),(R Z6658 u110 110),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z888,(R Z4268 u90 90),Z888,Z888⟩,⟨Z1712,Z5302,Z1712,Z1712⟩,⟨Z2623,(R Z5970 u80 80),Z2623,Z2623⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7021 u64 64),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3359,Z7155,(R u1 Z11 1)⟩,⟨Z952,(R Z4328 u103 103),Z952,Z952⟩,⟨Z1789,(R Z5338 u90 90),Z1789,Z1789⟩,⟨Z2673,Z6050,Z2673,Z2673⟩⟩,⟨⟨(R u1 Z180 1),Z3585,(R (R (R Z7449 u80 80) u94 94) u110 110),(R u1 Z180 1)⟩,⟨Z1146,Z4648,Z1146,Z1146⟩,⟨Z1986,Z5476,Z1986,Z1986⟩,⟨(R u53 Z2758 53),(R Z6313 u80 80),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3784,(R (R Z7740 u64 64) u94 94),(R u65 Z428 65)⟩,⟨Z1347,(R Z4952 u15 15),Z1347,Z1347⟩,⟨Z2224,(R Z5657 u103 103),Z2224,Z2224⟩,⟨(R u121 Z2933 121),(R Z6518 u110 110),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z638,(R (R Z4059 u15 15) u90 90),Z638,Z638⟩,⟨Z1566,(R Z5196 u90 90),Z1566,Z1566⟩,⟨(R (R Z2425 u15 15) u48 48),Z5810,(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,⟨Z3104,(R Z6787 u80 80),Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3417,(R Z7226 u64 64),(R u65 Z31 65)⟩,⟨(R u4 Z984 4),Z4392,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1834 4),(R (R Z5372 u90 90) u103 103),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2698,Z6114,Z2698,Z2698⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3633,(R Z7486 u80 80),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1178,Z4696,Z1178,Z1178⟩,⟨(R Z2056 u48 48),Z5503,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u53 Z2809 53),(R (R Z6345 u64 64) u80 80),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z517,Z3827,(R Z7795 u64 64),Z517⟩,⟨Z1385,(R Z4975 u15 15),Z1385,Z1385⟩,⟨Z2250,Z5686,Z2250,Z2250⟩,⟨(R u57 Z2951 57),(R Z6558 u94 94),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z747,(R Z4104 u15 15),Z747,Z747⟩,⟨Z1591,(R Z5224 u103 103),Z1591,Z1591⟩,⟨(R u112 (R Z2501 u110 110) 112),Z5834,(R u112 (R Z2501 u110 110) 112),(R u112 (R Z2501 u110 110) 112)⟩,⟨(R Z3206 u94 94),(R (R Z6880 u64 64) u110 110),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3475,Z7272,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1038 53),Z4500,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1879 53),(R Z5409 u90 90),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2721 53),Z6186,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z332 u103 103),Z3686,(R Z7587 u64 64),(R Z332 u103 103)⟩,⟨(R u96 Z1216 96),Z4723,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u121 Z2121 121),(R Z5534 u103 103),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2878,(R Z6409 u94 94),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z554 4),Z3862,(R Z7831 u64 64),(R u4 Z554 4)⟩,⟨Z1410,(R (R Z5007 u15 15) u103 103),Z1410,Z1410⟩,⟨(R u112 (R u106 Z2280 106) 112),(R Z5719 u103 103),(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨(R u57 Z3013 57),Z6606,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z811,Z4232,Z811,Z811⟩,⟨(R u96 (R (R Z1655 u80 80) u94 94) 96),(R Z5265 u103 103),(R u96 (R (R Z1655 u80 80) u94 94) 96),(R u96 (R (R Z1655 u80 80) u94 94) 96)⟩,⟨Z2577,Z5867,Z2577,Z2577⟩,⟨Z3292,(R Z6944 u80 80),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3540,(R Z7352 u64 64),(R u4 Z156 4)⟩,⟨(R u86 Z1115 86),(R Z4552 u103 103),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z1947,(R Z5443 u103 103),Z1947,Z1947⟩,⟨(R u117 Z2740 117),Z6266,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3735,(R Z7677 u64 64),(R u68 Z372 68)⟩,⟨(R u121 Z1277 121),(R Z4933 u15 15),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R u106 Z2187 106) u110 110),Z5565,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z2910,Z6466,Z2910,Z2910⟩⟩,⟨⟨Z618,Z3885,Z618,Z618⟩,⟨Z1469,(R Z5035 u15 15),Z1469,Z1469⟩,⟨Z2336,(R Z5745 u103 103),Z2336,Z2336⟩,⟨Z3072,(R Z6688 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u86 Z903 86),(R Z4290 u90 90),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R Z1737 u42 42),Z5308,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2645,Z5986,Z2645,Z2645⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7030 u64 64),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3375,(R Z7187 u64 64),(R u1 Z15 1)⟩,⟨Z961,Z4349,Z961,Z961⟩,⟨(R Z1813 u103 103),(R Z5355 u90 90),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2680,(R Z6062 u94 94),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z202 65),Z3591,(R (R Z7460 u64 64) u80 80),(R u65 Z202 65)⟩,⟨Z1158,Z4679,Z1158,Z1158⟩,⟨Z2001,Z5483,Z2001,Z2001⟩,⟨(R u117 Z2781 117),(R Z6322 u80 80),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z440,Z3792,(R (R Z7753 u64 64) u94 94),Z440⟩,⟨Z1364,(R Z4958 u15 15),Z1364,Z1364⟩,⟨Z2230,(R Z5661 u103 103),Z2230,Z2230⟩,⟨(R u121 Z2937 121),(R Z6532 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4065 u15 15),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R Z1578 u15 15) u32 32),(R Z5202 u90 90),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R u112 Z2433 112),Z5814,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6817 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3424,Z7241,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z990 4),Z4404,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1848 68),(R Z5391 u90 90),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2703,(R Z6129 u94 94),Z2703,Z2703⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z3641,(R Z7511 u64 64),(R u86 (R u78 Z274 78) 86)⟩,⟨Z1182,Z4704,Z1182,Z1182⟩,⟨(R u112 Z2073 112),Z5507,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u53 Z2819 53),Z6358,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z529,Z3832,Z7806,Z529⟩,⟨Z1389,(R (R Z4991 u15 15) u103 103),Z1389,Z1389⟩,⟨(R (R Z2265 u42 42) u48 48),Z5696,(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R Z6566 u64 64) u94 94),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z751,(R Z4115 u15 15),Z751,Z751⟩,⟨Z1595,Z5230,Z1595,Z1595⟩,⟨(R u112 (R Z2505 u80 80) 112),Z5854,(R u112 (R Z2505 u80 80) 112),(R u112 (R Z2505 u80 80) 112)⟩,⟨(R Z3232 u64 64),(R Z6900 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3489,Z7278,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z4508,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u117 Z1907 117),(R Z5413 u90 90),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2725 53),Z6202,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3692,(R Z7617 u64 64),(R u4 Z339 4)⟩,⟨(R u96 (R u86 Z1222 86) 96),Z4728,(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨(R u121 Z2128 121),(R Z5540 u103 103),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2883 u64 64),Z6422,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),Z3873,Z7840,(R u4 Z561 4)⟩,⟨(R u96 Z1425 96),(R (R Z5011 u15 15) u103 103),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u112 Z2285 112),(R Z5726 u103 103),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u121 Z3027 121),Z6622,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4244,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1659,Z5282,Z1659,Z1659⟩,⟨Z2598,Z5871,Z2598,Z2598⟩,⟨(R u112 Z3296 112),Z6976,(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3547,(R Z7400 u80 80),(R u68 Z161 68)⟩,⟨(R (R u86 Z1124 86) u94 94),Z4604,(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨Z1954,Z5450,Z1954,Z1954⟩,⟨(R u117 Z2744 117),Z6281,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z387,Z3741,(R Z7687 u64 64),Z387⟩,⟨Z1289,(R (R Z4937 u15 15) u90 90),Z1289,Z1289⟩,⟨Z2193,Z5577,Z2193,Z2193⟩,⟨(R u57 Z2917 57),(R Z6489 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z3914,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1473,(R Z5046 u15 15),Z1473,Z1473⟩,⟨(R Z2346 u110 110),(R Z5749 u103 103),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R Z3077 u64 64),(R (R Z6698 u64 64) u110 110),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z924,(R Z4296 u90 90),Z924,Z924⟩,⟨(R u106 Z1752 106),Z5312,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2658,Z5998,Z2658,Z2658⟩,⟨Z3323,(R Z7036 u64 64),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3384,(R Z7197 u80 80),(R u65 Z21 65)⟩,⟨Z968,Z4364,Z968,Z968⟩,⟨(R Z1817 u103 103),(R Z5360 u90 90),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2689,Z6078,Z2689,Z2689⟩⟩,⟨⟨(R u65 Z214 65),Z3596,(R Z7474 u80 80),(R u65 Z214 65)⟩,⟨Z1163,Z4686,Z1163,Z1163⟩,⟨Z2033,Z5487,Z2033,Z2033⟩,⟨(R u117 Z2785 117),(R Z6330 u80 80),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z3799,(R (R Z7762 u64 64) u94 94),(R (R Z466 u14 14) u42 42)⟩,⟨Z1372,(R Z4964 u15 15),Z1372,Z1372⟩,⟨Z2235,Z5676,Z2235,Z2235⟩,⟨(R u121 Z2942 121),(R Z6538 u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R (R (R u78 Z702 78) u80 80) u94 94) u110 110),(R Z4076 u15 15),(R (R (R (R u78 Z702 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z702 78) u80 80) u94 94) u110 110)⟩,⟨(R u96 Z1583 96),(R Z5207 u90 90),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2440,Z5824,Z2440,Z2440⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6838 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3430,Z7246,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1006 68),Z4420,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1857 68),(R Z5395 u90 90),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2709,Z6146,Z2709,Z2709⟩⟩,⟨⟨(R Z303 u15 15),Z3647,(R Z7545 u64 64),(R Z303 u15 15)⟩,⟨(R Z1205 u22 22),Z4708,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u57 Z2095 57),Z5524,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2833 117),Z6370,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z540,Z3839,(R Z7817 u64 64),Z540⟩,⟨Z1393,(R Z4997 u15 15),Z1393,Z1393⟩,⟨(R u112 (R u106 Z2269 106) 112),Z5700,(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨Z2999,Z6577,Z2999,Z2999⟩⟩,⟨⟨(R Z755 u80 80),(R Z4120 u15 15),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨Z1599,Z5234,Z1599,Z1599⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5859,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3237,Z6912,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3496,(R (R Z7289 u64 64) u110 110),(R u4 Z147 4)⟩,⟨(R u117 Z1064 117),(R Z4532 u103 103),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1924,(R Z5417 u90 90),Z1924,Z1924⟩,⟨(R u53 Z2729 53),Z6226,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3721,(R Z7631 u64 64),(R u4 Z346 4)⟩,⟨(R u96 Z1228 96),(R (R Z4921 u15 15) u90 90),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u106 Z2176 106),Z5556,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2902,Z6438,Z2902,Z2902⟩⟩,⟨⟨(R u68 Z574 68),Z3877,(R Z7847 u64 64),(R u68 Z574 68)⟩,⟨(R u96 Z1439 96),(R Z5026 u15 15),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2299,(R Z5730 u103 103),Z2299,Z2299⟩,⟨(R u121 Z3037 121),Z6646,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z859,(R Z4256 u90 90),Z859,Z859⟩,⟨(R u65 Z1692 65),Z5289,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2608,Z5954,Z2608,Z2608⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7008 u64 64),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3566,(R Z7420 u80 80),(R u68 Z169 68)⟩,⟨(R (R u86 Z1128 86) u94 94),Z4615,(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨(R Z1971 u110 110),(R Z5455 u103 103),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2749 117),(R Z6293 u80 80),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z401 1),Z3753,Z7713,(R u1 Z401 1)⟩,⟨Z1302,(R (R Z4943 u15 15) u90 90),Z1302,Z1302⟩,⟨Z2204,Z5581,Z2204,Z2204⟩,⟨(R u57 Z2922 57),(R Z6493 u94 94),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z628 78),Z3942,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R Z1497 u94 94),(R Z5050 u15 15),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),Z5791,(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,⟨Z3095,(R Z6710 u64 64),Z3095,Z3095⟩⟩,⟨⟨Z938,(R Z4305 u90 90),Z938,Z938⟩,⟨Z1770,(R Z5321 u90 90),Z1770,Z1770⟩,⟨Z2662,Z6018,Z2662,Z2662⟩,⟨Z3337,(R (R Z7072 u80 80) u94 94),Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3353,(R Z7117 u64 64),(R u1 Z8 1)⟩,⟨Z945,(R Z4312 u90 90),Z945,Z945⟩,⟨Z1782,(R Z5332 u90 90),Z1782,Z1782⟩,⟨Z2668,Z6034,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z174 68),Z3581,(R (R Z7434 u80 80) u94 94),(R u68 Z174 68)⟩,⟨Z1135,Z4636,Z1135,Z1135⟩,⟨Z1981,(R Z5462 u103 103),Z1981,Z1981⟩,⟨(R u53 Z2754 53),(R Z6306 u80 80),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3776,(R Z7726 u64 64),(R u65 Z418 65)⟩,⟨Z1313,(R (R Z4949 u15 15) u90 90),Z1313,Z1313⟩,⟨Z2219,Z5586,Z2219,Z2219⟩,⟨(R u121 Z2930 121),Z6506,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z634 78),Z3970,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R (R Z1526 u14 14) u22 22) u32 32),(R Z5055 u15 15),(R (R (R Z1526 u14 14) u22 22) u32 32),(R (R (R Z1526 u14 14) u22 22) u32 32)⟩,⟨Z2415,Z5806,Z2415,Z2415⟩,⟨Z3101,Z6758,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3412,(R Z7214 u64 64),(R u65 Z28 65)⟩,⟨(R u4 Z978 4),(R Z4377 u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1828 4),(R (R Z5369 u90 90) u103 103),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2694,(R Z6100 u64 64),Z2694,Z2694⟩⟩,⟨⟨(R Z250 u14 14),Z3613,(R Z7481 u80 80),(R Z250 u14 14)⟩,⟨Z1175,Z4692,Z1175,Z1175⟩,⟨Z2046,Z5498,Z2046,Z2046⟩,⟨Z2806,(R Z6339 u80 80),Z2806,Z2806⟩⟩,⟨⟨Z503,Z3806,(R Z7781 u64 64),Z503⟩,⟨Z1379,(R Z4971 u15 15),Z1379,Z1379⟩,⟨Z2240,Z5683,Z2240,Z2240⟩,⟨(R u57 Z2947 57),(R Z6549 u94 94),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z744,(R Z4092 u15 15),Z744,Z744⟩,⟨(R u96 Z1588 96),Z5220,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u112 Z2486 112),Z5831,(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨(R Z3182 u64 64),(R Z6868 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3471,(R Z7254 u94 94),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1015 68),Z4492,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1864 68),(R Z5406 u90 90),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2716,(R Z6174 u80 80),Z2716,Z2716⟩⟩,⟨⟨Z328,Z3682,(R Z7566 u64 64),Z328⟩,⟨(R u86 Z1211 86),Z4719,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5530,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u117 Z2847 117),(R Z6400 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z546,Z3859,(R Z7826 u64 64),Z546⟩,⟨Z1403,(R (R Z5003 u15 15) u103 103),Z1403,Z1403⟩,⟨(R u112 Z2274 112),Z5705,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u57 Z3010 57),(R Z6597 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R Z4212 u103 103),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R u96 Z1650 96),(R Z5259 u103 103),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5864,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3260,(R Z6935 u80 80),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3505,(R Z7319 u64 64),(R u4 Z153 4)⟩,⟨(R u86 Z1105 86),(R Z4544 u103 103),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1939,Z5426,Z1939,Z1939⟩,⟨(R u117 Z2737 117),(R Z6253 u94 94),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3730,(R Z7666 u64 64),(R u68 Z361 68)⟩,⟨(R u57 Z1248 57),(R Z4928 u15 15),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u106 Z2184 106) u110 110),Z5562,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨Z2907,(R Z6454 u94 94),Z2907,Z2907⟩⟩,⟨⟨(R u68 Z592 68),Z3882,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1450,(R Z5032 u15 15),Z1450,Z1450⟩,⟨Z2316,(R Z5742 u103 103),Z2316,Z2316⟩,⟨Z3052,Z6662,Z3052,Z3052⟩⟩,⟨⟨(R Z889 u22 22),(R (R Z4272 u90 90) u103 103),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z1734 u42 42),Z5304,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2634,Z5974,Z2634,Z2634⟩,⟨(R u112 Z3307 112),(R Z7023 u110 110),(R u112 Z3307 112),(R u112 Z3307 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3363,Z7160,(R u1 Z12 1)⟩,⟨Z954,Z4336,Z954,Z954⟩,⟨Z1791,(R Z5339 u90 90),Z1791,Z1791⟩,⟨Z2674,Z6054,Z2674,Z2674⟩⟩,⟨⟨(R u1 Z186 1),Z3586,(R (R Z7450 u80 80) u94 94),(R u1 Z186 1)⟩,⟨Z1151,Z4673,Z1151,Z1151⟩,⟨Z1990,Z5478,Z1990,Z1990⟩,⟨(R u53 Z2759 53),(R Z6314 u80 80),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3786,(R (R Z7747 u64 64) u94 94),(R u65 Z430 65)⟩,⟨Z1349,(R Z4954 u15 15),Z1349,Z1349⟩,⟨Z2225,(R Z5658 u103 103),Z2225,Z2225⟩,⟨(R u121 Z2934 121),Z6521,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z640,(R (R Z4060 u15 15) u90 90),Z640,Z640⟩,⟨Z1568,(R (R Z5197 u90 90) u103 103),Z1568,Z1568⟩,⟨(R u112 Z2428 112),Z5811,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6790 u80 80),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3418,Z7227,(R u65 Z32 65)⟩,⟨(R u4 Z986 4),Z4398,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1836 4),(R Z5382 u90 90),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2699,Z6118,Z2699,Z2699⟩⟩,⟨⟨(R u78 Z263 78),Z3635,(R (R Z7487 u64 64) u80 80),(R u78 Z263 78)⟩,⟨Z1179,Z4697,Z1179,Z1179⟩,⟨(R u112 Z2067 112),Z5504,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u53 Z2810 53),(R (R Z6346 u64 64) u80 80),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z518 u15 15),Z3828,(R Z7796 u64 64),(R Z518 u15 15)⟩,⟨Z1386,(R Z4976 u15 15),Z1386,Z1386⟩,⟨Z2252,Z5693,Z2252,Z2252⟩,⟨(R u57 Z2953 57),(R Z6561 u94 94),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z748,(R Z4108 u15 15),Z748,Z748⟩,⟨Z1592,Z5226,Z1592,Z1592⟩,⟨(R u112 (R (R Z2502 u80 80) u110 110) 112),Z5835,(R u112 (R (R Z2502 u80 80) u110 110) 112),(R u112 (R (R Z2502 u80 80) u110 110) 112)⟩,⟨(R (R Z3207 u94 94) u110 110),(R Z6882 u64 64),(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3483,Z7273,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1041 53),Z4504,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1885 53),(R Z5410 u90 90),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2722 53),(R Z6193 u94 94),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z333 u103 103),Z3689,(R Z7588 u94 94),(R Z333 u103 103)⟩,⟨(R u96 Z1217 96),Z4724,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u121 Z2123 121),(R Z5537 u103 103),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2880 u64 64),(R Z6410 u94 94),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),Z3864,(R Z7832 u64 64),(R u4 Z555 4)⟩,⟨(R Z1415 u32 32),(R (R Z5008 u15 15) u103 103),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u112 (R u106 Z2281 106) 112),(R Z5720 u103 103),(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨(R u57 Z3014 57),Z6610,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4233,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 (R (R Z1656 u80 80) u94 94) 96),(R Z5266 u103 103),(R u96 (R (R Z1656 u80 80) u94 94) 96),(R u96 (R (R Z1656 u80 80) u94 94) 96)⟩,⟨Z2581,Z5868,Z2581,Z2581⟩,⟨(R u112 Z3293 112),(R (R Z6945 u64 64) u80 80),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3543,(R (R Z7361 u64 64) u94 94),(R u4 Z157 4)⟩,⟨(R u86 Z1118 86),Z4592,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1948,Z5445,Z1948,Z1948⟩,⟨(R u117 Z2741 117),Z6269,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3737,(R Z7681 u64 64),(R u68 Z373 68)⟩,⟨(R u121 Z1279 121),(R Z4934 u15 15),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R u106 Z2188 106) u110 110),Z5572,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨Z2911,Z6470,Z2911,Z2911⟩⟩,⟨⟨Z619,Z3886,Z619,Z619⟩,⟨Z1470,(R Z5042 u15 15),Z1470,Z1470⟩,⟨(R Z2342 u110 110),(R Z5746 u103 103),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3073 u64 64),(R Z6690 u110 110),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z914 u90 90),(R Z4291 u90 90),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u106 Z1743 106),Z5309,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2646,(R Z5989 u94 94),Z2646,Z2646⟩,⟨Z3317,(R Z7031 u110 110),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3376,(R Z7191 u80 80),(R u1 Z17 1)⟩,⟨Z964,Z4352,Z964,Z964⟩,⟨(R Z1814 u103 103),(R Z5357 u90 90),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2681,Z6066,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z206 65),Z3593,(R Z7465 u80 80),(R u65 Z206 65)⟩,⟨Z1160,Z4680,Z1160,Z1160⟩,⟨Z2003,Z5484,Z2003,Z2003⟩,⟨(R u117 Z2782 117),(R Z6325 u80 80),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z461 u14 14),Z3794,(R Z7756 u94 94),(R Z461 u14 14)⟩,⟨Z1365,(R Z4960 u15 15),Z1365,Z1365⟩,⟨Z2232,(R Z5662 u103 103),Z2232,Z2232⟩,⟨(R u121 Z2938 121),(R Z6533 u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),(R Z4067 u15 15),(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨(R u96 Z1580 96),(R Z5204 u90 90),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u112 Z2434 112),Z5815,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6821,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3425,Z7242,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z999 68),Z4408,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1851 68),(R Z5392 u90 90),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2704,(R Z6130 u94 94),Z2704,Z2704⟩⟩,⟨⟨Z281,Z3642,(R Z7521 u64 64),Z281⟩,⟨Z1192,Z4705,Z1192,Z1192⟩,⟨(R u112 Z2076 112),Z5508,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u53 Z2820 53),(R Z6361 u94 94),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z532,Z3833,(R Z7807 u64 64),Z532⟩,⟨Z1390,(R Z4993 u15 15),Z1390,Z1390⟩,⟨(R Z2266 u42 42),Z5697,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z2977 121),(R (R Z6568 u64 64) u94 94),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z752 u80 80),(R Z4116 u15 15),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨Z1596,Z5231,Z1596,Z1596⟩,⟨(R u112 (R (R Z2506 u80 80) u110 110) 112),Z5855,(R u112 (R (R Z2506 u80 80) u110 110) 112),(R u112 (R (R Z2506 u80 80) u110 110) 112)⟩,⟨(R Z3233 u64 64),(R Z6902 u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3491,Z7280,(R u4 Z144 4)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z4512,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u117 Z1914 117),(R Z5414 u90 90),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2726 53),Z6206,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3696,Z7620,(R u4 Z340 4)⟩,⟨(R u96 (R u86 Z1223 86) 96),Z4729,(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨(R u106 Z2164 106),(R Z5541 u103 103),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z2884 u64 64),Z6426,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),Z3874,(R Z7841 u64 64),(R u4 Z563 4)⟩,⟨(R u96 Z1426 96),(R Z5021 u15 15),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u112 Z2287 112),(R Z5727 u103 103),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u121 Z3028 121),(R Z6626 u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4248,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),Z5283,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2601,Z5872,Z2601,Z2601⟩,⟨(R u96 Z3297 96),(R Z6981 u64 64),(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3550,(R (R Z7401 u80 80) u94 94),(R u68 Z162 68)⟩,⟨(R u86 Z1125 86),Z4608,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1962,Z5451,Z1962,Z1962⟩,⟨(R u117 Z2745 117),Z6286,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3743,(R Z7688 u94 94),(R u1 Z389 1)⟩,⟨Z1290,(R (R Z4938 u15 15) u90 90),Z1290,Z1290⟩,⟨Z2194,Z5578,Z2194,Z2194⟩,⟨(R u57 Z2918 57),(R Z6490 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z3926,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1485,(R Z5047 u15 15),Z1485,Z1485⟩,⟨Z2347,(R Z5750 u103 103),Z2347,Z2347⟩,⟨Z3088,Z6702,Z3088,Z3088⟩⟩,⟨⟨Z926,(R Z4300 u90 90),Z926,Z926⟩,⟨(R u106 Z1755 106),(R Z5313 u90 90),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2659,Z6002,Z2659,Z2659⟩,⟨Z3325,(R Z7052 u64 64),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3385,(R Z7199 u80 80),(R u65 Z24 65)⟩,⟨Z969,Z4366,Z969,Z969⟩,⟨Z1818,(R Z5361 u90 90),Z1818,Z1818⟩,⟨Z2690,Z6082,Z2690,Z2690⟩⟩,⟨⟨(R u65 Z218 65),Z3599,(R Z7476 u80 80),(R u65 Z218 65)⟩,⟨Z1165,Z4688,Z1165,Z1165⟩,⟨Z2034,Z5494,Z2034,Z2034⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R Z6333 u80 80) u110 110),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u106 Z470 106),Z3800,(R (R Z7764 u94 94) u110 110),(R u106 Z470 106)⟩,⟨Z1373,(R Z4965 u15 15),Z1373,Z1373⟩,⟨Z2236,Z5677,Z2236,Z2236⟩,⟨(R u121 Z2943 121),(R Z6541 u94 94),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),(R (R Z4080 u15 15) u103 103),(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨(R u96 Z1584 96),Z5208,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2443,Z5825,Z2443,Z2443⟩,⟨Z3158,(R (R Z6847 u64 64) u94 94),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3441,(R Z7247 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4472 u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1859 68),(R Z5396 u90 90),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2710,Z6158,Z2710,Z2710⟩⟩,⟨⟨(R Z306 u15 15),Z3649,(R Z7551 u64 64),(R Z306 u15 15)⟩,⟨(R Z1207 u32 32),Z4713,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2097 57),Z5526,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u117 Z2834 117),Z6374,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z541,Z3840,(R Z7819 u110 110),Z541⟩,⟨Z1394,(R Z4998 u15 15),Z1394,Z1394⟩,⟨(R u106 Z2270 106),Z5701,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u57 Z3000 57),Z6578,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z756 u80 80),(R Z4189 u90 90),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨Z1605,Z5250,Z1605,Z1605⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5860,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3256,Z6914,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3498,(R Z7291 u64 64),(R u4 Z148 4)⟩,⟨(R u117 Z1065 117),(R Z4533 u103 103),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1926,Z5419,Z1926,Z1926⟩,⟨(R u53 Z2731 53),(R Z6234 u80 80),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3725,(R Z7632 u64 64),(R u4 Z347 4)⟩,⟨Z1235,(R Z4922 u15 15),Z1235,Z1235⟩,⟨(R u106 Z2177 106),Z5557,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2903,Z6442,Z2903,Z2903⟩⟩,⟨⟨(R u68 Z580 68),Z3878,(R Z7848 u64 64),(R u68 Z580 68)⟩,⟨(R Z1444 u90 90),(R Z5027 u15 15),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2302,(R Z5731 u103 103),Z2302,Z2302⟩,⟨(R u121 Z3038 121),(R Z6649 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z864,(R Z4260 u90 90),Z864,Z864⟩,⟨(R u65 Z1698 65),Z5290,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2610,Z5958,Z2610,Z2610⟩,⟨(R u96 Z3303 96),(R Z7015 u64 64),(R u96 Z3303 96),(R u96 Z3303 96)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3574,(R (R Z7422 u64 64) u80 80),(R u68 Z170 68)⟩,⟨Z1129,Z4616,Z1129,Z1129⟩,⟨(R Z1972 u110 110),(R Z5458 u103 103),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2750 117),(R Z6294 u80 80),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z402 1),Z3754,Z7715,(R u1 Z402 1)⟩,⟨Z1305,(R (R Z4944 u15 15) u90 90),Z1305,Z1305⟩,⟨Z2207,Z5582,Z2207,Z2207⟩,⟨(R u57 Z2926 57),(R Z6494 u94 94),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z629 78),Z3950,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1498 u94 94),(R Z5051 u15 15),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),Z5792,(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨Z3096,(R Z6716 u80 80),Z3096,Z3096⟩⟩,⟨⟨Z940,(R Z4308 u90 90),Z940,Z940⟩,⟨Z1771,(R Z5324 u90 90),Z1771,Z1771⟩,⟨Z2663,Z6022,Z2663,Z2663⟩,⟨Z3339,(R Z7079 u80 80),Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3355,(R Z7127 u64 64),(R u1 Z9 1)⟩,⟨Z948,Z4316,Z948,Z948⟩,⟨Z1787,(R Z5334 u90 90),Z1787,Z1787⟩,⟨Z2669,(R Z6042 u80 80),Z2669,Z2669⟩⟩,⟨⟨Z175,Z3582,(R Z7441 u80 80),Z175⟩,⟨Z1137,Z4640,Z1137,Z1137⟩,⟨Z1982,(R Z5463 u103 103),Z1982,Z1982⟩,⟨(R u53 Z2755 53),(R (R Z6309 u80 80) u94 94),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3778,(R Z7731 u64 64),(R u65 Z424 65)⟩,⟨Z1341,(R (R Z4950 u15 15) u90 90),Z1341,Z1341⟩,⟨Z2220,(R Z5654 u103 103),Z2220,Z2220⟩,⟨(R u121 Z2931 121),Z6509,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4056 u15 15),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1553,(R Z5056 u15 15),Z1553,Z1553⟩,⟨Z2418,Z5808,Z2418,Z2418⟩,⟨Z3102,(R Z6763 u64 64),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3413,(R Z7217 u94 94),(R u65 Z29 65)⟩,⟨(R u4 Z980 4),(R Z4380 u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1831 4),(R (R Z5370 u90 90) u103 103),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2695,Z6102,Z2695,Z2695⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z3620,(R (R Z7482 u64 64) u80 80),(R (R Z253 u14 14) u22 22)⟩,⟨Z1176,Z4693,Z1176,Z1176⟩,⟨(R Z2052 u48 48),Z5500,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u53 Z2807 53),(R Z6340 u80 80),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z514 u15 15),Z3823,(R Z7786 u64 64),(R Z514 u15 15)⟩,⟨Z1381,(R Z4973 u15 15),Z1381,Z1381⟩,⟨Z2241,Z5684,Z2241,Z2241⟩,⟨(R u57 Z2948 57),(R (R Z6553 u94 94) u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z745,(R Z4100 u15 15),Z745,Z745⟩,⟨(R u96 Z1589 96),Z5221,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u112 Z2488 112),Z5832,(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨Z3183,(R Z6873 u64 64),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3472,(R (R Z7256 u64 64) u94 94),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1016 68),Z4493,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1871,(R Z5407 u90 90),Z1871,Z1871⟩,⟨Z2717,Z6178,Z2717,Z2717⟩⟩,⟨⟨(R Z329 u103 103),Z3683,(R Z7577 u64 64),(R Z329 u103 103)⟩,⟨(R u86 Z1212 86),Z4720,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5531,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z2857 u103 103),Z6402,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u4 Z548 4),Z3860,(R Z7827 u110 110),(R u4 Z548 4)⟩,⟨Z1404,(R (R Z5004 u15 15) u103 103),Z1404,Z1404⟩,⟨(R u112 Z2275 112),Z5706,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u57 Z3011 57),(R Z6598 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),Z4220,(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨(R u96 (R (R Z1653 u80 80) u94 94) 96),(R Z5260 u103 103),(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u96 (R (R Z1653 u80 80) u94 94) 96)⟩,⟨Z2560,Z5865,Z2560,Z2560⟩,⟨Z3261,(R Z6940 u80 80),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3506,(R Z7331 u64 64),(R u4 Z154 4)⟩,⟨(R u86 Z1108 86),(R Z4545 u103 103),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1942,Z5429,Z1942,Z1942⟩,⟨(R u117 Z2738 117),(R Z6254 u94 94),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3732,(R Z7672 u64 64),(R u68 Z366 68)⟩,⟨(R u121 Z1274 121),(R Z4929 u15 15),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R u106 Z2185 106) u110 110),Z5563,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨Z2908,Z6458,Z2908,Z2908⟩⟩,⟨⟨(R Z595 u80 80),Z3883,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1452,(R Z5033 u15 15),Z1452,Z1452⟩,⟨Z2320,(R Z5743 u103 103),Z2320,Z2320⟩,⟨Z3060,Z6666,Z3060,Z3060⟩⟩,⟨⟨(R Z890 u22 22),(R Z4280 u90 90),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1735,Z5306,Z1735,Z1735⟩,⟨Z2635,Z5978,Z2635,Z2635⟩,⟨(R u96 Z3308 96),Z7024,(R u96 Z3308 96),(R u96 Z3308 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3372,(R Z7162 u64 64),(R u1 Z13 1)⟩,⟨Z956,Z4340,Z956,Z956⟩,⟨Z1799,(R (R Z5352 u90 90) u103 103),Z1799,Z1799⟩,⟨Z2677,Z6058,Z2677,Z2677⟩⟩,⟨⟨(R u1 Z187 1),Z3587,(R (R (R Z7452 u64 64) u80 80) u94 94),(R u1 Z187 1)⟩,⟨Z1155,Z4674,Z1155,Z1155⟩,⟨Z1995,Z5479,Z1995,Z1995⟩,⟨(R u53 Z2761 53),(R Z6317 u80 80),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3787,(R Z7749 u94 94),(R u65 Z431 65)⟩,⟨Z1358,(R (R Z4955 u15 15) u103 103),Z1358,Z1358⟩,⟨Z2226,(R Z5659 u103 103),Z2226,Z2226⟩,⟨(R u121 Z2935 121),Z6526,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z641,(R Z4061 u15 15),Z641,Z641⟩,⟨Z1571,(R Z5199 u90 90),Z1571,Z1571⟩,⟨(R u112 Z2430 112),Z5812,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z6792 u64 64) u80 80),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3420,(R Z7237 u64 64),(R u65 Z33 65)⟩,⟨(R u4 Z987 4),Z4400,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1837 4),(R Z5387 u90 90),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2700,Z6122,Z2700,Z2700⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z3637,(R (R Z7488 u64 64) u80 80),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1180,Z4700,Z1180,Z1180⟩,⟨(R u112 Z2070 112),Z5505,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u53 Z2817 53),(R (R Z6348 u64 64) u80 80),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z525,Z3829,Z7797,Z525⟩,⟨Z1387,(R Z4977 u15 15),Z1387,Z1387⟩,⟨(R (R Z2263 u42 42) u48 48),Z5694,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨(R u57 Z2955 57),(R Z6562 u94 94),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z749,(R Z4112 u15 15),Z749,Z749⟩,⟨Z1593,Z5227,Z1593,Z1593⟩,⟨(R u112 (R (R Z2503 u80 80) u110 110) 112),Z5836,(R u112 (R (R Z2503 u80 80) u110 110) 112),(R u112 (R (R Z2503 u80 80) u110 110) 112)⟩,⟨(R (R Z3209 u94 94) u110 110),(R Z6883 u64 64),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3486,Z7275,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1043 53),Z4505,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1903 117),(R Z5411 u90 90),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2723 53),(R Z6194 u94 94),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z334,Z3690,(R (R Z7596 u64 64) u94 94),Z334⟩,⟨(R u96 (R u86 Z1219 86) 96),Z4725,(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨(R u121 Z2125 121),(R Z5538 u103 103),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2881 u64 64),Z6414,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),Z3866,(R Z7837 u110 110),(R u4 Z557 4)⟩,⟨(R Z1419 u32 32),(R (R Z5009 u15 15) u103 103),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u106 Z2282 106),(R Z5721 u103 103),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u57 Z3015 57),(R Z6614 u110 110),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z833,Z4236,Z833,Z833⟩,⟨(R u96 (R Z1657 u80 80) 96),(R Z5267 u103 103),(R u96 (R Z1657 u80 80) 96),(R u96 (R Z1657 u80 80) 96)⟩,⟨Z2582,Z5869,Z2582,Z2582⟩,⟨(R u96 Z3294 96),(R Z6958 u64 64),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3545,(R Z7387 u64 64),(R u4 Z158 4)⟩,⟨(R u86 Z1121 86),Z4600,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z1949,Z5446,Z1949,Z1949⟩,⟨(R u117 Z2742 117),Z6270,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3738,(R (R Z7684 u64 64) u110 110),(R u68 Z379 68)⟩,⟨(R u121 Z1280 121),(R Z4935 u15 15),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2189,Z5575,Z2189,Z2189⟩,⟨(R u57 Z2914 57),(R Z6478 u110 110),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3906,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1471,(R Z5044 u15 15),Z1471,Z1471⟩,⟨(R Z2344 u110 110),(R Z5747 u103 103),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3074 u64 64),(R Z6694 u110 110),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z917,(R Z4292 u90 90),Z917,Z917⟩,⟨(R u106 Z1746 106),Z5310,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2648,(R Z5990 u94 94),Z2648,Z2648⟩,⟨Z3319,(R (R Z7033 u64 64) u110 110),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3380,(R Z7195 u80 80),(R u1 Z18 1)⟩,⟨Z966,Z4356,Z966,Z966⟩,⟨Z1815,(R Z5358 u90 90),Z1815,Z1815⟩,⟨Z2683,Z6070,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z212 65),Z3594,(R Z7471 u80 80),(R u65 Z212 65)⟩,⟨Z1161,Z4683,Z1161,Z1161⟩,⟨Z2030,Z5485,Z2030,Z2030⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z6326 u80 80),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3795,(R (R Z7758 u64 64) u94 94),(R (R Z462 u14 14) u42 42)⟩,⟨Z1367,(R Z4962 u15 15),Z1367,Z1367⟩,⟨Z2233,Z5672,Z2233,Z2233⟩,⟨(R u121 Z2939 121),(R Z6534 u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),(R Z4068 u15 15),(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨(R u96 Z1581 96),(R Z5205 u90 90),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u112 Z2437 112),Z5816,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6826,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3427,Z7243,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1002 68),Z4412,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1853 68),(R Z5393 u90 90),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2705,Z6138,Z2705,Z2705⟩⟩,⟨⟨Z291,Z3644,(R (R Z7530 u64 64) u94 94),Z291⟩,⟨(R (R Z1203 u22 22) u32 32),Z4706,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R Z2079 u103 103),(R Z5521 u103 103),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u53 Z2821 53),(R Z6362 u94 94),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z535,Z3835,(R Z7811 u64 64),Z535⟩,⟨Z1391,(R Z4994 u15 15),Z1391,Z1391⟩,⟨(R Z2267 u48 48),Z5698,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6570,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R Z753 u80 80),(R Z4118 u15 15),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨Z1597,Z5232,Z1597,Z1597⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5856,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R Z3234 u64 64),Z6904,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3493,(R Z7282 u64 64),(R u4 Z145 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z4520 u103 103),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u117 Z1917 117),(R Z5415 u90 90),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2727 53),Z6210,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3718,(R Z7622 u64 64),(R u4 Z341 4)⟩,⟨(R u86 Z1224 86),Z4731,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u106 Z2166 106),Z5551,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z2885 u64 64),Z6430,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z3875,(R Z7842 u64 64),(R u4 Z564 4)⟩,⟨(R u96 Z1427 96),(R Z5023 u15 15),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2295,(R Z5728 u103 103),Z2295,Z2295⟩,⟨(R u121 Z3029 121),Z6630,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4250,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1674 1),Z5284,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2602,(R Z5914 u94 94),Z2602,Z2602⟩,⟨(R u112 Z3298 112),(R Z6991 u64 64),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3563,(R Z7408 u80 80),(R u68 Z163 68)⟩,⟨(R (R u86 Z1126 86) u94 94),Z4612,(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨Z1963,Z5452,Z1963,Z1963⟩,⟨(R u117 Z2747 117),(R Z6289 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3746,(R (R Z7696 u64 64) u94 94),(R u1 Z392 1)⟩,⟨Z1299,(R (R Z4940 u15 15) u90 90),Z1299,Z1299⟩,⟨Z2196,Z5579,Z2196,Z2196⟩,⟨(R u57 Z2920 57),(R Z6491 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z626 78),(R Z3930 u103 103),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R Z1495 u94 94),(R Z5048 u15 15),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2356,(R Z5751 u103 103),Z2356,Z2356⟩,⟨Z3093,(R Z6705 u64 64),Z3093,Z3093⟩⟩,⟨⟨Z930,(R Z4303 u90 90),Z930,Z930⟩,⟨Z1761,(R Z5315 u90 90),Z1761,Z1761⟩,⟨Z2660,Z6006,Z2660,Z2660⟩,⟨Z3327,(R Z7068 u80 80),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3386,(R (R Z7201 u64 64) u80 80),(R u65 Z25 65)⟩,⟨Z970,Z4368,Z970,Z970⟩,⟨(R u4 Z1822 4),(R Z5362 u90 90),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2691,(R Z6086 u110 110),Z2691,Z2691⟩⟩,⟨⟨(R u65 Z219 65),Z3601,(R Z7477 u80 80),(R u65 Z219 65)⟩,⟨Z1169,Z4689,Z1169,Z1169⟩,⟨Z2036,Z5495,Z2036,Z2036⟩,⟨(R u117 Z2787 117),(R (R Z6334 u80 80) u110 110),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z3801,(R (R (R Z7765 u64 64) u94 94) u110 110),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1375,(R Z4967 u15 15),Z1375,Z1375⟩,⟨Z2237,Z5678,Z2237,Z2237⟩,⟨(R u121 Z2944 121),(R Z6542 u94 94),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R (R (R u78 Z704 78) u80 80) u94 94) u110 110),(R Z4088 u15 15),(R (R (R (R u78 Z704 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z704 78) u80 80) u94 94) u110 110)⟩,⟨(R u96 Z1585 96),Z5210,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2446,Z5826,Z2446,Z2446⟩,⟨(R Z3179 u64 64),Z6857,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3443,(R Z7248 u94 94),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1010 68),Z4480,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1860 68),(R Z5403 u90 90),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2713,Z6162,Z2713,Z2713⟩⟩,⟨⟨Z310,Z3651,(R Z7556 u64 64),Z310⟩,⟨(R (R Z1208 u22 22) u32 32),Z4715,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R u57 Z2100 57),Z5527,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2836 117),Z6378,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z543,Z3841,Z7820,Z543⟩,⟨Z1396,(R Z4999 u15 15),Z1396,Z1396⟩,⟨(R u106 Z2271 106),Z5702,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u57 Z3001 57),Z6582,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4196,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1637 96),Z5254,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5861,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3257,(R Z6916 u64 64),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3500,(R Z7292 u64 64),(R u4 Z150 4)⟩,⟨(R u117 Z1067 117),(R Z4536 u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1935,(R Z5420 u103 103),Z1935,Z1935⟩,⟨(R u53 Z2732 53),Z6238,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3726,(R Z7642 u64 64),(R u4 Z351 4)⟩,⟨(R u57 Z1239 57),(R Z4923 u15 15),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2178 106),Z5558,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2904,(R Z6446 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z581 68),Z3879,(R (R Z7850 u64 64) u110 110),(R u68 Z581 68)⟩,⟨Z1447,(R Z5028 u15 15),Z1447,Z1447⟩,⟨Z2304,(R Z5739 u103 103),Z2304,Z2304⟩,⟨(R u121 Z3039 121),(R Z6650 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z885 u22 22),(R Z4265 u90 90),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u65 Z1700 65),Z5291,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2611,Z5962,Z2611,Z2611⟩,⟨(R u112 Z3304 112),(R Z7018 u110 110),(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3575,(R Z7428 u80 80),(R u68 Z171 68)⟩,⟨Z1130,Z4620,Z1130,Z1130⟩,⟨(R Z1974 u110 110),(R Z5459 u103 103),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2751 117),(R Z6298 u80 80),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z404 1),Z3756,(R Z7717 u64 64),(R u1 Z404 1)⟩,⟨Z1310,(R (R Z4946 u15 15) u90 90),Z1310,Z1310⟩,⟨Z2210,Z5583,Z2210,Z2210⟩,⟨(R u57 Z2927 57),Z6497,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z631 78),Z3954,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1499,(R Z5052 u15 15),Z1499,Z1499⟩,⟨Z2401,Z5794,Z2401,Z2401⟩,⟨Z3098,Z6725,Z3098,Z3098⟩⟩,⟨⟨Z941,(R Z4309 u90 90),Z941,Z941⟩,⟨Z1773,(R Z5325 u90 90),Z1773,Z1773⟩,⟨Z2665,(R Z6026 u64 64),Z2665,Z2665⟩,⟨Z3341,(R (R Z7081 u64 64) u80 80),Z3341,Z3341⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37326 ok37326)
