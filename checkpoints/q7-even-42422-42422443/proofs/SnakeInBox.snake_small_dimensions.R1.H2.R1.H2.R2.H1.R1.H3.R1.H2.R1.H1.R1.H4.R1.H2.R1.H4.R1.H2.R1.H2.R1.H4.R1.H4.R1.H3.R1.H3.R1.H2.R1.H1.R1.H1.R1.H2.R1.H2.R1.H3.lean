import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s21121 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3391851) (lf 548869) (lf 548869)) (node (lf 8486322024707295297670) (lf 15033172046) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638012103) (lf 8560181040999756775438) (lf 15638012103) (lf 15638012103)) (lf 1941709)) (node (node (lf 1138699) (lf 1035926879402246196) (lf 1138699) (lf 1138699)) (node (lf 91277957943850287122169894) (lf 1130494775464869902) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14698569875) (lf 8560181050895361425440) (lf 14698569875) (lf 14698569875)) (lf 16712114405)) (node (node (lf 10182836929063844724740) (lf 126452897726542) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105015777091751) (lf 124805576359972) (lf 105015777091751) (lf 105015777091751)) (node (lf 1567305453124927564) (lf 1153049060572987452) (lf 1567305453124927564) (lf 1567305453124927564)) (lf 1153060609606975676)) (node (node (lf 34636696870935) (lf 1135026961187029022) (lf 34636696870935) (lf 34636696870935)) (node (lf 34638576148511) (lf 6789122472035066576908) (lf 34638576148511) (lf 34638576148511)) (lf 108203214782563847118798918) (lf 3522861))) (node (node (node (lf 1335435) (lf 3187075) (lf 1335435) (lf 1335435)) (node (lf 11879653541) (lf 136354475212896) (lf 11879653541) (lf 11879653541)) (node (lf 51132458688581) (lf 140749836845076) (lf 51132458688581) (lf 51132458688581)) (lf 1958063)) (node (node (lf 9887797121270329483268) (lf 12483354682) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1369121227842846736) (lf 124806381305876) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 119311441748167) (lf 8560081975002093977638) (lf 119311441748167) (lf 119311441748167)) (lf 7986798679)) (node (node (lf 2214797335) (lf 1008926172224684122) (lf 2214797335) (lf 2214797335)) (node (lf 66524279136309) (lf 140754334040102) (lf 66524279136309) (lf 66524279136309)) (lf 6107553823) (lf 17249050873)) (node (node (lf 10625756950164884619280) (lf 8043699245025388494892) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 139650796044462) (lf 7231979437793722482700) (lf 139650796044462) (lf 139650796044462)) (lf 66527500754985) (lf 3359035))) (node (node (node (lf 319495) (lf 9060335646) (lf 319495) (lf 319495)) (node (lf 12550758563) (lf 1144034160575987790) (lf 12550758563) (lf 12550758563)) (node (lf 1062962225558880396) (lf 6936804516513626652694) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1153052362330144944)) (node (node (lf 2214731791) (lf 14630838362) (lf 2214731791) (lf 2214731791)) (node (lf 12148170899) (lf 1130512368188047382) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769369) (lf 7305793455477668479024) (lf 66526963769369) (lf 66526963769369)) (lf 13872496543863466033208)) (node (node (lf 1269787) (lf 1135043454465704056) (lf 1269787) (lf 1269787)) (node (lf 34638710399003) (lf 124807186972732) (lf 34638710399003) (lf 34638710399003)) (lf 53332555735073) (lf 3260685)) (node (node (lf 88255274378863047984037892) (lf 119858847760436) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907840311491) (lf 675618015605342222) (lf 125907840311491) (lf 125907840311491)) (lf 9150634525732254580904) (lf 3342663))) (node (node (node (lf 1106053) (lf 819750798753185838) (lf 1106053) (lf 1106053)) (node (lf 103915460010125) (lf 1022405085738827788) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101206733) (lf 1153024869035114522) (lf 15101206733) (lf 15101206733)) (lf 2023635)) (node (node (lf 11879587985) (lf 112159112151116) (lf 11879587985) (lf 11879587985)) (node (lf 134702591025317) (lf 1022413883174158368) (lf 134702591025317) (lf 134702591025317)) (node (lf 16711884953) (lf 7674728341350577111096) (lf 16711884953) (lf 16711884953)) (lf 9445854496202495295672)) (node (node (lf 103364831690892) (lf 15033171998) (lf 103364831690892) (lf 103364831690892)) (node (lf 1548349) (lf 127558583386204) (lf 1548349) (lf 1548349)) (lf 1859747) (lf 3277079)) (node (node (lf 56628540203047) (lf 139650191573046) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035945575462789254) (lf 1153011674090078222) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 1958091) (lf 3342685)))) (node (node (node (node (lf 155659) (lf 3285391) (lf 155659) (lf 155659)) (node (lf 3825541159) (lf 119861129461846) (lf 3825541159) (lf 3825541159)) (node (lf 14564335817) (lf 1044913185855602702) (lf 14564335817) (lf 14564335817)) (lf 15906676909)) (node (node (lf 9597722763) (lf 12214902838) (lf 9597722763) (lf 9597722763)) (node (lf 105015240155303) (lf 1022431474152505358) (lf 105015240155303) (lf 105015240155303)) (node (lf 14497235140) (lf 1044923081460252704) (lf 14497235140) (lf 14497235140)) (lf 2072821)) (node (node (lf 47832447049751) (lf 138547525812302) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802102669479) (lf 1022413883576811558) (lf 135802102669479) (lf 135802102669479)) (node (lf 8523620443) (lf 1153035867104346182) (lf 8523620443) (lf 8523620443)) (lf 14093884496544902529086)) (node (node (lf 4228112411) (lf 7895990184446622285868) (lf 4228112411) (lf 4228112411)) (node (lf 69823216705567) (lf 8560009903114404757516) (lf 69823216705567) (lf 69823216705567)) (lf 135805324288167) (lf 3244337))) (node (node (node (lf 1597603) (lf 3416479) (lf 1597603) (lf 1597603)) (node (lf 15637815465) (lf 139653278580836) (lf 15637815465) (lf 15637815465)) (node (lf 51132727140365) (lf 1153006177068728342) (lf 51132727140365) (lf 51132727140365)) (lf 16040927441)) (node (node (lf 7527046280383705464964) (lf 963872583764852794) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702697) (lf 124808529051668) (lf 11879702697) (lf 11879702697)) (node (lf 135804250415255) (lf 828753597075750950) (lf 135804250415255) (lf 135804250415255)) (lf 16712130775)) (node (node (lf 3825410069) (lf 1035947770123173978) (lf 3825410069) (lf 3825410069)) (node (lf 101717107974313) (lf 1022435874480783408) (lf 101717107974313) (lf 101717107974313)) (lf 8523538463) (lf 3416479)) (node (node (lf 123156108083344) (lf 11677581358) (lf 123156108083344) (lf 123156108083344)) (node (lf 13356277955) (lf 828740400520003598) (lf 13356277955) (lf 13356277955)) (lf 108807751456828358694338600) (lf 3522875))) (node (node (node (lf 1368199) (lf 138547525812254) (lf 1368199) (lf 1368199)) (node (lf 26941055082509) (lf 8412697199984778100822) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465167) (lf 828744800982728726) (lf 5436465167) (lf 5436465167)) (lf 1153051262549885104)) (node (node (lf 3288473613) (lf 15301927012) (lf 3288473613) (lf 3288473613)) (node (lf 12550824099) (lf 140754333909014) (lf 12550824099) (lf 12550824099)) (node (lf 12691900407449987383320) (lf 8560181059691454447664) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 141303956283577)) (node (node (lf 12550627475) (lf 11677319198) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124557991190806554) (lf 140754334236734) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 141302345441441) (lf 3244303)) (node (node (lf 99517413499043) (lf 139650057355316) (lf 99517413499043) (lf 99517413499043)) (node (lf 8412634141899923931268) (lf 1153006176531857422) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 892971) (lf 3260753))) (node (node (node (lf 1646727) (lf 963865986829303854) (lf 1646727) (lf 1646727)) (node (lf 8707709976289488486540) (lf 1022418279878557708) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15101206673) (lf 7674638256163890004000) (lf 15101206673) (lf 15101206673)) (lf 2056371)) (node (node (lf 1204243) (lf 1008918475643289676) (lf 1204243) (lf 1204243)) (node (lf 1098979476296319140) (lf 1022425977802244128) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6241869851) (lf 891813887463702584) (lf 6241869851) (lf 6241869851)) (lf 1007675)) (node (node (lf 12617777292) (lf 16912449566) (lf 12617777292) (lf 12617777292)) (node (lf 68723570810925) (lf 5903597691702104670220) (lf 68723570810925) (lf 68723570810925)) (lf 107598678076773038304280612) (lf 3211553)) (node (node (lf 96218610196643) (lf 123157785346106) (lf 96218610196643) (lf 96218610196643)) (node (lf 5436416071) (lf 7010591488410552565774) (lf 5436416071) (lf 5436416071)) (lf 2056395) (lf 3391845)))) (node (node (node (node (lf 1138821) (lf 3424627) (lf 1138821) (lf 1138821)) (node (lf 7046766629) (lf 136353804124246) (lf 7046766629) (lf 7046766629)) (node (lf 5302231115) (lf 828744798566531092) (lf 5302231115) (lf 5302231115)) (lf 8523735143)) (node (node (lf 11476787339) (lf 100064618463286) (lf 11476787339) (lf 11476787339)) (node (lf 131404458762415) (lf 140752723230734) (lf 131404458762415) (lf 131404458762415)) (node (lf 16376332484) (lf 1153012775078117412) (lf 16376332484) (lf 16376332484)) (lf 2007221)) (node (node (lf 118209782145171) (lf 1008923973201428566) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642742935) (lf 1022425978204897318) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510272543) (lf 140751447752784) (lf 6510272543) (lf 6510272543)) (lf 9445881521099734106302)) (node (node (lf 4228112399) (lf 112161729380396) (lf 4228112399) (lf 4228112399)) (node (lf 69823216607263) (lf 1153018271025725452) (lf 69823216607263) (lf 69823216607263)) (lf 9076870068535266394310) (lf 3424565))) (node (node (node (lf 303109) (lf 3359103) (lf 303109) (lf 303109)) (node (lf 3959791659) (lf 8412697194487219961932) (lf 3959791659) (lf 3959791659)) (node (lf 112713566560397) (lf 7231844335302459260950) (lf 112713566560397) (lf 112713566560397)) (lf 15906709713)) (node (node (lf 81605370651179753903570950) (lf 1135009369605242938) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 797232803100295312) (lf 17181925396) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 972895731106496662) (lf 7231979452087373643814) (lf 972895731106496662) (lf 972895731106496662)) (lf 17114783927)) (node (node (lf 5973155865) (lf 1026943869269082208) (lf 5973155865) (lf 5973155865)) (node (lf 136901614280857) (lf 1130512370469748792) (lf 136901614280857) (lf 136901614280857)) (lf 6510321753) (lf 3211529)) (node (node (lf 11476967587) (lf 8486421103894734667822) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 5903633721598635327502) (lf 14161633475) (lf 14161633475)) (lf 128108608659625) (lf 3178821))) (node (node (node (lf 335879) (lf 11543814188) (lf 335879) (lf 335879)) (node (lf 90673421238057828838834188) (lf 9298194958719975735382) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1712209) (lf 1153025968278323222) (lf 1712209) (lf 1712209)) (lf 111830139851395718072385586)) (node (node (lf 5436219409) (lf 16643981319) (lf 5436219409) (lf 5436219409)) (node (lf 33538930286613) (lf 1022418280818081818) (lf 33538930286613) (lf 33538930286613)) (node (lf 14564384921) (lf 140749300269104) (lf 14564384921) (lf 14564384921)) (lf 141303956185273)) (node (node (lf 14698373275) (lf 12214255646) (lf 14698373275) (lf 14698373275)) (node (lf 103916399648923) (lf 1044959921408114758) (lf 103916399648923) (lf 103916399648923)) (lf 140752589553824) (lf 3195157)) (node (node (lf 125906229469349) (lf 1116991671688085556) (lf 125906229469349) (lf 125906229469349)) (node (lf 56630687948871) (lf 7010483402019495477262) (lf 56630687948871) (lf 56630687948871)) (lf 109412288176133264657432618) (lf 3211609))) (node (node (node (lf 1646725) (lf 1116988373152940039) (lf 1646725) (lf 1646725)) (node (lf 26941189349415) (lf 1044959917515800588) (lf 26941189349415) (lf 26941189349415)) (node (lf 1761491) (lf 7674674284960909033504) (lf 1761491) (lf 1761491)) (lf 9224480056518695862450)) (node (node (lf 1812127763) (lf 117656670355534) (lf 1812127763) (lf 1812127763)) (node (lf 34638441930791) (lf 1044959918857977888) (lf 34638441930791) (lf 34638441930791)) (node (lf 137453652033738) (lf 1044936275599786040) (lf 137453652033738) (lf 137453652033738)) (lf 2056379)) (node (node (lf 2214846491) (lf 1135019264605519902) (lf 2214846491) (lf 2214846491)) (node (lf 12685107373) (lf 720652908340871180) (lf 12685107373) (lf 12685107373)) (lf 128108474179749) (lf 3195173)) (node (node (lf 100617059360931) (lf 117661435084876) (lf 100617059360931) (lf 100617059360931)) (node (lf 5973286981) (lf 1153022669206519822) (lf 5973286981) (lf 5973286981)) (lf 8389501029) (lf 3408231)))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 1204359) (lf 1204359)) (node (lf 11342766245) (lf 136354072559706) (lf 11342766245) (lf 11342766245)) (node (lf 14698504387) (lf 140748494503956) (lf 14698504387) (lf 14698504387)) (lf 8523735087)) (node (node (lf 1155085) (lf 1116992771199516679) (lf 1155085) (lf 1155085)) (node (lf 8781442908838841073806) (lf 124804904730644) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48934106488855) (lf 1153024869706203172) (lf 48934106488855) (lf 48934106488855)) (lf 8121147479)) (node (node (lf 963870386017198214) (lf 1035945571099918422) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9076653869361651925142) (lf 124805710577702) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6107619407) (lf 17249067261)) (node (node (lf 1297054836638023696) (lf 123156845821996) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 140200551833775) (lf 7674674273965792755724) (lf 140200551833775) (lf 140200551833775)) (lf 1908841) (lf 3473719))) (node (node (node (lf 1613957) (lf 3473791) (lf 1613957) (lf 1613957)) (node (lf 12550774955) (lf 1035945568885194830) (lf 12550774955) (lf 12550774955)) (node (lf 1062963875027697860) (lf 8560009908611962896406) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 17248886961)) (node (node (lf 95667176464518) (lf 1105998) (lf 95667176464518) (lf 95667176464518)) (node (lf 3959873587) (lf 1130494776001740822) (lf 3959873587) (lf 3959873587)) (node (lf 1108003719927611542) (lf 8560118009296671146032) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2039929)) (node (node (lf 12416458905) (lf 1117018059967332359) (lf 12416458905) (lf 12416458905)) (node (lf 9150418326558640242840) (lf 140754334187576) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 6510288929) (lf 3326217)) (node (node (lf 8338730055520019054755) (lf 837768491972378676) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681079912863791333380) (lf 7010438366023221690382) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638241449) (lf 3342661))) (node (node (node (lf 598033) (lf 963864887317676076) (lf 598033) (lf 598033)) (node (lf 97318390243469) (lf 1022395190134030348) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396644407632502259728) (lf 140747555438614) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2007251)) (node (node (lf 14026940559) (lf 17046683653) (lf 14026940559) (lf 14026940559)) (node (lf 93091568025198314593337364) (lf 124804905271322) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101272265) (lf 846777891189915704) (lf 15101272265) (lf 15101272265)) (lf 9445854497302812360888)) (node (node (lf 10805797005) (lf 13690830878) (lf 10805797005) (lf 10805797005)) (node (lf 9224227824150620029082) (lf 1044959922079203408) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 843875) (lf 3326229)) (node (node (lf 8412526037914533249156) (lf 12214452278) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023060679) (lf 7969714093854136991758) (lf 127008023060679) (lf 127008023060679)) (lf 1941707) (lf 3342681))) (node (node (node (lf 1384601) (lf 98964972617780) (lf 1384601) (lf 1384601)) (node (lf 34637904994319) (lf 1130485979371716622) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698602707) (lf 1153024869437767712) (lf 14698602707) (lf 14698602707)) (lf 8389566565)) (node (node (lf 12013756563) (lf 123154228576334) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407855638) (lf 1022418281489170468) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555817037) (lf 1153030368875036732) (lf 53332555817037) (lf 53332555817037)) (lf 14020088513050675216444)) (node (node (lf 34636831121423) (lf 139646433083422) (lf 34636831121423) (lf 34636831121423)) (node (lf 16980091053) (lf 6789077436038792790028) (lf 16980091053) (lf 16980091053)) (lf 9003056068993060733092) (lf 3227943)) (node (node (lf 6715398561535624495238) (lf 138552156323916) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7047159881) (lf 7305793436785970806798) (lf 7047159881) (lf 7047159881)) (lf 8389500973) (lf 3260777))))) (node (node (node (node (node (lf 90119) (lf 3441003) (lf 90119) (lf 90119)) (node (lf 1384489) (lf 16643981390) (lf 1384489) (lf 1384489)) (node (lf 14027399365) (lf 1153030365788028942) (lf 14027399365) (lf 14027399365)) (lf 1941677)) (node (node (lf 1006739467) (lf 1116991672560844852) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943849737030778894) (lf 1022418280012775438) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14564352197) (lf 1153030366995988512) (lf 14564352197) (lf 14564352197)) (lf 2040053)) (node (node (lf 1243022085866012676) (lf 136348368306254) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 105015777091735) (lf 1044959919126413348) (lf 105015777091735) (lf 105015777091735)) (node (lf 1567320846489067610) (lf 1153040264614051902) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 1153060609606910140)) (node (node (lf 2080595991) (lf 1144034160575987742) (lf 2080595991) (lf 2080595991)) (node (lf 69823216705591) (lf 7231844329804901122060) (lf 69823216705591) (lf 69823216705591)) (lf 108203214782563847118798886) (lf 3457327))) (node (node (node (lf 1597579) (lf 3219847) (lf 1597579) (lf 1597579)) (node (lf 12416524453) (lf 138553498501216) (lf 12416524453) (lf 12416524453)) (node (lf 51132458688525) (lf 140750105313300) (lf 51132458688525) (lf 51132458688525)) (lf 17114718439)) (node (node (lf 11610988683) (lf 918836587491065914) (lf 11610988683) (lf 11610988683)) (node (lf 1369121227708629008) (lf 124806918242324) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 119311441748119) (lf 1153018272770555942) (lf 119311441748119) (lf 119311441748119)) (lf 7986798647)) (node (node (lf 3825410071) (lf 1008926172358901850) (lf 3825410071) (lf 3825410071)) (node (lf 11511025036863824265240) (lf 1022418282294476848) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 8523571231) (lf 17249050849)) (node (node (lf 1297089471455625232) (lf 963864884029276204) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 139650796011694) (lf 1153035863212032012) (lf 139650796011694) (lf 139650796011694)) (lf 66527500738633) (lf 3391803))) (node (node (node (lf 581639) (lf 117656804573214) (lf 581639) (lf 581639)) (node (lf 12550758539) (lf 1026943867054456910) (lf 12550758539) (lf 12550758539)) (node (lf 1062963875027648652) (lf 7305739397988488773654) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 1071986469257216176)) (node (node (lf 3288473615) (lf 15033475168) (lf 3288473615) (lf 3288473615)) (node (lf 12550856883) (lf 1022431474689376278) (lf 12550856883) (lf 12550856883)) (node (lf 12691792317210438467608) (lf 8560172052492199690288) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 141303956299961)) (node (node (lf 50031738740763) (lf 1144050653250650119) (lf 50031738740763) (lf 50031738740763)) (node (lf 94905178124558541550665770) (lf 1130531062436134972) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 53332287299617) (lf 3326221)) (node (node (lf 88255274414891845003001860) (lf 123157382692916) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15369543875) (lf 8559964868217642598414) (lf 15369543875) (lf 15369543875)) (lf 909421) (lf 3178833))) (node (node (node (lf 1187975) (lf 11678031918) (lf 1187975) (lf 1187975)) (node (lf 6936768500368374268044) (lf 1022407284762116108) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123709085556881) (lf 1153025968546758682) (lf 123709085556881) (lf 123709085556881)) (lf 2023603)) (node (node (lf 14027071633) (lf 963882479369502796) (lf 14027071633) (lf 14027071633)) (node (lf 846777897163571364) (lf 1022418281220735008) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 136904298930329) (lf 882806688208945208) (lf 136904298930329) (lf 136904298930329)) (lf 2056315)) (node (node (lf 10738679948) (lf 15301640222) (lf 10738679948) (lf 10738679948)) (node (lf 33539064504365) (lf 17181925468) (lf 33539064504365) (lf 33539064504365)) (lf 1876069) (lf 3162395)) (node (node (lf 88858040197222780681601030) (lf 963870381587415094) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1035945575395639430) (lf 7305658328797149446158) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1958059) (lf 3277151)))) (node (node (node (node (lf 286731) (lf 3482023) (lf 286731) (lf 286731)) (node (lf 7046766631) (lf 123159664394326) (lf 7046766631) (lf 7046766631)) (node (lf 15638077641) (lf 140747018567694) (lf 15638077641) (lf 15638077641)) (lf 16980484301)) (node (node (lf 10403029131) (lf 12214919222) (lf 10403029131) (lf 10403029131)) (node (lf 97318524477583) (lf 124804099964942) (lf 97318524477583) (lf 97318524477583)) (node (lf 16376332498) (lf 140748226527264) (lf 16376332498) (lf 16376332498)) (lf 16980549813)) (node (node (lf 84022336846697872777953286) (lf 139647037456462) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135802102669463) (lf 1022418281623388198) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510305311) (lf 1153040265150922822) (lf 6510305311) (lf 6510305311)) (lf 141304358953151)) (node (node (lf 34636696838159) (lf 98967589650476) (lf 34636696838159) (lf 34636696838159)) (node (lf 34638307647519) (lf 1153011673955860492) (lf 34638307647519) (lf 34638307647519)) (lf 128108608413863) (lf 3260721))) (node (node (node (lf 7158066364012550996100) (lf 3441021) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637881001) (lf 139653412798566) (lf 15637881001) (lf 15637881001)) (node (lf 51132458639373) (lf 6789122477532624715798) (lf 51132458639373) (lf 51132458639373)) (lf 17248936145)) (node (node (lf 1171471) (lf 963872583899070522) (lf 1171471) (lf 1171471)) (node (lf 11879702673) (lf 15234465812) (lf 11879702673) (lf 11879702673)) (node (lf 118211661586583) (lf 8560118003799113007142) (lf 118211661586583) (lf 118211661586583)) (lf 16712130743)) (node (node (lf 5972893717) (lf 1117012562409111559) (lf 5972893717) (lf 5972893717)) (node (lf 101717107974297) (lf 140754334122032) (lf 101717107974297) (lf 101717107974297)) (lf 8523472927) (lf 3547567)) (node (node (lf 1335331) (lf 117659421818926) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 882783596853755918) (lf 13624713411) (lf 13624713411)) (lf 13282196222757367775272) (lf 3309885))) (node (node (node (lf 1630343) (lf 139646903238686) (lf 1630343) (lf 1630343)) (node (lf 33538393350157) (lf 9371927891819419615318) (lf 33538393350157) (lf 33538393350157)) (node (lf 43435743043599) (lf 1153022669743390742) (lf 43435743043599) (lf 43435743043599)) (lf 974947)) (node (node (lf 5435957261) (lf 15436128358) (lf 5435957261) (lf 5435957261)) (node (lf 12550824083) (lf 1022405086678351898) (lf 12550824083) (lf 12550824083)) (node (lf 15101272279) (lf 1153030368069730352) (lf 15101272279) (lf 15101272279)) (lf 136905641238745)) (node (node (lf 14698111123) (lf 12080021534) (lf 14698111123) (lf 14698111123)) (node (lf 105016045559987) (lf 140754334285892) (lf 105016045559987) (lf 105016045559987)) (lf 140752589619408) (lf 3260687)) (node (node (lf 125905692565667) (lf 1008905279020580916) (lf 125905692565667) (lf 125905692565667)) (node (lf 1630279) (lf 6125039686479826386958) (lf 1630279) (lf 1630279)) (lf 909411) (lf 3293521))) (node (node (node (lf 1187973) (lf 981880385338818606) (lf 1187973) (lf 1187973)) (node (lf 8707709974640019669132) (lf 1022425976460066828) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1008921229187940496) (lf 1153018272367902752) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 1859795)) (node (node (lf 1543675923) (lf 1026932874152804428) (lf 1543675923) (lf 1543675923)) (node (lf 1098981675319574692) (lf 1022431475360464928) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6107586635) (lf 8560181064089500958776) (lf 6107586635) (lf 6107586635)) (lf 2072827)) (node (node (lf 18144022454295) (lf 17046683678) (lf 18144022454295) (lf 18144022454295)) (node (lf 1423171021246464044) (lf 6493893502061884063756) (lf 1423171021246464044) (lf 1423171021246464044)) (lf 107598678076771388835266596) (lf 3244321)) (node (node (lf 100616656707747) (lf 125356808634426) (lf 100616656707747) (lf 100616656707747)) (node (lf 5973286983) (lf 7231952417295469838350) (lf 5973286983) (lf 5973286983)) (lf 2056363) (lf 3424613)))) (node (node (node (node (lf 1204357) (lf 3539315) (lf 1204357) (lf 1204357)) (node (lf 3825606697) (lf 139652339056726) (lf 3825606697) (lf 3825606697)) (node (lf 13758980291) (lf 792721498568917012) (lf 13758980291) (lf 13758980291)) (lf 7449927759)) (node (node (lf 13624270987) (lf 963870384875814966) (lf 13624270987) (lf 13624270987)) (node (lf 105015105904783) (lf 140747018821646) (lf 105015105904783) (lf 105015105904783)) (node (lf 1761367) (lf 1153018272636338212) (lf 1761367) (lf 1761367)) (lf 2023543)) (node (node (lf 819738705199775878) (lf 1008923973335646294) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 135802505322647) (lf 1130512369261789222) (lf 135802505322647) (lf 135802505322647)) (node (lf 8523620431) (lf 140751984623704) (lf 8523620431) (lf 8523620431)) (lf 1153061709118619838)) (node (node (lf 1318945) (lf 11543363628) (lf 1318945) (lf 1318945)) (node (lf 105015911309487) (lf 6936804511016068513804) (lf 105015911309487) (lf 105015911309487)) (lf 9076870068535266394278) (lf 3473717))) (node (node (node (lf 565253) (lf 3383707) (lf 565253) (lf 565253)) (node (lf 3959808043) (lf 981902372551442510) (lf 3959808043) (lf 3959808043)) (node (lf 130306155323589) (lf 7674566193072293806102) (lf 130306155323589) (lf 130306155323589)) (lf 17248919761)) (node (node (lf 81605370723237347941498886) (lf 13691297868) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1466419) (lf 1022401787874983958) (lf 1466419) (lf 1466419)) (node (lf 1108004270019068054) (lf 891803991859052582) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 16577781975)) (node (node (lf 10805780631) (lf 1026943869403299936) (lf 10805780631) (lf 10805780631)) (node (lf 833265998702641304) (lf 1022431476971077688) (lf 833265998702641304) (lf 833265998702641304)) (lf 6510321745) (lf 3227913)) (node (node (lf 12013838499) (lf 1035923578652573742) (lf 12013838499) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 6051207674188580175886) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16712016103) (lf 3195205))) (node (node (node (lf 598023) (lf 11543830572) (lf 598023) (lf 598023)) (node (lf 97318390292645) (lf 8412724223781565628506) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750412365) (lf 1153030366324899862) (lf 53331750412365) (lf 53331750412365)) (lf 2023669)) (node (node (lf 9731956877) (lf 16644104312) (lf 9731956877) (lf 9731956877)) (node (lf 31339638464533) (lf 1022420479841370138) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709622509769) (lf 1153049059767681072) (lf 123709622509769) (lf 123709622509769)) (lf 141303956054201)) (node (node (lf 120409073868947) (lf 963870381587218462) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911276715) (lf 140752723689542) (lf 105015911276715) (lf 105015911276715)) (lf 1153045214162190496) (lf 3227925)) (node (node (lf 125906229502117) (lf 1135006070466002996) (lf 125906229502117) (lf 125906229502117)) (node (lf 98530627489893313900199942) (lf 7231844330904412749838) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1958125) (lf 3227993))) (node (node (node (lf 1253521) (lf 12080685108) (lf 1253521) (lf 1253521)) (node (lf 26941189349391) (lf 140754333827084) (lf 26941189349391) (lf 26941189349391)) (node (lf 1794259) (lf 828750298540867616) (lf 1794259) (lf 1794259)) (lf 8389599349)) (node (node (lf 10403111059) (lf 117656804573262) (lf 10403111059) (lf 10403111059)) (node (lf 31339772698647) (lf 140752723378208) (lf 31339772698647) (lf 31339772698647)) (node (lf 137453652033690) (lf 140749837140024) (lf 137453652033690) (lf 137453652033690)) (lf 2072701)) (node (node (lf 18144022421519) (lf 119852807864350) (lf 18144022421519) (lf 18144022421519)) (node (lf 16980091067) (lf 792710503452540940) (lf 16980091067) (lf 16980091067)) (lf 134705543946405) (lf 3260709)) (node (node (lf 127005338427555) (lf 119860458373196) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047028805) (lf 7010609502809062080526) (lf 7047028805) (lf 7047028805)) (lf 7315693645) (lf 3424615)))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (node (lf 11879653543) (lf 138553095848026) (lf 11879653543) (lf 11879653543)) (node (lf 14698504331) (lf 855775192826560532) (lf 14698504331) (lf 14698504331)) (lf 7449731119)) (node (node (lf 9887652990688889487364) (lf 1135007170581987382) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8781505959783715651726) (lf 124805307432980) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 47834326425623) (lf 140748494962724) (lf 47834326425623) (lf 47834326425623)) (lf 8121147447)) (node (node (lf 963870385950048390) (lf 1117010364258517078) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076626847213796245654) (lf 1044959919260631078) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 8523571287) (lf 141304359002337)) (node (node (lf 10625756950164884619280) (lf 125355869110316) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 105015844192430) (lf 828739303424589836) (lf 105015844192430) (lf 105015844192430)) (lf 66527500755045) (lf 3227961))) (node (node (node (lf 1105927) (lf 3539327) (lf 1105927) (lf 1105927)) (node (lf 11611234443) (lf 1135024762163740750) (lf 11611234443) (lf 11611234443)) (node (lf 936861435992506508) (lf 1153009475603660822) (lf 936861435992506508) (lf 936861435992506508)) (lf 15638077617)) (node (node (lf 95667109314694) (lf 14362386518) (lf 95667109314694) (lf 95667109314694)) (node (lf 12282405043) (lf 1130500273559961622) (lf 12282405043) (lf 12282405043)) (node (lf 1777753) (lf 1153022671488221232) (lf 1777753) (lf 1777753)) (lf 66527500640313)) (node (node (lf 14563942553) (lf 1117019159478976519) (lf 14563942553) (lf 14563942553)) (node (lf 1116994424628641944) (lf 1022425979681292348) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 6510223393) (lf 3178765)) (node (node (lf 1351717) (lf 112162266251316) (lf 1351717) (lf 1351717)) (node (lf 11953940559313576148996) (lf 7231799294908138962958) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 136904835899593) (lf 3162439))) (node (node (node (lf 335897) (lf 981879285827190828) (lf 335897) (lf 335897)) (node (lf 130304007577765) (lf 124803965157388) (lf 130304007577765) (lf 130304007577765)) (node (lf 12396644407632368042000) (lf 1153009475872096282) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 2007219)) (node (node (lf 10805715085) (lf 17046741118) (lf 10805715085) (lf 10805715085)) (node (lf 93091568007182266614972436) (lf 1044959918455324698) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16711950553) (lf 8560136028093227171896) (lf 16711950553) (lf 16711950553)) (lf 9445854497302812229816)) (node (node (lf 12684894363) (lf 639006) (lf 12684894363) (lf 12684894363)) (node (lf 9224227824150619963546) (lf 140754334384208) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1876195) (lf 3162391)) (node (node (lf 8412526040113556504708) (lf 117659958689846) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 963880284776317062) (lf 720654011879129102) (lf 963880284776317062) (lf 963880284776317062)) (lf 1941675) (lf 3178845))) (node (node (node (lf 1646745) (lf 98965106835508) (lf 1646745) (lf 1646745)) (node (lf 61026184060943) (lf 1022401787338113038) (lf 61026184060943) (lf 61026184060943)) (node (lf 14430134467) (lf 1153025968949411872) (lf 14430134467) (lf 14430134467)) (lf 8389566517)) (node (node (lf 14161240211) (lf 123154362794062) (lf 14161240211) (lf 14161240211)) (node (lf 93696104703966975552176150) (lf 1022420480512458788) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 68725987057755) (lf 1153035866433257532) (lf 68725987057755) (lf 68725987057755)) (lf 114852565098911132447113276)) (node (node (lf 2214846479) (lf 1008923970718318622) (lf 2214846479) (lf 2214846479)) (node (lf 1135011022429913260) (lf 7305586270103599759372) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 9003074083391570215076) (lf 3309863)) (node (node (lf 8486285992611741450374) (lf 139651667968076) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490512069) (lf 8560172033800502018062) (lf 13490512069) (lf 13490512069)) (lf 7315497005) (lf 3309929))))) (node (node (node (node (node (lf 155655) (lf 3457387) (lf 155655) (lf 155655)) (node (lf 2751782949) (lf 16912449614) (lf 2751782949) (lf 2751782949)) (node (lf 14564270277) (lf 1153035863346249742) (lf 14564270277) (lf 14564270277)) (lf 16980484325)) (node (node (lf 1812045835) (lf 1116991671687872519) (lf 1812045835) (lf 1812045835)) (node (lf 105015240155307) (lf 1022425976594284558) (lf 105015240155307) (lf 105015240155307)) (node (lf 16443449541) (lf 1153035864554209312) (lf 16443449541) (lf 16443449541)) (lf 16712114357)) (node (node (lf 1243022086067363844) (lf 136347495546887) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 135802505339063) (lf 140752723410980) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510305367) (lf 891820484533469252) (lf 6510305367) (lf 6510305367)) (lf 1139548161054703804)) (node (node (lf 34636696870927) (lf 1135030259721961502) (lf 34636696870927) (lf 34636696870927)) (node (lf 34638576082975) (lf 7305631306099873546252) (lf 34638576082975) (lf 34638576082975)) (lf 131407277777095) (lf 3522863))) (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (node (lf 15637749925) (lf 139653010145376) (lf 15637749925) (lf 15637749925)) (node (lf 51132727140421) (lf 140750239547412) (lf 51132727140421) (lf 51132727140421)) (lf 16040911023)) (node (node (lf 11611021453) (lf 102263507501114) (lf 11611021453) (lf 11611021453)) (node (lf 97318524526737) (lf 124807186710548) (lf 97318524526737) (lf 97318524526737)) (node (lf 135804250415303) (lf 7010591501604692099110) (lf 135804250415303) (lf 135804250415303)) (lf 17114800375)) (node (node (lf 5972893719) (lf 1026940570734198874) (lf 5972893719) (lf 5972893719)) (node (lf 94300641405253634983526424) (lf 1130512369932877872) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 8523538511) (lf 17249018081)) (node (node (lf 15100813465) (lf 98967723868206) (lf 15100813465) (lf 15100813465)) (node (lf 1597507) (lf 675618010907705358) (lf 1597507) (lf 1597507)) (lf 66527500738601) (lf 3440955))) (node (node (node (lf 1171591) (lf 119855827861534) (lf 1171591) (lf 1171591)) (node (lf 1417261) (lf 1144037459110920270) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 7674674279463350894614) (lf 5436465223) (lf 5436465223)) (lf 1153052362329948336)) (node (node (lf 5435957263) (lf 15033491552) (lf 5435957263) (lf 5435957263)) (node (lf 12282388643) (lf 124804636835862) (lf 12282388643) (lf 12282388643)) (node (lf 12691900403601495359512) (lf 1153029268558086192) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 136905775456473)) (node (node (lf 50031738707987) (lf 963864884028997662) (lf 50031738707987) (lf 50031738707987)) (node (lf 94905178124558541550600218) (lf 140754334220348) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 141302345441489) (lf 3162383)) (node (node (lf 95119098552483) (lf 125356405981236) (lf 95119098552483) (lf 95119098552483)) (node (lf 15369576645) (lf 1153003977508569102) (lf 15369576645) (lf 15369576645)) (lf 893027) (lf 3211601))) (node (node (node (lf 1253511) (lf 11678048302) (lf 1253511) (lf 1253511)) (node (lf 8707709976289488486564) (lf 1022408384273760268) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027432081) (lf 6789149504627947126816) (lf 14027432081) (lf 14027432081)) (lf 2056419)) (node (node (lf 14027202705) (lf 981896877879017548) (lf 14027202705) (lf 14027202705)) (node (lf 9002857885867424759972) (lf 1022420480244023328) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9150593986187843141784) (lf 7674737348549831868472) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 1024123)) (node (node (lf 12617777306) (lf 15435874334) (lf 12617777306) (lf 12617777306)) (node (lf 68723570860085) (lf 140754334580840) (lf 68723570860085) (lf 68723570860085)) (lf 57731139018789) (lf 3244315)) (node (node (lf 88859811084653856798556166) (lf 9298122883533751631926) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646665) (lf 1153012773601722382) (lf 1646665) (lf 1646665)) (lf 1859787) (lf 3318163)))) (node (node (node (node (lf 548875) (lf 3359091) (lf 548875) (lf 548875)) (node (lf 3288670245) (lf 125358687682646) (lf 3288670245) (lf 3288670245)) (node (lf 15638143177) (lf 1153049057485979662) (lf 15638143177) (lf 15638143177)) (lf 16980484269)) (node (node (lf 13624254603) (lf 918834388467810358) (lf 13624254603) (lf 13624254603)) (node (lf 131403519221927) (lf 1044959917650018318) (lf 131403519221927) (lf 131403519221927)) (node (lf 134154915823812) (lf 6789149506826970382372) (lf 134154915823812) (lf 134154915823812)) (lf 2007269)) (node (node (lf 84023517438318590189256710) (lf 981902375437156438) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015642841239) (lf 1130506871703568422) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510272591) (lf 140750776664134) (lf 6510272591) (lf 6510272591)) (lf 140204310388927)) (node (node (lf 2080563215) (lf 810742496161595436) (lf 2080563215) (lf 2080563215)) (node (lf 69823216672815) (lf 6789149493632830849036) (lf 69823216672815) (lf 69823216672815)) (lf 131407143297191) (lf 3309873))) (node (node (node (lf 106501) (lf 3473789) (lf 106501) (lf 106501)) (node (lf 1400875) (lf 139654889193596) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 6936696430122569564182) (lf 114912724082885) (lf 114912724082885)) (lf 16040730801)) (node (node (lf 43433863667727) (lf 1035930177937129530) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879686313) (lf 127558583386132) (lf 11879686313) (lf 11879686313)) (node (lf 135804116066455) (lf 1153022670817132582) (lf 135804116066455) (lf 135804116066455)) (lf 17114783975)) (node (node (lf 3825475609) (lf 1135026961925505114) (lf 3825475609) (lf 3825475609)) (node (lf 136901614297269) (lf 1022420481854636088) (lf 136901614297269) (lf 136901614297269)) (lf 12913153246644708950046) (lf 3383707)) (node (node (lf 2617548835) (lf 138550143057966) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 140747017977870) (lf 13624729795) (lf 13624729795)) (lf 13282196222757233557544) (lf 3350935))) (node (node (node (lf 139271) (lf 139647037456414) (lf 139271) (lf 139271)) (node (lf 33538124849165) (lf 8412724221582542372950) (lf 33538124849165) (lf 33538124849165)) (node (lf 5302181903) (lf 7010609507207108591638) (lf 5302181903) (lf 5302181903)) (lf 974899)) (node (node (lf 3288604689) (lf 15436144742) (lf 3288604689) (lf 3288604689)) (node (lf 1482805) (lf 1022407285701640218) (lf 1482805) (lf 1482805)) (node (lf 14564384969) (lf 1153035865627951152) (lf 14564384969) (lf 14564384969)) (lf 136905641107641)) (node (node (lf 12550627467) (lf 98961281417246) (lf 12550627467) (lf 12550627467)) (node (lf 105016045559979) (lf 1022431477910601798) (lf 105016045559979) (lf 105016045559979)) (lf 123709555343520) (lf 3326223)) (node (node (lf 125906229436579) (lf 1026919677798498356) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630151028807) (lf 6789122473134578204686) (lf 56630151028807) (lf 56630151028807)) (lf 909355) (lf 3342673))) (node (node (node (lf 1253509) (lf 1008901983103090734) (lf 1253509) (lf 1253509)) (node (lf 8707709976289488437388) (lf 1022431474018287628) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728595) (lf 7231952427191074488352) (lf 1728595) (lf 1728595)) (lf 1859763)) (node (node (lf 1812111379) (lf 1117004866700378188) (lf 1812111379) (lf 1812111379)) (node (lf 1098981675520925860) (lf 1022435873407041568) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 6107586587) (lf 1153030368606601272) (lf 6107586587) (lf 6107586587)) (lf 2089211)) (node (node (lf 18144022454287) (lf 981896874993221662) (lf 18144022454287) (lf 18144022454287)) (node (lf 103916399665325) (lf 7674485122781442850828) (lf 103916399665325) (lf 103916399665325)) (lf 130307766132933) (lf 3277089)) (node (node (lf 127005338443943) (lf 138550948364346) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047028807) (lf 7305739393590442262542) (lf 7047028807) (lf 7047028807)) (lf 1663147) (lf 3457381)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 7046832169) (lf 123159932829786) (lf 7046832169) (lf 7046832169)) (node (lf 14698520779) (lf 828750296124751892) (lf 14698520779) (lf 14698520779)) (lf 7449927727)) (node (node (lf 11476885643) (lf 981884783385329718) (lf 11476885643) (lf 11476885643)) (node (lf 105015105872015) (lf 140754333843470) (lf 105015105872015) (lf 105015105872015)) (node (lf 5973401671) (lf 7674674287159932289060) (lf 5973401671) (lf 5973401671)) (lf 8523817079)) (node (node (lf 963853893275631750) (lf 1026938371710943318) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 135801968320663) (lf 1022431475763118118) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510207007) (lf 140753058463836) (lf 6510207007) (lf 6510207007)) (lf 1153061709118554302)) (node (node (lf 53328528793625) (lf 117659287601196) (lf 53328528793625) (lf 53328528793625)) (node (lf 140200551866551) (lf 7231952416195958210572) (lf 140200551866551) (lf 140200551866551)) (lf 9076843046387410583718) (lf 3522869))) (node (node (node (lf 1155205) (lf 3408255) (lf 1155205) (lf 1155205)) (node (lf 11745468587) (lf 1008923970718318670) (lf 11745468587) (lf 11745468587)) (node (lf 114912724033677) (lf 7969714098252183502870) (lf 114912724033677) (lf 114912724033677)) (lf 15906513073)) (node (node (lf 783705509597364358) (lf 13691314252) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3691421747) (lf 1022405086409916438) (lf 3691421747) (lf 3691421747)) (node (lf 9076770979996205891734) (lf 1153030367398641702) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16577781943)) (node (node (lf 12416393367) (lf 1035951068658057312) (lf 12416393367) (lf 12416393367)) (node (lf 1116994424628740264) (lf 124806918537272) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 6510321697) (lf 3260681)) (node (node (lf 11476983971) (lf 8486511175887282241582) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 6789077437138304417806) (lf 1613893) (lf 1613893)) (lf 16712016101) (lf 3227973))) (node (node (node (lf 204817) (lf 918828890909671468) (lf 204817) (lf 204817)) (node (lf 103915728511147) (lf 9371954915616207143002) (lf 103915728511147) (lf 103915728511147)) (node (lf 101553310987325458780586000) (lf 936831192039817238) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2056437)) (node (node (lf 10805715087) (lf 16912523388) (lf 10805715087) (lf 10805715087)) (node (lf 33538661720085) (lf 1022425977399590938) (lf 33538661720085) (lf 33538661720085)) (node (lf 136904298930391) (lf 7010609525898806263864) (lf 136904298930391) (lf 136904298930391)) (lf 136904835801273)) (node (node (lf 120409073868939) (lf 12482723870) (lf 120409073868939) (lf 120409073868939)) (node (lf 105015911211163) (lf 140754334302278) (lf 105015911211163) (lf 105015911211163)) (lf 1153045214162190496) (lf 3277077)) (node (node (lf 6641602578041397330052) (lf 8486511179185817124916) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217821732469624815622) (lf 7305631307199385174030) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1941731) (lf 3277145))) (node (node (node (lf 1384593) (lf 12080701492) (lf 1384593) (lf 1384593)) (node (lf 26941189316623) (lf 124804099375118) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728707) (lf 8560118000500578123808) (lf 1728707) (lf 1728707)) (lf 8121131109)) (node (node (lf 12013723795) (lf 119855693643854) (lf 12013723795) (lf 12013723795)) (node (lf 34638307581975) (lf 140754333990944) (lf 34638307581975) (lf 34638307581975)) (node (lf 137453651968154) (lf 1153025970828460092) (lf 137453651968154) (lf 137453651968154)) (lf 14020088513050675347548)) (node (node (lf 34636831121431) (lf 123151745400862) (lf 34636831121431) (lf 34636831121431)) (node (lf 12685058221) (lf 882782497342128140) (lf 12685058221) (lf 12685058221)) (lf 9003074085041039229124) (lf 3309861)) (node (node (lf 127005875298467) (lf 123158993305676) (lf 127005875298467) (lf 127005875298467)) (node (lf 5973352521) (lf 1153024868229808142) (lf 5973352521) (lf 5973352521)) (lf 7315693613) (lf 3457383)))) (node (node (node (node (lf 1597575) (lf 3473785) (lf 1597575) (lf 1597575)) (node (lf 12416524455) (lf 139652607492186) (lf 12416524455) (lf 12416524455)) (node (lf 981896882577490058) (lf 140749299908628) (lf 981896882577490058) (lf 981896882577490058)) (lf 1958119)) (node (node (lf 9887797105876965343236) (lf 1144014369970962486) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8781505959233624260750) (lf 124805575901204) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839052823) (lf 6789194543922755797030) (lf 5839052823) (lf 5839052823)) (lf 8523800679)) (node (node (lf 1253401) (lf 1117010364392734806) (lf 1253401) (lf 1253401)) (node (lf 9076653868811560468630) (lf 140748629237798) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6107619359) (lf 17249067257)) (node (node (lf 1297089471455674392) (lf 138550008840236) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 1144019321196298414) (lf 8560117989505461846028) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 57731273498665) (lf 3309881))) (node (node (node (lf 122887) (lf 1089566) (lf 122887) (lf 122887)) (node (lf 11745452195) (lf 1144031961552699470) (lf 11745452195) (lf 11745452195)) (node (lf 8707800064226900869260) (lf 7674584207470803320854) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 17248690353)) (node (node (lf 1187857) (lf 14362402902) (lf 1187857) (lf 1187857)) (node (lf 12550840499) (lf 1022420479572934678) (lf 12550840499) (lf 12550840499)) (node (lf 53332287348809) (lf 1153024870511509552) (lf 53332287348809) (lf 53332287348809)) (lf 13872496543863466164312)) (node (node (lf 14564139161) (lf 1135033558861054054) (lf 14564139161) (lf 14564139161)) (node (lf 1116994424494424216) (lf 1130512370738184252) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 53332555800657) (lf 3195149)) (node (node (lf 55528894341157) (lf 12080234548) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953940561512800755716) (lf 7305586271203111387150) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 16712016073) (lf 3227975))) (node (node (node (lf 598041) (lf 1116987274514333740) (lf 598041) (lf 598041)) (node (lf 103915728511117) (lf 1022399588180606988) (lf 103915728511117) (lf 103915728511117)) (node (lf 123709085556937) (lf 1153018271965249562) (lf 123709085556937) (lf 123709085556937)) (lf 2056439)) (node (node (lf 11879456909) (lf 17046683655) (lf 11879456909) (lf 11879456909)) (node (lf 101716973740197) (lf 1022407286104293408) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101272217) (lf 1153024871048380472) (lf 15101272217) (lf 15101272217)) (lf 9187586568371679461560)) (node (node (lf 12684845197) (lf 14362001438) (lf 12684845197) (lf 12684845197)) (node (lf 9224218816401005428890) (lf 140751984681048) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1892579) (lf 3211543)) (node (node (lf 8412526040113757855876) (lf 119858981978166) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1035937878814244998) (lf 8560009904213916385294) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1958115) (lf 3244381))) (node (node (node (lf 1646761) (lf 963869285364187188) (lf 1646761) (lf 1646761)) (node (lf 25841409253391) (lf 1022405085873045518) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430134419) (lf 7305793446681575456800) (lf 14430134419) (lf 14430134419)) (lf 7852564533)) (node (node (lf 945853788618670227) (lf 125353386082382) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 93696104730988573316399126) (lf 1022425978070679588) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 68725718605901) (lf 1153040264479834172) (lf 68725718605901) (lf 68725718605901)) (lf 1153060609606975724)) (node (node (lf 4228128799) (lf 1135024762163740702) (lf 4228128799) (lf 4228128799)) (node (lf 1564735) (lf 6125039685380314759180) (lf 1564735) (lf 1564735)) (lf 1892455) (lf 3440941)) (node (node (lf 8486322021408760414342) (lf 14362001486) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14027399367) (lf 1153029266276384782) (lf 14027399367) (lf 14027399367)) (lf 1941733) (lf 3342697))))) (node (node (node (node (node (lf 548871) (lf 3539307) (lf 548871) (lf 548871)) (node (lf 3288670247) (lf 17046683726) (lf 3288670247) (lf 3288670247)) (node (lf 15638012101) (lf 1153040261392826382) (lf 15638012101) (lf 15638012101)) (lf 15906676941)) (node (node (lf 1812062219) (lf 1135006071070359604) (lf 1812062219) (lf 1812062219)) (node (lf 97318524510351) (lf 1130512367651176462) (lf 97318524510351) (lf 97318524510351)) (node (lf 134154915823812) (lf 1153040262600785952) (lf 134154915823812) (lf 134154915823812)) (lf 16980549861)) (node (node (lf 1237015) (lf 138547391594574) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 140754334023716) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510305359) (lf 140750642446404) (lf 6510305359) (lf 6510305359)) (lf 2089087)) (node (node (lf 2080595983) (lf 1144037459110920222) (lf 2080595983) (lf 2080595983)) (node (lf 69823216705583) (lf 7674566187574735667212) (lf 69823216705583) (lf 69823216705583)) (lf 131407277777063) (lf 3211569))) (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (node (lf 12416589993) (lf 138553766936676) (lf 12416589993) (lf 12416589993)) (node (lf 44535388872717) (lf 5903651740395191353366) (lf 44535388872717) (lf 44535388872717)) (lf 17114718383)) (node (node (lf 13758734477) (lf 102263641718842) (lf 13758734477) (lf 13758734477)) (node (lf 11879702701) (lf 124807857881108) (lf 11879702701) (lf 11879702701)) (node (lf 119311441649815) (lf 7231952430489609371686) (lf 119311441649815) (lf 119311441649815)) (lf 16712130791)) (node (node (lf 2214797333) (lf 1026940570868416602) (lf 2214797333) (lf 2214797333)) (node (lf 11511308765289750265880) (lf 1022431476434206768) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 5839118367) (lf 1157564759124410592)) (node (node (lf 15100813457) (lf 102266258800686) (lf 15100813457) (lf 15100813457)) (node (lf 4765294659) (lf 720654007852498958) (lf 4765294659) (lf 4765294659)) (lf 13282128667113555558440) (lf 3473723))) (node (node (node (lf 1237127) (lf 123154362794014) (lf 1237127) (lf 1237127)) (node (lf 33538393350181) (lf 8265123247394833252438) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535523106831) (lf 7969822184643240591382) (lf 44535523106831) (lf 44535523106831)) (lf 1153052362061512880)) (node (node (lf 2214731789) (lf 15301910628) (lf 2214731789) (lf 2214731789)) (node (lf 12282388627) (lf 1044959918186889238) (lf 12282388627) (lf 12282388627)) (node (lf 103972048137830297584074776) (lf 891809489417191472) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 136905775325369)) (node (node (lf 10404368998033136959498) (lf 1008900880973791262) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 94905178115550791936065562) (lf 1022431477373730878) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 123709622460577) (lf 3211535)) (node (node (lf 99517145063587) (lf 138550545711156) (lf 99517145063587) (lf 99517145063587)) (node (lf 15369609413) (lf 5903651735997144842254) (lf 15369609413) (lf 15369609413)) (lf 1007725) (lf 3244369))) (node (node (node (lf 1384583) (lf 95666571952174) (lf 1384583) (lf 1384583)) (node (lf 8707655931444491223180) (lf 1022413881831981068) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15101206729) (lf 6789194540624220913696) (lf 15101206729) (lf 15101206729)) (lf 2056403)) (node (node (lf 7674638256168252850316) (lf 981896878013235276) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1098981675520925874) (lf 1022421579755667488) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1794139) (lf 7969885253729721565240) (lf 1794139) (lf 1794139)) (lf 1040507)) (node (node (lf 12617728140) (lf 16643981342) (lf 12617728140) (lf 12617728140)) (node (lf 68723570860077) (lf 5534662810227242549260) (lf 68723570860077) (lf 68723570860077)) (lf 107598678076773038304280644) (lf 3178785)) (node (node (lf 88859811120682653817520134) (lf 12482887738) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4899528773) (lf 1153018271159943182) (lf 4899528773) (lf 4899528773)) (lf 1859755) (lf 3375461)))) (node (node (node (node (lf 286739) (lf 3391859) (lf 286739) (lf 286739)) (node (lf 3825541157) (lf 126458199326806) (lf 3825541157) (lf 3825541157)) (node (lf 1663051) (lf 720658405899026452) (lf 1663051) (lf 1663051)) (lf 15906480301)) (node (node (lf 10403045515) (lf 100064484245558) (lf 10403045515) (lf 10403045515)) (node (lf 105015240155279) (lf 140747018625038) (lf 105015240155279) (lf 105015240155279)) (node (lf 16376283332) (lf 7010510435711887654948) (lf 16376283332) (lf 16376283332)) (lf 16443547829)) (node (node (lf 84023517546404981246148614) (lf 981902375571374166) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 100617327796375) (lf 1130507971215212582) (lf 100617327796375) (lf 100617327796375)) (node (lf 8523620439) (lf 1153040265822011472) (lf 8523620439) (lf 8523620439)) (lf 1153061709118619886)) (node (node (lf 4228112407) (lf 102266124582956) (lf 4228112407) (lf 4228112407)) (node (lf 69823216672799) (lf 7674638245168773726220) (lf 69823216672799) (lf 69823216672799)) (lf 135805189808295) (lf 3391797))) (node (node (node (lf 172037) (lf 3539325) (lf 172037) (lf 172037)) (node (lf 3154485291) (lf 1008918473160114252) (lf 3154485291) (lf 3154485291)) (node (lf 114912724082829) (lf 7010483406417541988374) (lf 114912724082829) (lf 114912724082829)) (lf 17248919785)) (node (node (lf 81604190059559036492267526) (lf 1116994970222804999) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11879686289) (lf 17181728788) (lf 11879686289) (lf 11879686289)) (node (lf 1108004270019068102) (lf 1153024869840420902) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 17114783959)) (node (node (lf 5972959257) (lf 1144034161180262490) (lf 5972959257) (lf 5972959257)) (node (lf 136901614280873) (lf 1022425979412856888) (lf 136901614280873) (lf 136901614280873)) (lf 1843297) (lf 3178761)) (node (node (lf 11208532131) (lf 139649654702126) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 5682272792713718054926) (lf 14161600707) (lf 14161600707)) (lf 15638257893) (lf 3547567))) (node (node (node (lf 204807) (lf 810742499852582956) (lf 204807) (lf 204807)) (node (lf 90673421238059478307651620) (lf 9371954913417183887446) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 61028197523471) (lf 1153024868766679062) (lf 61028197523471) (lf 61028197523471)) (lf 811059)) (node (node (lf 5436088337) (lf 16644087928) (lf 5436088337) (lf 5436088337)) (node (lf 33538930286629) (lf 1022408385213284378) (lf 33538930286629) (lf 33538930286629)) (node (lf 16711885015) (lf 1153040263674527792) (lf 16711885015) (lf 16711885015)) (lf 141303956185305)) (node (node (lf 14698111115) (lf 1008905279020367902) (lf 14698111115) (lf 14698111115)) (node (lf 105016045559963) (lf 124807858061382) (lf 105016045559963) (lf 105016045559963)) (lf 140752589619360) (lf 3178773)) (node (node (lf 125905692598437) (lf 1035926877187457076) (lf 125905692598437) (lf 125905692598437)) (node (lf 56630151012419) (lf 6936696425724523053070) (lf 56630151012419) (lf 56630151012419)) (lf 811051) (lf 3178841))) (node (node (node (lf 1384581) (lf 1035923580867362862) (lf 1384581) (lf 1384581)) (node (lf 1433647) (lf 124803965747212) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 7305739403486046912544) (lf 6107619411) (lf 6107619411)) (lf 1728691)) (node (node (lf 5570207763) (lf 1135019265209892940) (lf 5570207763) (lf 5570207763)) (node (lf 1499191) (lf 124805307924512) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 936849883737489464) (lf 120410684874907) (lf 120410684874907)) (lf 2056411)) (node (node (lf 34636831121435) (lf 1008918473160097822) (lf 34636831121435) (lf 34636831121435)) (node (lf 12685107381) (lf 1152999579327774732) (lf 12685107381) (lf 12685107381)) (lf 134705812644005) (lf 3326241)) (node (node (lf 127005875314855) (lf 139650460008506) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436416069) (lf 7674674275065304383502) (lf 5436416069) (lf 5436416069)) (lf 9224444023323630321834) (lf 3539301)))) (node (node (node (node (lf 1138823) (lf 3408249) (lf 1138823) (lf 1138823)) (node (lf 7046897705) (lf 125358956118106) (lf 7046897705) (lf 7046897705)) (node (lf 13758980235) (lf 87967104499732) (lf 13758980235) (lf 13758980235)) (lf 8523735119)) (node (node (lf 13624369291) (lf 1008906381149601846) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959783715651750) (lf 124804636262420) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5973401623) (lf 1153022670682914852) (lf 5973401623) (lf 5973401623)) (lf 8121147495)) (node (node (lf 7896026202252887867526) (lf 1026938371845161046) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651925158) (lf 1022435873809694758) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8523620383) (lf 1148555360443678910)) (node (node (lf 53328528793617) (lf 119858310889516) (lf 53328528793617) (lf 53328528793617)) (node (lf 140200551866543) (lf 7305739392490930634764) (lf 140200551866543) (lf 140200551866543)) (lf 9076870067985174806694) (lf 3424567))) (node (node (node (lf 1351813) (lf 3441023) (lf 1351813) (lf 1351813)) (node (lf 11611234467) (lf 1026938369496236110) (lf 11611234467) (lf 11611234467)) (node (lf 130305886822541) (lf 720658409925640214) (lf 130305886822541) (lf 130305886822541)) (lf 17248886993)) (node (node (lf 79174434898054) (lf 1089614) (lf 79174434898054) (lf 79174434898054)) (node (lf 3959857203) (lf 1022407285433204758) (lf 3959857203) (lf 3959857203)) (node (lf 1108004270018969750) (lf 140748629180454) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 16577650871)) (node (node (lf 14563877015) (lf 1035953267681312868) (lf 14563877015) (lf 14563877015)) (node (lf 1116994424628740248) (lf 1044959920468590648) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 6510288977) (lf 3293449)) (node (node (lf 12013854883) (lf 102266661453876) (lf 12013854883) (lf 12013854883)) (node (lf 11953832472922519257092) (lf 6936651389728249266190) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 15638241481) (lf 3260741))) (node (node (node (lf 335889) (lf 94566926106668) (lf 335889) (lf 335889)) (node (lf 103915728511141) (lf 9371972933313251541088) (lf 103915728511141) (lf 103915728511141)) (node (lf 12396576851988690042896) (lf 1153040261929697302) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2007267)) (node (node (lf 11879456911) (lf 16912539772) (lf 11879456911) (lf 11879456911)) (node (lf 93091568025198314593337380) (lf 1022431474957811738) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 136903762043033) (lf 7674692312553558081592) (lf 136903762043033) (lf 136903762043033)) (lf 9445854497302812360920)) (node (node (lf 981886983751221386) (lf 1008908577555300382) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9224227824150620029098) (lf 124808529150032) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 827491) (lf 3293461)) (node (node (lf 8412490009117514285188) (lf 102266795671606) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821735768226848774) (lf 7674566188674247294990) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 2056429) (lf 3293529))) (node (node (node (lf 1646737) (lf 918833288956182580) (lf 1646737) (lf 1646737)) (node (lf 61026184060967) (lf 1022399588314824718) (lf 61026184060967) (lf 61026184060967)) (node (lf 1728659) (lf 7010609512704666730528) (lf 1728659) (lf 1728659)) (lf 8121131061)) (node (node (lf 14161207443) (lf 119855827861582) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 1022408385884373028) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1126020317460381850) (lf 1153029269363392572) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 14020088513050675347516)) (node (node (lf 2214846487) (lf 138546787237918) (lf 2214846487) (lf 2214846487)) (node (lf 16980091061) (lf 5903633720499123699724) (lf 16980091061) (lf 16980091061)) (lf 9003074085041039229092) (lf 3162407)) (node (node (lf 127005875364007) (lf 125358016593996) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047094345) (lf 1153025967741452302) (lf 7047094345) (lf 7047094345)) (lf 8389501005) (lf 3211625)))) (node (node (node (node (lf 1204363) (lf 3539321) (lf 1204363) (lf 1204363)) (node (lf 15637749927) (lf 125359358771296) (lf 15637749927) (lf 15637749927)) (node (lf 1679437) (lf 101161244229652) (lf 1679437) (lf 1679437)) (lf 2089199)) (node (node (lf 9887797121270128132100) (lf 12483338298) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1450033) (lf 124805710135316) (lf 1450033) (lf 1450033)) (node (lf 65426780905495) (lf 792724800056721446) (lf 65426780905495) (lf 65426780905495)) (lf 8523800631)) (node (node (lf 1677910037) (lf 1144031962157006934) (lf 1677910037) (lf 1677910037)) (node (lf 1515577) (lf 140748629434406) (lf 1515577) (lf 1515577)) (lf 8523571279) (lf 17249067233)) (node (node (lf 1297089471455674384) (lf 139649520484396) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 139650796044470) (lf 1153024868095590412) (lf 139650796044470) (lf 139650796044470)) (lf 66527500755017) (lf 3326265))) (node (node (node (lf 188423) (lf 1105950) (lf 188423) (lf 188423)) (node (lf 12550791339) (lf 1008926169741606990) (lf 12550791339) (lf 12550791339)) (node (lf 1062963875027697804) (lf 1153018271696814102) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 1153052362330144976)) (node (node (lf 1140973581) (lf 14630821978) (lf 1140973581) (lf 1140973581)) (node (lf 12148170915) (lf 1022425977131155478) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769431) (lf 1153025970023153712) (lf 66526963769431) (lf 66526963769431)) (lf 13872496543863466164280)) (node (node (lf 972878685320454294) (lf 1135033558995271782) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1531963) (lf 1022431477239513148) (lf 1531963) (lf 1531963)) (lf 53332555800609) (lf 3244301)) (node (node (lf 88253503491431971867082756) (lf 117659824472116) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13758931139) (lf 7969669057857863204878) (lf 13758931139) (lf 13758931139)) (lf 16712016041) (lf 3260743))) (node (node (node (lf 79791760605869320014184452) (lf 1135001673023848492) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130304812916909) (lf 1022401787203895308) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027432137) (lf 1153022670011826202) (lf 14027432137) (lf 14027432137)) (lf 2023651)) (node (node (lf 14026940557) (lf 17046757502) (lf 14026940557) (lf 14026940557)) (node (lf 103916265447589) (lf 1022408385615937568) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711885001) (lf 1153025970560024632) (lf 16711885001) (lf 16711885001)) (lf 9445854497302006923448)) (node (node (lf 12684894349) (lf 14630469662) (lf 12684894349) (lf 12684894349)) (node (lf 9224227823600260169882) (lf 140754334449752) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1859779) (lf 3227927)) (node (node (lf 1368103) (lf 123157516910646) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 1153009475066789902) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2056431) (lf 3277149))) (node (node (node (lf 7379454317793767374980) (lf 1026919677798285319) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 34637770711055) (lf 1022407284896333838) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698569923) (lf 8560172043696106668064) (lf 14698569923) (lf 14698569923)) (lf 16980582645)) (node (node (lf 1243006692703223812) (lf 126452763508814) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 105015777091763) (lf 1022431475628900388) (lf 105015777091763) (lf 105015777091763)) (node (lf 68725987057741) (lf 140750105575484) (lf 68725987057741) (lf 68725987057741)) (lf 9445872513900345131196)) (node (node (lf 17044242358287) (lf 1008926169741606942) (lf 17044242358287) (lf 17044242358287)) (node (lf 34638576148527) (lf 6493974566855176880140) (lf 34638576148527) (lf 34638576148527)) (lf 57731273252903) (lf 3457325)) (node (node (lf 8486322024707362447494) (lf 14630469710) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14564270279) (lf 891790797719519246) (lf 14564270279) (lf 14564270279)) (lf 2072813) (lf 3359083))))))
set_option maxRecDepth 524288 in
private def p21121 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39432a865d0db224942ab84ea8c232d94590857f16a913ae2ef86650cba356c2c9822700fe012c37786ed0dc61bc446f88a111822334308869d0ee20a9c429823106ce249c1bd832d11160ae42758d8e8ee31bb446f869d0c221bbc46086f111421b8c432838704661dc4196887506ca0adc1a184eb8f4e1e94405881b100a20442e884eb0ca11dc637688df0de222844328387073a222c0f08b0e8b5b16f4332865d0bbe1bc432a85ad0ee223242da86410c7e15d436c8577044e039401c807f1ab6012c2c988d711422334493836706ca214c0e98874924f2d0c586857f167923262de85df124e232411385bf0c8116f632e85df0caa16f431f84090dad23263b885ad13d6289c3788b4511920abc49949eb8ee216b42f585df0de219145138b451192037c134893393d60d9c4cd48c9918e232403f493181c601fa493c5ad168a24c44938365144d24c637889ea924f19a432a82e713891dc62d686690de2195449285b5168a1dc459c82e715620b444e247718b6a289c2da8770924b197432a86d7027a1b623b8cd4d06ca27aa2d6c65d0caa16b436d89270ee204ec57a4771924e195432e85ad0db216f42df86db1a3e289c57a89250bbe19145ad877101c201fc6a9804516aa2a5422388fc924f195432e85ad0db21b6c68f8a27124e24cc4988a31146d290e1e888fc946f197432a86db0dde136c2678a530a362932518cb5b0a822d8a498c5bd0b7e24965b186ef09b6249427d8a43126124964928a5308ca13fc5184933924e195432e85ad0db216cc2de86db1a3e019426b813715921bbc1f08b551266127452449279a3e1bb45144925924e249403f49338a36147c51b4931926224cc03f4a438dde1bb42348a4314ae147c52947358e6a03fc40487548b5b16b436a8de58cce195424547f78fee1cca475c7d30fef20543e3477196b617a401c8035087a2d2c539842711d516b668f865d0bbe195435c86410c7e1b5c11380e5081204f45b28de5048a097412b8a73160e00b41088de70b5a1fdc4118771038206b459088c71ab5379e1f683f316aa2d2c025803900fd379611386f106f60ac41968de5118e17ac2ef8d5b00fe011414e4de58dda1bc41cf4d1f8cca177c37886550b6a347c320857704ae0dea6f1c0d900fd378609e807e9bbf147c51d4d1f8cca197434285b50db20b7c2bb434584620d9c1a244918dd6347a244c4890cb212426e5c6ef09ea13cc2f08dca9bbb0ebc1d484869bb70b2c16484129b4b1bb43138da49b1b1bbc6c64dd98dd636326ebc0e10351375623984f09ba704f411380e500fd1ea63d787a89ba31e646e7c80b0fe9363e37483831b1d1c2637482b907020d0a326c6e70e1219341a14dcd9a7e20926e5c6610e2d372606b80b68b030f442c04dc7880e01fa6e2c41508e613da6cdc6f11a360d7468e82c90596366a6e1c3730de217fc68f4d3b8de21c04381865b1a751d8e41087629b03360402f4d1b8de217b412082431a351e6e3b588150f351e763f2879c9b73132c6dc4dc1900a17426dfc61f0e1d36f6357870e904f1bc4279866f06bd1ca639488268e5b1cb441286f69b7708fc2f74db988e212ca6dac60f1b6936de25d848a9b6b029c1344db38d121c0269ac6f11a6936c630f87149b5f03cc08d4dad88ea11dc01544b784520ac2258c4b70cc212c26d5c6190dce1a7c1c687089b531b9c34e86110e11369e38c87109b4b0e5c3884da387321c426d0c55d0ac207ea3ffc72d0ffe17426cfc5d1104a20cc3ff4d9d89ba01fa6cdc41b083200aa209c417082600aa6ccc097076203ec0154d978abe15840154d958c161c0a6c3c6e70e1120c62ad86870c0a15da3c2cd8710611cae39587848fe7206c3f94d9386e20d5a6c8c0a704d5363e15c83429b1b1a2437e4d8b827a0cf26c4c4790971361e41988248f07202c3c14d85817602e400f80730229360e02481f90c4a35226c0c8090e6935fe163867101ee0c622c3c3a907b90a360248587051a07ea6bec039011a10c40544d7b806e08640d781d885db0c0c19942e385c6196c1764d798092086c14481f89aef1d446bac8230ed135ce23c84f29ae3031c0cc4d6f857a0d5a6b6c1130d6e04526b5c6630cde12ba6b4c58b080235526b3c1af03ad359634882e69ac3012c6b04d638ab6157c1e44c7f95d20fa45754c7d98fa32041f38c7e98fb0fb41f98c7c9ac30eb41ed4d5f87f60ff421c4d5d8de208e42f74d55809235526adc049043a01fa6acc39b0c4e0e7a6abc4150bdd1e1e41187869aab07f401483de9aa7012c200807e9aa3157437686ad0ce1353e0af82ea900317442c1880110521fc26a4c2191a91353619885b51389352e09c81a89a9301240d781fc9a8f012410d81fe8f7720843dd445d88ba01fa6a2c6eb0c0a1a1c37f4d43881601fa6a0c5c50b9219441a1881110361e9269fc8330f4134f637382b90d3e0d246948708866f155c33e85f5066d34ee2ed83569a730af41754d378ab615d269ac35906b6196c2ed87049a671adc3384d318dde105427b4d2f880a1b5a0a1c14306910f061e0802a9a5b156c1e3857a9a5719ec2fc83690ded34a641a8d2790521e8a692c2b706850cde0de856a866b0cdc03c83349a4719cc2fb86f69a4320cc4184d1f8d121c1268ec4f70cde0d7268dc4f708fe12040154d19875a0f8a68bc6b10e2d) (ReplayFast.packedGroup 6 0x180c4eb4b2580923682590c0391ac5091e125824717152c6e1f484ea962702d404880930bdd2c3e1ef855f075e19c2586c5e704860904338847d88f611f40154b0782d2059404580a895eb03645604ac9846a036406f82991a92099a1d6c3ad07b92b0604980b692fb2b04292852b12f92b064bb852914752aee34085b50dad2ac62fa81bd049d2a0602584b089c31a0c27086da8aeb1a04697857494af1aa434184cf0db51b86238848c8dbf1b7c32986e094971b5c36c813d0665291e033801b03b10c76023804906391cb6372872c8b07156430a86a303c2160a26ac03909a91fd633c85f10def1b9437b47f18aba2a0221ec23904cd018646a86e5007216f421e806113ae1fc4463887310a217c433c889d11122ac444f823106ce1fd43f688db0e5a363a3f6c6a50fd91fd615c89d710a20d9c11880390b7a231c33c85f10dca0df452b47f180c2275c46a80390b7a00dc16688c710a20da40de8a4700c222dc46d86a51b491dfe405877e8f47326461182d319b9135626d8488884300d401c846108850186030866b0cae1952030c0390b7a018400a803700de10f421084d50e0e292c4638863113e21cc2ab861904660e1c44e81f911120e74540869f0572232c0f08cb1191e15942c187f10fea20a440587a30f32363c17b836115730c7c1714ab186de00dc3428d3889ab135452588db0d4a0e6c3f64a4b806e21cc3428a4a89ab22744394421807216f4030801500de10840fc8a8115621354383806d059a01bc1998061002a07e401b839d10c6227c44488cb070e078455c44d589aa231a55ccca518360b4c64744d59112218c46581e100c201bc00a81f9006e135442881bd19212ac621e88db0d4a36fa37cc6e50df12a1e1198d24950316cc353866684ab09542f74421807216f446386ab11aa0b3421e842115020dec01b885106d206f464c4a81900a29ce46d88b78f4220f2402c3950fd91e8629588b6884323542f885570d5619ec3728035007210f453987ed11b6218c30c8a81113e0d9411982b7070e0d0c3d087a71066202c41288050df6174420784411166108c2108ba095030b0c11c8d9294f300d40b44a7391aa0df42f8867b0dca218c26a889f06ca08cc15b8a5786861cb639687a089431284338489d8d0a2272529c6e904660dfc1a144d5806a00dc26a4a4f806e292e15e836f05d5291e1bd8c9893af00d401b82a7046a099a4c7c5e30c89227601b82bb065a0ba23fbc20516350a1e143828f06bd17ae02f85eb0141135611c84d48fdb187c3884733806e00e46468cab0aca329a333c61d0b25195601c848e8bd311cc24745bd8ab616f218bc2c3062d16f634085b50ae913561b8826a887b135401a80390b7a17a421e84410072199c32a873300d611aa3a2c4cf095d19a640587ec887b135401a80390bd210f401a80390cd222ca399c4db091919a65ad8b4b084e29ca1c7c955071e275a32ec8150e66017a2a1c7cd03361eb43b744eb88b21fdc02f44d792920e1c4aa44d589ae195432e85bd09d616fc2ef84d50c8a19a444e8af50a861b543a284e100fd1f4e3f5881b10551d1659c812d16b6033c06e80d7055629cc54a8083007a1f4c058874510421d9c6b847d38dda1bc40bc83a11691150e5ad86550cba227457a80cf0d722d7c1fa812f0a8611643e388150fa6132226bc6550cba16f427585bf0bbe13543228669113a16cc35c8b5b15ea033c26b86db16be04bc2a18a4716b62d7c1fa86670cba124c26387d3102a1f1c22d8a4b131e12d406b8a4d826a01fa525c587169610945b144d796b6292c26b807f01ae112454a4a4b96b6291e1f0844516a928f614481fa913b18442d686da91231f3c3adc8210eb516b609c85ac8cd3011402586690daa22444c7889c901f20a44078650931f2d6c5aa84471529227633380470096197425a88f316be12645aa4891808e2b22334c049008e1bbc37686690cba0c6c4488ac9113a0bcc59c489d80922c82448c89d112a147c4484933888e126447944d589d616f426a8de4915b22b41b2888090cf219c4c783651315219e1b38369136d1cd639a805e8f0f1f443a8c8230ea11cf639e8787054521861f884c88bd71b8c39844e38ed6068a26ac4d508d2133c51e44d58daa18ec2df85eb0bbe291c27184d51266354c023804500920a645258861157629e45608275089a219a430c04510c22934543486194962184526c49d14992186023865d0cd2012418d85df0bd6011414c8b2510c22cc2526c6ef0dda23cc48f851f121d292e0248045008e2a0455c8b13093a11344794a47948e177c02285eb00920a64023865d0cd20c6c59c8b2b15922a54590886185e609d44304a4981d60432523c07f09ae28f63768a47144f289c28285070a1228f2513ca27148a14645274a478dde1bb45248a55147e14945234a498dde1bb45198a37949614345204a338a1e144c5194a31942a289e28d8a0a93d704dc089493f9aea1cf2499c4e3124f11a403f4925906e1e5e40d87969023206c408865091930b5c3c7c8290f1d219640a87d2909f1d9c3b8c8210e891b8e411873c8ccb146c6ef4611827616b6070807e89d716b42de86650cba177c32a86410c7e1b64492822701ca13ac371807f1ab6012c2c98611127d13ae27586e3806e00e45b28b070aca2d2a34ec36706ca213a275c6790be2)) (q (ReplayFast.packedGroup 6 0x19b432f831a8c9b1ba432587fd0f4e20e4326464b8c96193c694cd871a520d0a728c22103b1393e3488e4d85ce0bac11181d69c9703846a54dc78072371a4f6c867138e26741b189ec9c9302240544e478d2236b42464e458b86361a721c7d30acd390604380b09c7f0c0c08c4e3d860604d419d482387f6208a71dc1ad037d38e612c81d69a671bc41618d329c6f04cc08c4e3581aa02e2719c1011c631d443ae4e2f842236026d2c397047e3694331835e9c5b1d043aa4e2b847e0d7a355cd810d55224644884c48d571f5426246858d561a12695c0f302290cb61968d2a9c5308e41b883568e23042417c46db8d620e5438846858d0a1b6a713c6910ce138960de867d0ad1388e1b288129a570aec69548158d62189c40a4143870a08cc0a146db865a1b6a710c23504d1387e11a829a9c3b031c0504e1b8c4e0e5c38b472b83a60baa2e8c36f057a37541b78e08850702b420882830e56174270ccb0d06b937e638987150cc637e270bc55d0d6619c270ac68f1a6d382e33d85f91c15384e0e982e29c23074c2bb4e0f8d66164a706c6a303c2160c6e8cdd105ed382e1b486fa9c130af41ac4e0784860d6a702c23106ce1c22701c7f9104938063398b1a9bff17b41344dfd826e04626fdc21d03fd37e62f183569bef01dc0d44df58d22122a6f9c48b09121a341e44df188e2122a6f7c139067537b605381689bd70af41734d6786e2359a6f4c1330225379e0e986090af5366e0a88d9a9a6305446984de5891e04ec20284e49bbf0af43384dd586ba08fc1d14dc98be219e437a4d3586e634d26e2c0910175370611c8b5a9b7f09046dec2431b5936ce0e482649b6310542784daf967a17646c64da78d5a188c3874da38c1e029c21f4da1815a2fda6cac5991b2712ec35e47858f0a1bda6c8c0d9053536161d483da9b0711cc1e3848e9aeb087c0fc4c8781e6306a641c3b70f72017a2ddcc871906126461d45758b7615d26b9c08f0169137e34184df0db535be39488169adb04d40894d698cea166c35f4d6784720d726b1c36f06b9353639b877b03c5350611f83569a7b023c05d4d398e6e1e341504d2f88e60f1c2434d2b8d0a0b9a692c68d090d348e0478ca49a3f023c05b4d1d8d4a1c3a68cc6271919345e3138714963713fc589c5f70de92b26303868d078e34da543c6051bb1292630586fc82eb2f7c0ba8bc4947b03cc089483388f213c2414c4bf0d79208e1d483de9043010c58d45eb805a17aa350c04516250a961528ac88b8f171c6a045758ab615d22c0c6a10b01206e3788d1c82871ba40a14819870634f2402c6ed100920563768da2850f1bc414348138dd22a1a406c03f1491202e0248a3c8b5b089c2d643458dd20d12176c13505d920260238d84900f183c6c848038dda369a2b3c5570acd070601881c0838700c40e141bf806206fa1dcc03307710ede01983b6877700cc1dd409f805a027a04dc02d01350276016809c814300b4050410f807e043a086c03f0219042e01f810a820300bc08040af807a02ba059c03d016502c601e80b083cb01040f241e78082079a0f1c04103c504160178104877b00cc1de4103805e040a07fc02f01fd0f5602183d487a7010c1e943d780860f5a3f4c8290fd11fe641988028f6f20243db477390121dca3a0c8090e811f2640487f88f1720243c5474b90121d2a3dfc8090f911ef640487be8f6b20543da4779902a1de23afc8150ebd1d4e40a87528f5f20543de47958f5e1e523c0c7af0f011ff64058dc08fd7206c40c479190361e423f0c81b0fd51eb63d687e08f731eb43dc47fb8f5a1ff23ecc7ad0fb11f363d687cc8f831eb43e047e58fca1fea3d5c7e50f551e363f2878c8ef71f943bd47758fca1dd23d9c8230f651dde41087768ca3204c3284803901a19422e8c8070ba11ce640185d080bf1ce402f47378e6e017a398c73100bd1cbe397805e996306ec2b543438dd20d0a1a4c6e906910d1e37483468deb1b9437a46fb8dca1bea653c6e51a4515a62ab85688ad7155c2b543ad80960eb2560c045158127ae02389ea8fdb1bb43f64ca5808a3722333c55d0ccd1086300842099231bb46d84c8f8dda36fa646c6ed1b79306e0238d6c851b086c1464ba18432360a5c5c6eb1b65161e025858696cb011c6d74b638dd636525afc6ef1ae52d6e3788d6e96ab08646b34b4b843e35a20fcc04903f107ee02481fa83fb01240fe4201809208021efc04b07bd0f8e02583e287bb012c1ee43db80960f6a1f0c04b07c12d260258d188e271bb438947118dda1c4238ac6ed0e291c3e376870e8e2f1bb438b4b438dda345a0ffc04903fd075e01b81d689eb1bbc27a44f38dde13ca1afc6f106bd13c637784f089ef1bbc27b4b3d8dde3752380c6eb0e0106e62b081b88767157c1d940bb808a02ea2cbc55d0b2d04560238114822f011c08b411b808e046a08cc047023102e602280b8816b011405a40b7808a02da054c0350151044e02381128aef156c2bb45798ab615e22cac55d0b29164e2ae85928b2315742c841d5806e07520eec03703b9076601b81d883b700dc0ed43c980720f221abc6f106ad0d66378835886b71bc41ad435d8de20d7259cc6e51a5515ee2ad857a8e0b1bac38247038dd61c0a37fc6eb0dfd1bf637586fc95eb011457a4b318dde3712523c037148d16f62fe85bc93af) (q (ReplayFast.packedGroup 6 0x88c0ec4325824e082c749430f8cfa159416b42fd95c62b741698a9a84030a9c32041178d0e1c12029c14f029600aa028c68f1c21013e199833d05de1ae4448810e809b00fc5e28a951522010c0208c0317ca0bf42c5858d0b1e12b402686d70db2129c753404d95222a540208be50086300c17e858f095a3a942c5804d0402013c6038325061e07bc73b8d370af218246ba404f8402158c026804117ca3a545f88a91152a010c60182fd0b1e12b4752858b181a15f4027805300a21aec2d487fb0f921e7c3ea8ee51836045c1778326840301340208be51d2a2fc40218c0305fa162c6068d7b17c212ac1008c06895701045f2804d1af62f845488a950086300c17e858f095a3a942c58c0d064a0c3c25544ad8086300c0208be505fa162c606858f009a2a54548865b0d061a3474a8d7b17e22f842568c07095739dc4328bfc85fb01340208be50086300c0238a9515220bf418a830f060e2fc426f84a70956295c603868d1af6131c5f084ad1819137e5f8804117ca010c601882317fa137c341868d1af62f842638c0d10cb15940f6887e898f087c26344df8086300c4118bf100822f9454a8b0f00fa0ffc20084df180e21946bd8d750c1234da432cc0d17fa2f842bc893885fb01045f2804318062a5454882fd03fa00940db88650956355408b48658086300c0208be505fa07f40128325180e35245f0804d0d061a3474a8bf1095a3034263c4010b8112b634182018d760802192c137094e045a17ec04117ca35245f08043180601f403c82fd180e129c1ef8027022d0bf60208be5043a2fc410f8c0d009a12ec35d86df040322140f6c2d3175901360208be50086300c0838a9515221a445a58325094e12ac60382b3061e06dc15e804d03fa080410f821d1a3230345f886bb113222bc4a1893b0d3e0e0c17e89251b5101365488a950086300c348832509560af40208be5061e129c6038b4b0b16369c606804d043a07b45f886bb113222bc482894310e208cc28f8617103224ac0a08b5e809b010c601804117ca162c60683250d22129c6038b4b009a2f7c43284c6864b1a440208be50086300c54a8a9111a20c9409a81371aaa2fc4603858b0d763032192c3250d2201045f2804318062a545488e07062a0c3c256867091a32d2c4684c1b809e014c099813717be301c29c84c896970c9434882cd00822f940218c03000a013c54a8a910d722eb408087590fb23b9460d8b4b1c0e04d409b86de9dcb010c601804f00a6124c25384c5180d0c960218c03080230341ff8c0707f601ec34882cd00822f94002804f00a22eb4246810108e211dc3ab81170f3a0bbc183832517e124e635d8565127139ae3db87d49c0f045c0138ea50b1e0f7a60dc047062a0c3c18386d90b162c3a432c04117ca0c1c099804318062a5454884ab036e07f4703833a895b0ebc1ed44ab895612b433844c797e21aec468404d8086300c5488a95095a3a942558493180e14e40208be50b16381c6d38c0d009a1aec5f8813518350136026804f00a6250c263890510ca14ac0d0c76b0341355603d807907be35541d783151cd53b8e10e81fc9c0f162c2c786d69837306c73581129aeb06bc0ea4a498d122922364c5971aea16420aac1551c0d1b0e36186c90ce13b8623280db087d3b7e06a8d728fcb18d431685ee8b5716ac3f287569dbb0e545a14e278aba1acc324c4711c4d191e32485d30c8d16062ac85809db704cc08a4ed987fa0f8276bc479095d138e32e84e29cb308dc11d8e5890771ea441d8d869a5b1a346964ed584420ac2769cd870b9a0d0a768c6b30b213b3e30f8c8c9d9b08940ee47f9856a1fe2765c66108ea1b5c764c40707913b1e37686b11d8b0aec3384ec384620d0a760c3c70b793afe0d781f89b7b19bc7508dbd06b93af620a841907913aee0e9860904c93ae623884e48fd31fa440b4eb782763ad607181a89d6734846c34eb188e637d2757c6610db93ab633d83650ded32c61da8cb09d5705445984d158afe3452708c6091c211b2e18689ea8d8b03d407b86cb0d8a19c2754c27f03c506fe16981be9d4f04d436a86cd0d8e164c18381171d4b03dc07a86709d47396c3974e6d826e39b2221c0eb020110ee22185d90875150e067854308a93a86164824106b93a7e1f383a701fe3a041db4e9d8afe079274dc02100520f24054868d03963a6630485769d2f000c04e4e95826a087418383389cb71ddc72d81e28adb15b421983c88b0b16141ee4e93818e00b401f80eb0e6918c62ed85ed087d18a631886290bdd39d620386011ce93a462fe85c09d1f0e9c1db4e8d80f21392745c07309c93a2674080fe9d0f14dc2998d129d0b105459e4e838ca619842454e818f721d6273fc13b09c939f61f6865c83ef1ad431281f70b2539ee2ec85ed04c939e63458704864b1aec1924e77890612143384e758ada0f22724c0d31c9103e607c86709ce7009c1ed4e7181d603fa6e3c6c50b821acc272846108d20f2400e8dc69cdf0404004809a9cdb129c08a4e6b861e19c2734c73f0135399e71680fe9ccb03b407f4e63901a1d763ae8e618ea203fa3b2c0830ec9397e51289fb09fe28b272ec1011c62043272dc26f01693966160802a9caf020c05947658162395c3a3475f81e2051c086875f0ec9395e371809c9cab051c3b1873a9ca7022406980b68c9f) (ReplayFast.packedGroup 6 0x19bc1a884f6994b0a5c652829c9ad735ac4f584b89ca310a4728479986760ba21e0c1cd07811e0e30186448503078417b82810f061e626d9c2371b653db615d81c91ed13dae31082a70c061904132859903763d927b4c23d03e206e27b3c5cd1b0d3d962f886790ad112067b0805309e613d4240841b00553d8e0fa81b89ec311fc20c84f09ebf1054053860f08813d7644882e48d9300a41d786c8996311840538631087632c4403445d88c611727adc6f71b9a1c227acc23904c937460f08dd10b36160a7abc621046a0a9c30182971af6099278ac2350c0617ba774c4791b611e163c28d86924f119c4934e239d5a37347114ec3856e0d8c761461b86421a6c35f42838c360a0a002c127000938663788e189d970fc478a4b37841e2cda730c1211dd139460658e509b8f04ac730473784161cda000c04300012bde0938af68907120c7654b0d880a371a41dc6f116191a7e34f883a9cd70fac7354f558a6a3c22325c5cb0c95360e3468d828d93188c36444c987f213227a0c1291e813cee2018f3a9263011c4984d43818a350a492c2051249295e06b8a569ea7049c07f4765817e1d92747c3eb1d1d3a7609284429ad3082c74e41bf841e06fa34bc6971ad13c5e1128f169e9308947a4456d881615b273cc3771cf1369e1118da69aeb101c6ba4f13843e3c4a6fbc5471bed38ee1028e3a8b0b10042c245818c261602365c0f50d95395e05f8e569c73088471c4e3f826a38fa697c68d1a5d203608f880c9017086c40548038c3e200a402c6b110093cce3918dd89d7f086475f404d807a01326f3c68f1bcd3cae3058490875b0ff41d64ba1835e2e822c3c3fb0b0d2d5601b8b5490770e0c41d8d8e8d931ab436442c185823cca710c4131bb605241ae482f854e388237cc7a9105e1be22e4c6a51e55170e2e185c91a513d4635a85969bc3089c6f04f4f8792008c0544f4d84420752735c125074e12641dd8e6b098935e61808d788af31a342bc4f17880e3c5a70ac1d51c2a075a7a5c0d91a3d3d262b881d89e8f03b409580fe9e8b04c432e4f438c06190a264c1310d761322003c0330f6a197400383b69e830b4c082493f927e068a3efc7410fbd3cfe20f846a90ff15c402e875110fe091476682cd020921fe37182250ae2017402c83e510fe0284166841f03b200a46ba4f3d8ba6178c1324f3b8072037c21a807f003a0f223c5c78b0ed93ce635484b89e6f036405a40fb81be03ea552c22915493cd604b80950bdd3cce15f802a9e6300a40eb4f2f81b211aa796c6010bdd054e0a9802a926304cc4984f159e2a0eda795c71d191d377e3788dde9d17359c6ae814d0292365a6ecc5ff1bb1181603b8e8a822f181408b4f2985863502793c0d51a3d206611988188ebb03ac3ae4ea7823e39c2728ce51088a3a9a792c1350606044a791c5fd0aed03ee21a80a881f303ec07c4f2188523c760418f1c9a5b181c6964f1f80f201d40d44f1d817e0272783c3a71e0d3c6e1ff807e9a87021c6a1426d81b202da131c2630bb609b2723c01f0032004c0128e46885f04ec2174f1985823592730c4c51cc21f4278bc5710b813c5673584c29e27162c0fe4f1187fa0f6a787c13d06753b9609e8ee48f3f1e7c0cc456f8d2215ba77acef502013c3606584291e17021404e4f09824e05dc7744ea78f8e1f143d786e31d4e3c1e1f483d29e0b08ac03f4885827603540d4475d823e1d744424f0381b606a2780c0d5016d3bfe04180bf01613bf62da8efb8bfa190277ccea502293bde07f8ef58ea21da40cc4ef3827a356a778c089016d3bbe09b81148fdb1c743f64eed87fe0f6a775c76903453ba60758af6860b10941db42ff860a0bfc3384ee7844a354a426c47309e5212e426884b00fd3b96115833c9d4f003404e4e95808639f2749c013003201fa737c011002e01fa170c2e105ba19c2728c3e9088a115243fc6e310fd3846215809c9c0f01cc03b8eb89bef1024071846a9b530eac1e44da785ba07626c2c22b0b8120861078031025a033c4104d77824e3992002c02f03461da43b587510cba001407f4d758ae20f226aac2191ae9350e22380b08e6b00bc39a458f8c06163a60dc1371a552d2e23884b8885f00d406d807e811b037c217808d015115be2b78d7a966f1e74191473780820fb42bf87370ef6079a596c0ed0f0f04ac07f878709852c3e07989ea960704ec6fb8e7e95f708140d681c2899f11c4267868309192be608f80eb0306398a000c7bd1b0200041e94af7833635dc07f4ad187f63612552c0e51a85295e14581fb004202d251ac03307e236024bdc08f1b2d0e3e1c789ef13c20e061c0896a871f0e3c1c1838912a1226644c8af9165a0b54551494381822a2249dc4270196028249cc57f139d24ae08f888581d6042a3fbc8850fee2c0a492c2d51c7521c60698870920b021404d48d18ab6158472848af81a2030c544489991322a941678a9c91330b441698afa91230bac19a48858422082c57b487f8ea239ba438c0890169219603a807306791fee03d807d06791e7e3b3875b02150c9e2ad8561064d19f65688acd05a62a622d4c55b0ac208940ec458f855e19122c6c403079115965818aad05a62cda0d0c65d0341131e09e807f044e131a26fcd7b052d131e1118266895b037c23544ab895625ec2928974895714a42958a34864f)))) (q (q (ReplayFast.packedGroup 6 0x1442e18365107219a40f289c5137617c42848cb113850706086805103ca1a6c15c86e903821a4416d8a1708e63ac424784051d7a13c216dc6730be215aa0e0c10d00a2170c1b2883903ca1c1c19f82ef138a27042ab85f108e618644d2839f1ead01462e183650ce620dc3f581e507061a6c15c868d0c123e4416d831f1c2621d402884ed137634b41e380a71572072c22084171b5901460f282b90d360e0c2e1836505b60c7c7098673106a1ca441b87eb00a2365434681c080a31a343048f9100a215dc5648d3710ea27040e781cb13760f0c23980531636270c1e282f7834e059216dc68d0ce620dc3f586c10d7e12ec2cc8051159226ec27681c193820516239848a82870ea41e4410d821a1994419410d892620cc4be810d144626744e3410d906a349c41b87eb0f2e1e441c1869b05720c8433b8ec30c360be417b86c107f2082c09284c30fae1f3c3e8875b0ea23a9c16d81c11032050c0a2810c92fb1424419c97d143620cc4d68b5e90673f1441b879708f20e0c383869b0d720ae419f82ef073e3914393899d1066188427b85ed194a077c17b8321138d3916722899d144526b60a088191359080630186210401391635c82ef066a39144e34fc58a26145c4bb4f5f88e61a343c24e8b88e63ac4348848f080a3d841e447858fd61e126cec61d1d1515ae3488557107220dc33487eb102211b46fa848f09760ed42b54d93878e3d7a55cc68d15920f1c2cc8d93090d15ae2b586c103762ae21e2c68d091e122c1e28d9c9ecf122c24784d9079135f60d78f489a7f19dc16b43d987b212b22e5c3c9091d13b627e8b130b9613b44128d211a7e3d9a30cc619081e13c2380c3670b851866374861904661ff2345c68b0e01272e33a82b9064206f476183631f7a1e924a6c6770c3517ce202848e8b9b08ac3234569876a123a1c3c6750be615a20f2c36103ca170c2e68387129a271a3d4c6051af90e1e1b0838305721a6c3d487eb0f2e1e441c383210cee186c16c82d705f20bdc10581c10eae3a9a0e0c1ad038117361b085c303ca173214bc2350c420a9c14b499d88e2132c6fa494d86ea26723bac6210531192e265854e8b871a6c33985c283cb192c33b81e48c970d841c182b90d361ea43f5864b08da1a240f283210f09079679981e506ee0de44c5469f8a1227fa0f2c36104621a7c30b83771396145c4a641c18ef61dd40f2869703811e166db86c08b9b08c434f86171409170e15c83830b861bdc2e687849f8708d414c4fc18bb2178432045938d6618942c9425b84a6096c2f74f679ece0d227d8c4610aa1206630c88189b1f08e415847858b861e122e6c8250b9a34fc6c74ed1905a19a47b54e058c4a3b42401c8030df934a630186408df70d9c7028dcd0df528fe30e8fb08b9734a42e285cb147e1bd27dfc5e105313ef63c882d685070e2c2ac82829c07155c7018dc8948b00e401a8440871b0e3452248038cb213c20cfc653100506760f087a50f2e0bda02ac19d00aa067a7d8c5fd1f613eee205846a850707841414fb9846a3aea0ffc21f03fd39161908cde9a531b944078811106a20ac72247f98ff220921c3c3870c3208cc6944fb788f234ca7daced30bc220ca7d9c17b17e53ec62d786409f5f178c1344fad8bfa34da7d5c60304cd391672286f49f5314ac50044f7829e106c27b4fa78c0609a237cc3650df13ab615b8e031d593e960b281690116055a52bc21b14ad0b1e16282c6991b20cc2f08c8c9f4733f468086bb19b91a1e34385769f431abc3384f9f8bfe1c6437e4f9d83760b5a7cdc1a91f093e6601b82ea8c9b185c208864c9da71abc38b4eb38bfe1c12325c6e70c95291630c8d86947f3acc41247a98f4a28fa325c64b0ca220443d48a3f906e3b4a325c5cf0c9525d64ba8a450a56148c51f4a4594aa148452246f98df2204a4c3cbf502f631e24bac98712fe147c4ba4dbb8c4236ea78ac6211e293e5e0a88d1a9f2b2fd40c68c4e9d1716bc3214e2186ea201e15382351b6907261ba82bd04723a2c40381c91c41042e075811f02153e4e09d81a89a830e5c6a047f98d361fe27c8c039006e15ea7c7c2351c3e329472981af04cd3e362308601082a10fa7c5c151047e358a7c4c62107453e1e35b883a8f8f1d4c3e3435b858219c2164c23f06be0d6c16482cb06a2178420d8419194a01240154f85806a058a757c6591d5d358e15e8d629f070124025859686e30dc46cd4f81835e0c6a76bc6af1dad042e719810a9ed30b147b44b9988f219c2163c2c70055165635a85948c17182c73c4b95973210945ca4f7f9c92058a7bec6230d5a164a6f6c375034a37b261ccbdd031a30e27bdc23d03e606e2677c62707322d0a395c02702ad1a3e347872a973733bc2138b9a9aaf18046ab4f798d66199a7bbc07900e60ac261ac0dd015130c611382b097a72f4c0c68c3097b330d40c68bd8985b2f3c0c68c2c986f03cc79243ab875610725edcbdb031a30da7bac17702f62eda5dacbb5185606345e64bb582ee05ec5da4f73981e06345d34b7796d206345bb4dc186da37027b8c07500e60cea21bc4f309ea19bc2f6835c87831a3c1e04431886210dc2f74e2b872e38aa794c22706750f063038d37078215da1c9c3931e5137566ea83589edf017c3e6845499cf16640dd8576988f311c24e8ce6904f209c2f684f486a3) (ReplayFast.packedGroup 6 0xda40de8fbd105506ee1b7819d8d2237aa0cbcf650fa63722077c6010c35028e02880ef033a19cc4d781970146267c2fc836707061bda0cbc37f00a219cc15c869b0efe27240f28e230f4a17c42e385f70fd628a42368ab913f5028e0778051135e0dfc46f88db033a19cc37982ef067e0e7434d869106ea09ac5148197063e0b8c17381bb0cde028c7b28669103a36dc35e40a391b6237c1358a290b36028c5154197833a014446d88df04d628a42f885570d2203bc4d7837f0ce61bcc177833f073a0ae4374869b1ba228ac05186bf103a205c334880f0ace11b42b440a38c3a236c46f826b14520dd434882cd11ba1ae42cc85a50b460a5c15682af054a3ca46f7811d026a028c09e8a250e4e340c25f8c2518f631440e08197049d028e03d83750d2213746f68169091612240518e9b1b590a9617182e71d7e198c33342978c0619047a187270a8a1184233848b091211d41e4426b86ea379c135868f07863962127c0eb0e690676077805105721a6c51689af0d120de41bf87951d661bec4e48361102619940ce87a514561e442d78831037634fa077c051049e19cc17b877f0f1e014417b89c9049e1dfc37d867305721ba434d860301de284c14b868d054a19442378a1d1b2627ec6538f5f10550a962ac85c514561bdc2d7882b0fd215da14bc2f7067e0bbc14b40ef854e180c028824f11be236c37986210d720bbc23880ef14521a3416b87270c8a190451f85b90b6e0a9403f84d109150b5e346883881df0be424982a7046a180c02882f71392093c3bf86fb0ce6188415c869b0fea20ac3c887eb05ae0b644a686c10d2e06ec077859907f21e1c51582671e86381429780a707b10be6028860305ee2724127877f0df619cc15c86e90d360be4514868d0ca2173c2e2878485f319cc2ab87f90fe90bde028824f0ce60ae4374869b05f2284c17b878f11be236c3398603054e0dd42c0868b1b6611bc2408a1c85ef1a4446f88db0dd20d841b382f7133e180c11a82a71c4209a46d980a31b5a1a2c2378a1d0dde3ac4247840516420e02345c8db11be180c1538db3046a09a40518dad1c4227ec51486910de6380c72f84fd1ece3d8450e42f980a2093c33986f30d72267439382f90d161e3e4cf85f904621e12345c23506ea38842c089fb14523b4465342f98de60d841b382f7133e28a411a8e210be23dac72f82f88b0308d415383751d75093e137805105721a6c51686891e660de43ca8a251d66267c37d89c906c208c433b868b049e28a450984bf0d82207440b8dcf0f1e0b5c0dd88310b3216bc5158581140d0a5e15382350c0618841cf82971c3e35ec72982668f2b0ddc08647859eb625aa328c6770ca2203c3ca88170f091fa63c88f9c8f270ddc08b478585ae339c35f477f86ca27223bec6f11b751c263778d568d0f17f46ce460d858a3d8a2fac5f51c49167e38d8802898306cc6d3438786e605441ae865b070e206a248c0411d45013e092804e870336a478a424f80a20e041278a2c84d718241ba8de703a609ac34783c301460b02127cdd90d1209bc028869b0e4617fc7598e7906c21bec24882310efe093c35f88171a4e1c244b5424f8bf608c402885ff1cf21bec3448eb306c20de4238869b0572166430688dd11b227245148687037635543c282d71ef21df43ca8a2b049e094440f859f0b42032469c84c10d811dfe11880510df609bc34d82b90c1a1a2e46e88d90efe2722306c051144912460288379133d0d262cd83490d2d0e063458051070227ea1bcc3790c1a12423bfc5f5037a0b5c3c987950cd21dfc40f8e251562094436085a50b4603242608d388703014451680510c16201c3f489c9070219923f4c5af15911a2e3458051103228b4028869b0572182c37d8807106e1fa44e4847110691fa602886fb139228a43f4899e900f0de4403483988e2132c245483780a228aa41acd2d157206ec46488168fd317d42cd8e250fd21a5a419c1270e69206651683611e55067615c819d03c9200e40886fd1006194c2f0870e9023174c2ec870f0cc213c2381c2a71f1d0bde1b0836506ce272417b899e8e03178427846fb8642272237ac40908d51a2e02889fa8ccb014451489cb133d186e23086448c33089417145c38bf21bea2b5c70f1ab21c4a276c3770d15105e38d8a86878b01bc01b806d06760b8a1c6c07308d50e1e2ec8704870737340f242db8e3e3b3a0f2c2b914a507060758e5c80a30b6c02881e50381074659e85d9092101460e8805107061a6c6c38617140a1c044c943498fd20e1a17cc7d30de9074616d82f906920e0c34d80511b0e185c4ff81d10a3626744fe43499d0a3a2c0e842f987061a6c0288d870c2e0e340f289a903a20bde1538fb885b70e0c34d80511b0e185c500851712b507461c1869b00a2361c30b8a05137a0d942e1405180a2079408641c18bfe1c8c381410d8bfe1242028c1e507061a6c15c833f021a170c380805110ce19cc41b87eb0dd20b6c4cd81c1132e13b44c883c71592365424441c18d2221444298673106a1ca441b87eb08e63ac455c848f097610144c883c30d822c6c18f899905c613740e881cd00fe014c17b4051821a19cc41a8d27106e07941c1869b05721ba402881c109da0be416d89f7014e059c0a085090692287c2e7899d102211bc50642f985721a6c1c1867309da)) (q (ReplayFast.packedGroup 6 0x273c4e6887b1352166c10d89d10dba1014308480b955219b42ae85610cae25dc40589ad10362ccc1738aff05d20b4c4e7481b8aba240401c881b0b5925de2ee85d50c8520a6335865701c626e4245424f823e093a3afc4e9093a1d7a270c133035102ce05980bf018625dc41b863b14cd02ce2ad855f080e0f2420f80b30e7e3c744bb80e308c219ac32b81a9020704ec24540b38ea6156c33585e70baa158432b899b01660024041808712ee20dc52f815b0916296c134880702061a6444c40b39052156c2af84070792107c32f855d01661d1c371809d12ee038c23086371a9606a403c84e10b8125de2ad855f080e0f2453685e50bce19b42ad85610cae368c0ac882f02be1a644bb499b8ab6157c20383c90bca179c33685610cae18ec3a18da302b220bc0af8e3912ef0d741758b3f1552206457f48298ab6157c20383c904de20a44bb8b1504ea2c9c11485e50baa10fc06d8da3056125de1378829106e18ec4bb802d14ca09d453349779336038c13788290abe156c20383c9007a2c244d28b0b042625dc58b89b98a8e3e4a4d2c0e30bba04e431b80ef0351266e071855b0abe101c1e4803d04ea118431d899b1a962c8a4cdc20912ee3e4c594497787d63d123d7c55b0abe2bac20188370792298420f802d010602fc04e873f0e761dc4059826f0f5e20a456f82750c762b823d7c7530f5e00f457883ed15363a9c55a897715c604a410b865c92ef25dc4c6c307133525de57883ed0796269456f83d704fe124c71f8ae6926719ac32b8db68e0b1c145778705106a11443a185e50bce19b42ad85610cae0564417815f06ba2d0455587c71b4639342ad856103b6206458047058bca0f2c22883e9106a179c336855b0ac22c84382874302b220bc0af835d15a62a643e38da31c9e076c566881985aa26e44e9836713191f1e335855b0abe195c40c47438bca156c2ea855f087e206c1e4470595961c1406284510bca156c2ea855f087e29841e4808308520274202874315da1f3429e84548e0b00e42ea86570ca2057455a87050f8e06344bb47c78ca22ad454d8451018a15842af8af31266014c4ff84fd09f63a9c3e384549267156c2ae806900ce01244998901134a1b3c2e04b218a6619ac2ad855f0cae2c8420f881990320f22590c3e9018a11543e18771030e350a519c55d0b0d20de2ad855f080620da518ca3314612b260998d2a8ca3011c079865092672bac576804700962b2455a893315d12c6e224844d16992b2632f866b096b011c02584b48ca315842af80350ca10a2e10d828b16492ae63b487511e812ac610a8e94950f020c04d4a53851e35ca522c41f1bed290621480a0946f0b54080480784561b544034a2d8082082c3984a2b8276375a40fc00b01350b9e3368657103e0b9c4684a17849a38ea2fac8c70bea21424fbc17314f527860b5816d14ed272e2ae8561043607f24e2c07b00fa0cea4d6c9a9169926964d28ae893532d642bf8b14934b2b7c2bf8af0933b04f4369833a933715742b08ee293331c1439349978cd6195c24549938ab6158440e4991945a1dfe3bf89ee92fb156c2ae822b080e17024bdca6115c2092456e48dd8fc220ac59c48d98d9e122a464c1330352151c24548398a8e3ada151c213019a0a8a41bc435079120d63358657091d193e5a7854116990f7e2ae855f094e0f7a18cc65f0cda15742b083191016193a417c5d50cae057c3824829843e2c9240fc55b0ac2095c40ec22103ad206e335865710331014245481380123d4a407c0f312f51fe62ad87f8900f102c35f48038bb6178c32047f988e21a3469947e98812378a3efcc8b0a7634423e9c53f1a1d1ea6602844d1a111e3e35784790f1d1e9603280690b92139435784710f1d188e31186ad1f051e6e01b8ee68f3302743ef85008f1f011c02584b88f0b198c6b547658d6e0b14338472d885211243b2471180963c6a37ec5ed0bb6291237dc12d09c50d6e34886ef0bca106c1ad46f78f52058a0fac62303ea3d42374c5570be2367c3fa46d98e5a0d1a35fc55d0ab6170234cc22503ad1a2e34882eb05ce088c6f74681989e05cc5fa46658786123a328c08b0055186e3778b988ba31a4401b82e88b9f289c51b40a3814627822e3c69100de00dc03687988b8b05441cd434586ce0d142dacdcd0fe9168e34c88288b03180c41745778a2a29022bac527140d15a628f895a8acf04b40d1879b0645134638f8c8e88df01dc03d81a888db180c79e864487b303ac08f8e32873b049c77a43878cb2194c380870e870701ec08a43718d020dc21c0c5b50c8d0dc630f86a505f10d4635486dc867f1a2424742f98bfa16d477e8abb0aea18fc6e986d885ef023c0ab42d988163c1215cc5ff0e420ae216bc68d0aed02be04180ae8593046408986a91d490ae633f86fc82ab101401c804501ae3782051c155145a028c6e189ee852f3e5c1c34155814627bc1528a1d02a21ae417785d1066a1bec1528a1d140e028c4f7829702aa26ba14bc96b014627bc1528a1d02a2236c34d8f8b13920ad415c882b0f2e0b245af829685730a9450e80a313de3e2c4e488df11b60dc459c899e852f284c1be871082ab25ac0a882ef04de02b41c5829707462fa4121809302aa0d441af42a5940e14844b5429792d60bbc4d783a3017602b41c58be884d71a4417541e59c16) (q (ReplayFast.packedGroup 6 0x20d42ea87c70bca017421f863b03b62d845378089001600e4022828b101e2c641928ac484f3031c10dcd771c5a3c2a0edc535001502262ea88350f8e179402e843f0c7a2aba02ec05d001614ec0058835106e0bc402ec08902ba20d441b87c7083e002c02e80cf16ae2aa456b8d770eb21eb40e0c4e90a010176044815d106a20dc3e3841f001607045548a991ca629d40b681db0e9a1dc43e687670336017422a8a33088e2a9a0edc00b106a15742a18587154d070606e8ef10112057406e85610ab638e441a8837132e10140058039038237840ed827905d62acc2b0855b1c7220d44cb80dd007210146f0808902ba19f441b8ad70cda195c174855d026e0f7c03f822904362b3c56a8adb088e24e2175c0ed02da2bda13cc00b024e20d44cb8405150629ec5448a7f14ee083c1ef8a8500860fa418041db8016041c0ed41c18016049c023804b063207040edc0eb15ee27844fb41c1906a1f1c20f800b157e29dc55983e904f1022606e85610ab638e441a8837132e101400580390cda195c17581db011205546f082fd008e012c0e083190ace2afc53b8ab7157a111c16a887a8acf3c24005431980160bf45448ac302e639820e0c04b009200ec023800b05fa049c32b866d05d61574327831915fe2cfc5448ac305aa05cc0e0888107a221ea18cc00b0a820fa45808ac51632081412740898016022429d831886470fa46c04319801620d4044883705e314d45ab40b587da3602044c83503b6002c09385610ab638e444c81050eae1e7406e88370632015c06782fd166602241458323162a0bc405a828f168d0c660ed800b024e15842ad8e3911320a1e08287511dd5076e41a89970ac2156c71c81db01ba20dc202800b00722aac5548541019e0a1c023813707be378403f8aa71546080c02183e90df50a1e0058835106e2aa40678aab0a8215842ad8e39153a2a5c143831911322a8c4e5820f153e0bcc2b342878016048441a8997106e2aa4555854101ba1f1c20f8405007205546f08a75009605cc55383e9050d197e06b8a52860303b439a41fd8bba179c2ae8561043a07ec0fe8d5b060203946c8427982da09e22afc3f508aa23ac261454382da350a248c0cd018e299a193c04300822c4217ec0cf12850a1e53a8aa7155209e6223854283b700bc0188a9c820710a42f540d3958e0fb455f409f8112023c0b3400b8016027c41a866b0cae034c2a4848a81a7034c33586570205034e0d4855b0abe01dc32f40b3827615240d4400b813e02cc41a866b0cae29f4005863903b6034c34c848a83b71b444be40d3906a027c0598a7d0016101c335865701a6236435f40d395c62b841098aeb01a22a6c094802f0abe156c20383c9008a00e42f285d50ac2087c1128adf15ba0bf4020893315da10fc044802b01d204043aa87571b022cdc63f82f307be2ad2005c0d30c7a100c41b81db15ba19ac32b897b0016122a069caf115d60fdc54d80d314c2032c4bb8279025204ac571815515d909e60ed8add05162b7c0d6804115e2084401880390e621d4413c8e65159509e61458adf01ae0114047880f156a124417a8a5315cd034e54d85dd0baa034c094812b15c62bb40aa864281a701142af85610072022401580e915362bac57881db15ba0844335866d0cae0c9c0688ae105162b7c0d6887104de0a3c069880f050e1b74080874f0eee35a413c8ae88dbb2a6c56e82cd05aa0bf45728227026a097419e872106f5034e5738add05162b7c0d680e90112034c54d866b0cda2ad407e82f502ba396c572874f146d0c9e57881db15ba084457583f7064e01142af85610072022401580e90e6a2a6a193c66b0cae010c01f8ae9156a09e61fd83df0915076e57885dd0baa076c13c82e70c8509e657881db0ab6158411181d70bca368c3e341db808a00e4335840301b2076c111832700fe04f46fa41db8aba161c57483ed106e2984016855b0ac22b8c13c82451326076c5aa8ae1059a2b7c0648a9b025204143a88a2c84f32b8c10b855d0b0e2ba41f680430ab6157c20183c9083e20dc5308a9b05ce04a457080c90bd5027e059827915e5002e54d855b0abe0f2420f8a6100721b743aa87410ee6028404f80c900162b840df815515c51b7654d80451d4e2ad440781628d3320dc201863b0d32298457080c90ab6157c1e4841f100e2a6c571812901421cfc3a98105059a16a417e46998ab61584122869912f5197e1e485e50baa3b8213cc8350cd6195c24588390bca17543e3843f1ca62a42059c835016609e441a88290aba161c58d445781b63e4a14ec11f038109fe289897484f315742c3844d15d102ce41a855d016609e42c38ae884f320d42ad855f04f2100c41b83c9083e28cc53580e30cd6195c13f88c9157d09fe78e873f0ea63a9c5534279906a15742c3883504f217942ad855f080e0f242f3866d0ac2195c6d18743154e1a640ac815f105e2bf46a78b3b06ba206213cc27914662d443a187c7083e056456a83f7018a115c3e18771030e390213cc55d0b0e2d32059c8350e0a1ebc05988290796177405585e70aba2aa44058b4704f225dc32f89ad162a0a7413f89b28cbf272c17783071586062c3ae4279968e2aa40178b5907da02ac01e8b33042e04a432f8b27115e09e469c465f96662aa45ac80390cbe19b42ad855d0cae0b9c57f82e905a6) (ReplayFast.packedGroup 6 0x188418086fd0cae1c240ed43198d220a2a180c06d007201c4244848f08423ae2145c06d007201c4145865485fb00dc01c868d0bfa15ea178c47300720cfa0b1c16311b50a2e238828a82c7058c41e428b89ca122213cc0390bd1058e036806b006a004c008803905e209e429788d503521a240b18169091e0dcc239815684f30bc413c80390912004c00888c311aa167c145815705fa3e12178c27900721224036806b006a004c008806f05e2230c0ca84d5022a0a2c46782fd02c6055c239848f19de02dc348888906662ed4190887285fb1524677856a85e314bc379803900da01ac01a8013002206a40b181690516055c239848f0d22275c1bd42eb83062ec20aac15507890b9e337848e8543055c7c2428b9c3609e601c86530cc2123a10dc88f12060c8443c42119136221c190894083fb07f4478850f11f107f628985251221076e06989210a2623d2069c5090a3e23e2057c0af00fe20f4057807f0f42034a0ccc6b70d220aec30d41958072132c24441558d220aec7cc40d399de236a057ccef01a6242c67780d3015e212a069c0d30287050c42185251081050e294852b11e5034e02580470d6e12e423c80d30a4614ac47b40d39082147c42240af8096011c2908527125e247c35b8d8881570fec0a14089935e02061c489a680b705ac090879e80ab0e9c1e9400b8ea21da402a4003906a002c001805b092220dc040405b8016016c09380ab033202bc41a800b0f8e107c02d808914de09e456c803901a62b14023880f02f62a2a069c1770015022641a88370112002c057853b16ad02be0ed808881571da441a805b00161d446bb80890f8e107c0578ea7015620dc06986511586150456240d38112002c56b854115b102ae044800b0a6a29ba044c00b00b6049c0178003106a1f1c20f80ab106e124406982f101121da43b580af14ce2ac45354089801620d405588370006124404440d3801620d405588370006124402d812702aa034c775800b106a000c248805b024e1f1c20f8751015e041453482cd05a616a453140d3801620d405588370006124402d81270f8e107c0694155801620d44cb80ab106e000c248805b024e1f1c20f880701a729c477580af8dc61d44409809c815717542ee80030c86265c41a80ab0daa25f2055c0810016016c093802f000620d44cb84050bba156c2ea855d0c8a1b3c78b85c10406087c2c3832701561d4c32e80af07d22ccc7a08afe815f016c57e8f41165d02ae3b580810016022602d812703450206001800b019e0334593405d819a068a02dc8350aba161c41a87c7083e002c0018aa1019a2a9c02e8aa907d22aac2a0845b0f9a1dbc3e5878d0baa179421f80550346016c09082a1152e09bc3288a9902da21c453a405d80ba2ab431b8aae80bb20d44cb883714b600b4005804300062a8406687c7083e101401c85dd0bce157410a83ed01022a8c09e81fd00ba2a7c06c84630afe0a6453a8f1d04ea1cfc39d89b50cba1dc40ca80ae8103000c41a8aa1042a20dc52d802d001603343e3841f025a3a5439f8f1d1e1629d47a58a9880bb0fb40018835132e2a8410a883714b6002c02180cd0f8e107c0c98039027a017453a80450fd2088c54e82490bd6058c090880f152d017641a8997080a04f401c8d5b153e15fc52d800315421f1c20f85dd0bce15740558f1d04ea0a6439f886f0ef201fc6b48223035a2a72001c835132e1f1c20280390bca175402e843f01ca18ec0018aad05e22a9c040821704162a8c7798a9e8103002c001883501022a8c096805d14b6031c01685d50f8e179421f863b155a022402183ed09c50206005805d106a265c0018a5b018e00b420285d50f8e179421f863b155a039420f803902aa378453a80470076012c78e8a97154e1cfc0908e7c8007022441a89970baa1f1c2f2805d087e18ec005866d0aba195c00180c7018229c452c8587051605545358a6505ce0ba4534857f14c60b4c23089d48007002c0938835132e10142ea87c70bca017421f863b01ca00e4001873f0ea6041475382cd11a202042b28ac7008e3782040c83500061cfc3a982f10016049c08282cd11a21f1c01785d50bca017421f863d16a62c141088e94800720d402e855d06020bf4001858714d5000e18082fd05d6002c093821b106a265c20285d50f8e179402e843f0c76107c01c8279013a020400180090e6a3d54069804707be365c0798ad481a715742c380d2860320d42ea87c70bca017421f863b083e002c53882791e3a2b6c7a58a8c85fb010c0058127005e175441a89970f8e179402e843f01ca107c202803907da0bac12787310e6a1d440048105013a0b3452e88d1008e298c6f08f4114d10bae2ea8835132e1f1c2f2805d087e03942028039042e084410582eb14d23bcc53242eb906a17543e385e500ba10fc31d841f00163c7470e824513261fdc1458a7e843720d42ea87c70bca017421f863b083e002c5558a6f16c20bc409380c7169e010c1f6821b1e3a027470e8a8b00120914145873513261fda10dc05d001629bc0638aab024e24fc044c05d106a1f1c20f800b0112076c53780c705e22d3c175821b15b10bc6519883485d7002c41a805d03b629bc06385d50f8e179421f863b16c20224093802f083e0fb41758a8b1e3a1cfc37187531d2a28b4753821716322b144c68b3485d7))))) (q (q (q (ReplayFast.packedGroup 6 0xaa1b8c71d06e116262a7854b01a704e407180d28ab708d42ad86090bdd0046022801089831b1c2608e768af314043ee87db0f6a1d8c1db800d028d15ae0d881d48acf15c47988d74851b06bc1468049080e15c45aa825b060a36a22b2c6e51d59035e06b807e843f012410f807e84ff14bc13f45619a8e06e20a9ca2702a509fe13f869e82a728c40a98a5485270a4c57a85ee8abb0afc0eb45578426138a1adc41906b5150e00186708a370c8434d86c08a2f089411581628a1f17cc24544d585be0752267c6b70d6a208a263c68d0915124601680c91b0112360658f0a890703c40bf8146890301240d7841088fb0ff479744798cc237d21b6c36d057a1a3a231c5891a911176111833288b71a0c26d814488a70ad4706444385e6042a01bc135006d10f649282d50ee61d54167401180221fa21adc01106b5108e008871086e300441b8429780220a5a163c011058d10860088f86839300440e443c180220f02209c01108b91046008848087bf004449343c5802224c2160c01105810eee0088de0872300446cd40538022014a1bfc01115490d0e00884c6867f00446df433d802236f219cc0111c310c9e008847c864b004441d432380222c1a18cc0111b310c5e00885ac861f00446ed43078022346a182c01108250c060088dac85fb00446a9402b802200aa03fc01100fd0be64968521121109265cf824919310bc630f8f88812f025c20e42ed8dda3e820bac175031605e461d428b8c060a2a108c043042106560ca8ebe817304e405c405b81e2016a174c6e50dd10b96337878482a714bc2e74095812a054a01ac043006902061c8808084ff1c1c13f42d98ac21d92167c11f088501561f3805485931a446ef42b38d223b1a150c69105c9076e23881da8517188438142518d463742127c67b0df108ce32c84828453004420682290c21086e1838d6c8423033c191420183fa25ac28a8a0683fb145c289895a83f703ac08f8e9e83cb22e428988c483b7012c0238f38837b019403181a8832f101c1e385c082a700441208152832b00443108d490d4e16cc1008d5516aa1a4417c41638d220ba205cc865035102c615d80b081232bd405c80b708d602443108f2c82ab09fc4ba85071305034e00882d881631adc324403587da00d2057c74b0f7a02c400683d280df0e9c1f383ba80db0e9c182406b82f6066a030c02d017e1cba028c4710d521d1201cc6f1057a389a01bc30305da38f434882c8806b00c47174015979a319413a8c66802700440238a4c802300d4009805110c6227c00a85d105660aec008837f1111005645b88db00de01b401b833b0d6200dc0098691051622dc26888da802300dc009815506c200d444f805110c608cc00880150b6a0d0a01bc013113a00d445b805111b60e6c3f6403581a6004e43988b711b601bc0368061067a0044009801585fa231a009c8cf002616642b180af113e005431c862f006a214446e85f4806b00d401b843c802b004c2cc880503b622243fa8d6f1299004e0098163113d004e01c88c7032a187c028801500de004c46586671dba07e2009c05110c60054037857d03f601ac009419580a2218c00a806f0d5a1ac40fd88cb00272224190801282c700e446380af8be201444318e2300a2218c1c2883c807300dc01c857880d71ac41ca83168023004446a4061802223540308011116e236c459871d015d018634188b700d6058c46d806f00a200540fc87f10dca00e42de80110e3a1a940308a4b0c06166446388cb10a217d42ab81bd0c2a08bc0ca406b802201b40358a730e3a0184402860306f613540d48a788027078439940118022065c00941db83ca076a0fbccbd17220934649401383ee0c02008c37305e201b403581f70352004c00882a083ef22dc6ec871b11b5079601b82cf05a230620edc037192e0b5461041978bfe19fc39086fe832b0da42fb87e70fde1f843ff8781105609442118e0a82c7014443140d38d22293a057c60100c101c601f824e80a3014426a80510072133c0fe816280a3058c036806b00de01c40ed81e501a6086c4588051015e226a069c1f7032e084434881db04361a34069819502c60914373830f0c2e104429288a9122a08c434e86e8861f058c036806b00de01c44528051015e223a10dc21b117e09e60a8884c8437034c0ca821a8423034c1088279117e086e0b1851b1175084601c8471099612320fbc9d710a1079679980d283b7034c0b1819512361494481419781a610841ef84cb11c6058c29288e081a701b4035806f00e202bc0ed80d311d20cfc193816300da01ac44680511146116c43b830111de065c27d88e502a23e6a0cbc2b5064219d40f289d710a9034e1808327067e034c46181db00d601c4235831913ae166c2cc816300da00dc03781970436217c49e8907037a07dc22983390422325210dc59b0b32058c700882d105619a43c88513078a23fc1b4833703ee223c10d82b5061d065e289887881a7230c0698163067e0c9c4eb851311ea215c178890709fe0c940cb8691037a21e222dc2bd0b8d034e069816287bf00e424443c593ae215a19fc1630e0e0c0439381db14420c044a088ed09fe00dc64d832713ae21740de831911050c9e463868d05150c9634a80390ce6380441587eb0d7a168c25d848d08e611c4284890c86031a2414541db82c6) (ReplayFast.packedGroup 6 0x2d2c21184b28c0f082c05a43c7878e34922aec5db131d10fe21f812d0ab910fe6398129182d0c3e318843f061e0d7a252ca210c0e270a250c4a5094115862b082668c0f0c844ef42af855e280a2b5cecd044a181c2b5443188621222312c6fd0c49146e33b851a8fdf27044ee8321143118966ee83e283e718940f985968cf733f424b8c4e8acb19ec2b247e9847e363a21cc6350871018631082a70f0500f601e80608c6b17642f0863e856308241098ca2850b13e405f8bde84ab095431a828505611b3e109821519b5073e05581cf07f516e611181d48ab7067436782c089bf156c11a84de8b6f16e42db807e86a706c440e40fd9d420d4c12180fd0055190e2ec85e10c851f9e24484031be509b613680231e211f862e7825900423d323efcc5b17be061463d47db81ea0c3408d47d39426143450347cd838a06e23e5c94b12d20d944aa47c7909e39023e1c67b056e1b623dec2171d291ebe5be87af1711183e07588328b471d4c07f44418cc2121a11dc60f0dfe36d4220823b046e168a3dac6911d890c6e162831a8f5f15fc5c240a5814a039a0fcc21d03f107a611e81e88f53176c14c47a19d92163432144ab840211962558a2485230cc4148445f88ca117c03f438d80f60e323cfca2313d20d944e1478d8c561e323cec1770a7614d462a47918bb21784322409181b202423aec75d07e60f9c600478d8c6617ba134c26909f613fc4f9468781561a1c2c3478587da0fcc6824781881a102432341e983d20a62360c4050d810abe4ec832113790aae6868d15196d0aa615482ab00fd0ab615682af00fd0a46197807e850b0a1414885ee82ab05545ed4777831e06445e2418b8eee062c0c081851789062e5e4818b18511dde5fb8c5102fe318a35ec3a707ce0f522dac53b03350bae2da82eb02ee1af23a5c53b12c11cee3a5873a80d70304035428b80420a2a3b8cf7518591dbe0658a408b6b05042da46178be2185a165c2c3059506560248194821f047c08747658daa3b922b3c2250acd135611184d48d3f04cc6eb41c98c1e07222bbc3f70d3d0e1665f818918b909fe644817b181105560bb817b17810226044897504fe15da044c96104fe0552040c08901020e144f7475f98ce04a46094483810e120a3aecbfb07da2fe22d8c0ab0b62208a37ccb95085210ac67041cf839e1be22aec127183d07762ae81dc8dbb1b7462d818318751d3606c8d728dbb05c436e474b82f605dc5e245a98b521ea23a2c0c501a22f9a3a1c0c701391c863908c388e7730ec0c68bde8d432f9c0c88cbe85270a4c35047338192032c666472b8d620e6a36ec17718511b06204843a8d031a0463c456b8ad617ba336cea70dba311227cc0c1018e2dba134c4f913f107e60da81f8849f25244aa8969049e252a0d0c60f04d105ce2a081a082db05b45fb416b8cda05ac5e48173185105ae0b6816b1789196e32d86c112e213ec4b6472182f605dc5e147118a1e172a2aecd650aba0b8a160c2c11ac917d601f85f484bf3dec388425584be095238dc07d1d191c46306839a8b9711cc7b08e850b951c166a48e7a8e0721941598f708dff17646ff468f8ba63eba332c3010cc9199e333868e8dfb0ffc1f046fb880a0f22049c093017519963468665005517a674985e88df31a3474c43af8d060eba379c627053113e627c8a1a8dd300ac18083b28da3010c020803d17c500ce0178033005a2dd2338c6710da117d602185f48d1f1a3c607812318291b9e56084f4800f10ac00346dd9d4e3d0461e4295811e0a5405d4671819a19c2368c67101a203245c346cf80461caa32dc96f0d9e25fa173c65b05cd1b3e27e89848cd719ac5eb46c189f213fc4c046bf8426081c63246bd82f62eba35ac44d19c9199e0938666800f001c35a80330cba1cfc2158e11001a320a317c62f14451ad639f8e968d4f1a9c66183e719911a9e1f983ed19811a7e1f48c8080c301843b88e568d3b0354270469997ce31740bf8c3e8d2b34ac62e417582ea2fdc63d817318a115ee06580bf18090b8634885d30bbe0b842bd4657819e195a347c129024e047c615467f97462a1c602467d9276026c0418bfc81af011406b40a99cde02a204fc09f016d19e60c1875e8ceb3c8466846718ce2031c0678b8e8ce32dfc0658c688cdf19bc33880cb018a2da2338cb87017e2f5a337c0c7019e03045b6466d98b62f7c0bf8c3a8cd706346194667825a048460846599836059232bc0c1180918463088d648cab3a1c3ef87d3190903ee20180fa806b2ecc5e1803517790be617c88488ca306940d3807e8c9f1034272462f93ea13f450a40fb81be03ea30bc7f50cf2390a1fdc04b07f601fa308c22304d518263598d488beb00f45de410f81d6043a2f9c3ed00e10ebe56883db075e123a2f4ce6f02ad03ee73780fa816b010c05a45e781d6125c3c34287824e0a1a2e8c1870ba1016e066805a8bcb139424985dd901a38c475345d58066320a2e8c087028d15de285857682ab05544bc45cf84b230d22e3c5c70b9e08541038caa8b9f171c64e820b1971171e1048217042632822deccad040e32ea210ce8100dd0b96161842085970b2c17245b582e20bae2da818705d516d65e3818d184d16ce5bd844716cd16b609487348b5311242228c028493083c1098c92848f0fbc03841f783ee091c12445a3877e)) (q (ReplayFast.packedGroup 6 0x31745878c1d005e041479387450d4230dc188817901da3dba082c547199a332c22283e90a5e14b43f184471e4e2f9a078c041199e151c666800b187e02642538ccb088a05045af8973001630fc0208ccf0132129c66584930a8e3334668852f030e2f9c728867e8133002c61f8cd1008e2b2462e84e91db6009400f841112be061c7808be68083307425d854f008212ec0058c3f008e14bc2a5858919a60fe404c8493165a130c62e87d70fa203cc61b877b0ea235b410d8cbf05de328c10580ff001e078c754826f0e9a2f9a04cccd307f2002c61f852f15923174596849519960ff47398eda808332ec0208f4718ba026408282d102b632f2076c42909c5026625d854e808314bc3a88769008231ac43f82fc808332ec04c8b910a5e1d643ec84c919a61d543b9800b187e04cc06d80ed01e2102c1e2821f040608946518c9300820b4c57d8a351c76158c6628245086a3d3a078c0ed001630fc0998cbb01322e4429787590fb213246698755005e2cac66683f50986124c76d81191ca601346c0817904920c442b78315104503b665d80991722002c61f852f0eb21f642648cd30f5a1d543b9874f0ec6016426184931592317407680f1199a394c3a240f181b6002c61f813319a214bc20583c5043e089465184e90382324c20f81bf0ba22f9a04cc52f0eb21f6426487510ed21eb43aa87730e8203c404c8059017e130c5f3849304da1254665409999a6102c6688099001630fc29782fd18d604cc07183c5039e087c1128c5d194613a464981c1120a140c1698afb0856093430b42fd811e066a0e7c40b0266038c1e2821f044a328c64982d31c76056c0fb40f18eb21f643aa8741097633440058c3f0a5e33342aa83f5085204cc261848d09261a52005c00b01e230720d1c07d04060f6c1d285d481e3156c62e8cd1023e03c41a78ccd0a5e03fc3aa87410346333c1fa8787092612646658ad1198a10942468b9101b6394c3a2886105f9068e08f855b18ba03c407f87590f5a1d3c3b1834f199a14bc09d818309d22be40e081a30906124c24e841f084a2e445f38ccb1c92331406d83fb0b62073a2adcc1d19a20d3c6668f2717ce047c07584e307cb399c790434f8a5e151c66783e5198a0fc41a744e382b22e421f2c3e50752041c2c38f110d6636e21f2c547199e14bc66583eb069f179c60e400b98d614bc0058c1c85ef1e6c0fb400b8242023c0058e70850f3a9c60e41a38e6602142148e550139023e0478177187d023e0d1817b02e205f45f38c5d197e064c04780f31e4a30746678539008e222417b82870a9e270c758855a850f05745c880c7050d0bde60e802f197603cc667853905a60b446498cbd02ba0d3c5c882f70902031c65181790082138c59e8489028a0f942b98ebc90ff031c0608b911ca62f9a0d1c17d197e223409b817b02e22f9c62e80f3147a39b41888e531722031c60e817919762e440178ccb0086222444381a309c61da455c83ed07ce324c669887f198922360be8cbf186e05c462e4889824e3072443c53519a12186032807900f6194217ec11f01d601c407f82030eaa1d6417e83fb0f6e1f646698cc5077a1694430488384560bf2440c53500d506fe7248245035a06fc60e467f9ca62e42036cc0b17fa30141f7806c8cfb15ec33f857b0cf91ad6636817b17d511262248bed088a2fba224c4490d6921e624b8c4690ef1cec4b048738c420f7c15486448b1f11a42c747ff88c21c9426d854a81bb03743ff4619881a01fc11586188fe3044c3f8486f97ca0bcc5e24867905e27aa431c0471501046e417811a90bf187c76e461b8d52186a049cdc50125172e34485ca90bb0bfc19a44cf87ea0fa41f78ccf199633142678828888f031422380ae90af04940758e6290ab15a44af48499dda33e23efc7810fbd15d6424857490a31a447ae481d8c06207231fc5fd0b6e18fa030c39b00c227b2382c39b06c2219c30182a710660a4c3828fc28bf317e42fb89a0909f25944a881e11291212e7a5873a909314a429589fc907b1d3439d45758aea284a314cf4b1a561cea001c0030c51024e00180928ad7000c2b544a18006128212ac00304a91e36001878c8f6b000c3da46c380061b0a41dc0031df10a4e00182928e07000c38142e180060b82260c00309810a36001828c806f000c01b40b1800602c212dc00304b50246001809085db000c17641998006066230dc0030c351df6001877c906f000c7db483580063cd2384c0030e1120ce0018f148593000c16440f9800603e217fc00305fd1f9600187e48c93000c324482f80063a92159c00305651b1600186c49053000c73b4823800635fa40ec0031ab917be00185ee88a70c8422943d5874e0f522f1c5db0bc618fa1e1c3c303ad1aee5da87210d762f640bd8177177d05be1be816e8f870d943e1428581320a121a9c25306a5206e0998eb49033039420483ba8c5f38e40b4426984d218ba409c06900c611aa407c8a110ea0d9446b44d584c213523ffc2591da91f7e30f87fe8b7b11cc6f281448b1b3a747408e8e897f259c4ae84bf12c10ac62fe86011cea16343234179856216f20b7c7df02f205bc5e44093812617ba405c94b12ce0c844a8419f833e3e7a403ccff19fa14f467d47ff8c8e3a4432247f788e637ca220c65308811fd66af83dc8863000c21847f188e2) (q (ReplayFast.packedGroup 6 0x4143aa824504961edc0eb800b0ac60ee42138fad0c763012042c047178a01245f280b517c2021452341058096300c5fe83e7008e2f1408f8b6f011e0b3c3a787550eb21eec3a087b70fb219f406a8c070932163426283d5069201ba06ac04b1806011c5e2811f01d6291474f40b5849a10f2042cbfd008e2f1408f80eb0096300c2b18071884203fa018c361032605a4042803117c2291c033801b03aa01245f282590016081c0668bad008e2f140258c03006e2ff41f38070806f012c6018047178a15c42f98c0c8063011c5e281210096300c0248be500ca019c0188205016a2ff406a8bad087a00dc122875501f6084460240d580922f940238bc516de093421e8bac816b01245f28205008e2f14090804b180601341f380b516de13e412685eb0856302a05acbad00922f940238bc50096300c032806300ce01a421e82450152107c0fd40858096300c0248be5008e2f14032806300ce01a45d6808509f2033432b800b01aa2f8421e824501f602d405440d58096300c0238bc500ca005c03382590b9e03ec05ac41f03f62ff2042c2cd008e2f145d682cf0eaa1edc3a08751005e04840c98361011e2fc40258c0300922f9400d804d0c0e303405a8be105ba03543988207001604145fe808500922f94103800b0036019c0eb8e39048a2dbc31d867c820b15c431740d58096300c0328067152a0f9c1f483eb17fa30146038571161a20a205ac2cd008e2f145d682cf0eaa1dcc01781210096300c0248be500ca019c0268205035a285c0e182111b022dbc2b18c0507ce3cec5fe409d87d205ca047c049008e2f14437809d016a023c5d640b5813a0124023886f0036019c16681ed17c2291c0ea80b504c22fd46a280d4816b019c166801b03da2f840ea809d0092011c4378be504122f14091804b180601345b7802d175a043c168876117ea095c00580c9092202d41f38c0d1e922ff206ac80f11161fe445e409d8096300c023849d1789023e1ec810e810b158c03740418c5a095201bc2d5059d002e0478c6b006e021402086990cfe30740478c6b006e02140208c5d0d3203540058b2b1f2633440d48ccf1e8e01ec3aa80910e823c34666404199a201040478c6b006e30fc0058159183a2e4408f80ff0eaa1d0404e8be707ca3c74666841f01b70e3475a409d811e31ac0058c1d19a2010404e8ccb006e30fc4428f4b199e33341f584990a7a1e1a020c08f008231aa04ec08f18d601040478c6b09c633440478c6b1e4e2f9c60e808f18d600dc61f811f001603fc1f28755199a1d0407183fd1e7e3c72042cc1d010a333c0478c6b006e30fc24b8856810b33440478c6b0276002c75a80850a663332042c08f18d604ec00580851d6a3332042c00b108e023c635813b006e30fc0828cbb010a32f404e80db183a0b440858443129e0bbc65182e30c3235946a482191742198c2118590813b32f4228800b172210a44b7863116c606844c2894706d20d9c4a7819d12ad0216228808f18d600dc61f815b02be31745c880850e6610a404e873f0ea60a1a082c08f18d600dc61f800b020a057c4428b91183a01045f3811f07c90416228800b011e31ac082896f085204645c84105811e31ac005810502ce046606d8d4a820b32f40058847011e31ac09d8037187e2cac0ac86c1087618c452481a1130a30744a383670bca07dc1b489570daa13044a78149029a0f02047ccd10a6a023a078c4090121023e005808f12c103b6166875b06660bbc4954099859a0a72043c0850cf1010601b8c3f01d6307201bcc1d005e04cc0058b2b0d3a01345f3804109c23c7c75a80bd01b600dc6668b91197604a40438c5d147a3344188830d1e4205e439f84cf0cb9021e099800b0d3a138475a8ccd17ce036c5c880870e7e19d2043cc1d165601040058f1f006e32ec09487531cc90106005869d17ce021c65f8133147a06a475a8c5d01b633345c881850081021e65f8133008e002c595808701e62b2475a815902b6334465e809901da32340cc8b8b0f9627b404082630d1e1bfc26f40ed997a33440058b2b171609a4058823b13d902661618d3b06ae0e443188268810f32fc62e8185010e2554161835906be176c099804700163ad40af8d35061e3344183865a810f32fc62e81850266002c1a08cbd1d6a057c6668b9100831cb4668400b8082002c667812b1839002e020800b111231aa005ccd1010e31742748547199a002c61f8099070a03b45af84a7199611144b940ed810e0e146688c5d09d2010408e800b187e045407b84f312bd0266020800b187e132c71f8c1d025232ea043c041023a002c61f809918d6307451e812919760c0c79386a10132021c635409991120102043c04119a23c9c0ac8c1d17ce2e440958ccf0a8e1cb46664041801630fc0208ccf010e317409b84cb1a55021e0208ccf001630fc076852f013231ac0478087020a03c45f3410581821f1c035408799a2010466780ed09d20264635808f001630fc29780f117ce021c035844d0ece332c3b18e6d01d2051a078c0d9016e007c3258eee81db154404cc041199e151c666800b187e02642538ccb088a0fa402184d319a2011c29780f109d2317460e8f27005e2f9c3a280ed08aa3dbc3e282030dc610bc7908b9081e301046678547199a002c61f8099094e332c22283e90086124c668852f01e2) (ReplayFast.packedGroup 6 0xcfc2184031803a1abc42f871f0e3a11e438d899d037500761b7801d1d9e187c07786010c82191420585c9057a1b6c34880311aa200ec0ce83c71b0900ee05a8d6480631984647401d8b92005c30f82bd1a821b6c0e48f771e52359200dc17717a1006630f85ee802f006400e88c50062235c00b801b0a12230200dc01b011e019c1bc81d5023201a46d785cb0c6e20c2018c4fb09fe230474288b4803b005c08b814280330114023883f02aa005c08c804b008e20e42588142802f237c00e80310e3e1e94031871f023201a401d80171d0a11aa00bc06500c606a400c801702ae042c4b088450a0a210a018c01d00821c7408c863702460194031804b008e1e9425881a9006225840a3884080831c7c00e403180ce019419d8045008e1aec469401d8062237c16d8119003a134441f80410a8e3a0a020c0650c51007616d861f023211840208017003a04244028da50152107440e804882130b6c08c8461008217240548c8f0d6220fc648839b0dda005c00e841d1066234c17c86730212243c0b689f08213047446040498092210442285191085012631180490a4214744794049925a24a442d88f711ce17e444a886b0dca08bc14140418b3e105c31186ed0232018c00b801d00ce01a4230861f057217fc5c5819f083a17bc2e08041100500ee35781208063237c018806d11ad00c6022803100ca018c023806700d200ec084878f0d5e23ec3898961015a21b41cb81a900910426311803b126a0114018804b008e244c47d83d118a62584056810910da205444b403b8096011c01d86af169501262f4816a807705cc311811900ca01a448c815f09ca2474339818511e6187c01d84fb121e3aac6978b310e123ac44558917028208b443e82b70be20d9436c403b883e0114018804b009200ec0238067196e316468682ab1a260f3c1e6863b032e04940058d070186081c2ea4185902604620afc11900c601a42358173008a00c408c861f0fda3b041be88f3122e17c40af84fb121e3aac5988709108622ac0a0822d015a1f0c1a2886910fa388442c415f9d82245c2f88623123223cc30985590dca0114018804b009232dc68682ab02be112c31d882d0ffa08b413e86f310d105ce0b9804718b2012c24e8d0c82bf3b040af41738f4a011c0b98c570a7e06f461d417389f6188c02280310232018c03481730936127c24c8b5d08d6187c0c28eab1a5e3ac4384822d03260f44225844f115a0ba449b4193914e23f443d85f10ac9061649483d111ed05ce02580471a1614fc0de85ba82471ac41ca812282db13f445588590b86224a08cc1191172012c02285a882bf012c6e48d0d122e290c49b412385860c72090c4710969046608c871f1172046409081230a2a21143c781478a1a210a091c9230f1e244c29389608243141c462411d8a3222e208cc119023a218c26581db0e4d047645c883f0286149c48f411982321c6446f41198e460792047c3790036007403483770f26023c1738e4e822f132c431410b808a011c17541059d0a11cc055ce831be21224257868d015503ee5e9817b02ee2eea076c5af1ef903564df89db0642284205ac71b1e1d02a627a84f30bc2198438740a199da12746254061816a1e7c40780a100c202a205ac061016a2812030c0d50efe01841b2880f01da02864f6836108221c7c26880a10e563242076c79f016a279a06ac06106ca1f2c29589e681531f2c4c8852b1409028611b85810c42394c30182a71f8606bc13240618142270437789c713da02a44e4861f01aa1e7c268871f19221ac4356858f0e0a018206ac9bd016b14543e540a9937a14ac3e540a78d5a07cc0fa839a814326f429087ca813b0d84086408f9e56045c1e4407780ee01ec03e87f0810f31ec0b68c62810b0594781816680db1a247cf405b90ce12a46fe404d8e32363201bc0f31bd100c60188bf5011e2fc40238bc500ca019c01b8b6f009a056c5d68bdf050a1cec08f80eb1ae20e740768766809b012c601803716de2f240238bc5175a047c0438c0a806f00c45fa808f17e2012c601804917ca011c5e2806500c6006c0338069009a057426a815f175a2f240b58be117be302c017811f040a00dc054841f03f62ff407d8c050cae027201bc37504ba0ccc00582ef00b500c60258c0300922f940238bc5003a01a40188bdf010a2eb401b82cd059e1d543db80a1016a0d9c21e8be110a6074c05383c900da2ff205ac03117be02145d68047178a00dc16682cf0eae1eac0ac804b18060194031806700d20dac12280a9083e07ec5fe80fb1142358c3f4855c814300dc27688d680db01b406a8488806f02145d6804917ca011c5e280a1087a2f8452380670036075412c800b040e158c08f80eb0096300c07f80710eaa2ff43e48f49006e303402c857f0b4d02865d6808f17e2006c12285b917c20b5443a408596de023c5f8804b180601245f28047178a019400d8bad016a2f8404280a11e9230342bf845d0b2a2332050c047178a01245f28bad016a2f8400d801d00ce01a454a82cd059e1d543a0810503ae0f24122841f014215ec064842d001618b412d4105975a011c5e282cd059e1d543e4804917ca02d45f0804b1806158c2b88c0d041615fc1f685a6810b011c5e2804917ca2dbc05a8be100622f7c0258c030036019c5fe83e7074e02141668691059e)))) (q (q (ReplayFast.packedGroup 6 0x287c5118f07042a185a02dc027001e31e45fa8987015e1db4035404f801e31e429d8cf9004e035c113822119ba208464c4005801e31e4064800f18f204c401e8037026e003c63c8961130e00441018005184500f62538cf90952003c5a283e719ee20a424280f513d60b2c162812103a900de007864a804f00dc007854f004d00de01e8037094e33e42268bf51ca63d2c0b3403d806e009c0078cfb0aa611142538cf8806f009c007854f001e1962013c027001e31e4098800f18f22584232898702e22024630881516c9009e0078c79004e33f429c8961130e05c42958c611a7a34645124027968a129c67c8445089a33ec0788bf4803f003c0988c78801f007c67e8c230256003c67d83f50a6e009c24984c30fa21b8c01b8c6102b23c9c5cf8bf51e4233fa01bc141006d003e007881a806f308c6308cfd19fe14c401e400f804e007c099804f18c200dc6438159173e33f4611812b05de12240558471086610b41df841f024612bc3fa82031e4e15f40f78bf5195e3c7439f87530ef203fc00781e6809f009c67f852f003e33f4611803d9e8e1d6405587ad00b5009e00f8cfd1592318476d802701ee308c01e852f009e33fc7a387590f5a1f9c02dc41f0381013e01e801f0a9500f65648c61003e33f440d8cfb0a6e25840c3869d17e9007e00f8cff007a2b2463084e90a8e33ec2978b451bfa3b6c07480f501ee13cc02d8cf710520c4c0278cf480b7308c27483ef084a15e428081890fba33d43a98e3f037d013e0c4895e807b132c00fc839003e129c67c8cfb088a0fa401e80430952124c5a289eb00b603d43488c23005e1a7c00580d1105233dc02a87c103e602e466e804f02f107ce0178b450d8a1b343678cdd02f304a402f41118a6633fa01ec45719fe2e7c0b3803d12c214cc41c8cfa807b308c00f8111094e33e42548b451e4e2fd4226819119ea3c9418683110d3e3374657800b02f204a413a803d07ce20a467b401f8266007c08a41bf81fe04a466e401f959231840998b45003e308c22b8dfd037e3c045cf802717ea061c0f98eff089a21220f9cb9f17ea02fc01287490e8e07cc3718cdd120a392c12285b903ed07ce3a980e9025203fa027ccdd0412084c10b820f01f232bc65e8d011932013c67b41819e4e394c0b340f999ba083c07c8c98824b0c3467a40c9818e03040c08b9e80df049424c8cf71a020fb4016803f019232f40f9806f1cd61ec43dc87bb0d7a15f42bf85a1195e07d402f41f3807e340467b8499024a032465e84bb074e0fb401681fb0f761f3c2628fa30b4a1cbc06381f318f107ee0648cbd07da00b435e857d0afe166c2ce8caf0d5607d652b80bf17e903261f6802d01920854398872f0d561ecc3dd806f0b361af20f9c12519ee392c29781f51d95076672482a710e106067298bf4826314d467f40f999ba2d141048213042e32bc65e8d011afa3c64146409987d60fc467c83a919ed013e07481af0ade08845a280e102da33f41f88c230262337409c8d79110633d467c81d901f220bc6308c4f0932060404c804e83b30c24231413182da33f4098831f07e203a400f8027035e088461181971aaa076412c8563173e07cc0fac42b19fd07ce74483bc83db0fdc1fa8d0102da33f20d4c13d035213920dac4a90c9100a601483c2815711c405540e5875216142b68f130b1606d41d685ee8027100c072801283d7033c2da41e5989a06345f940f388e212cc25c84cd07b901de76b80f300ee0f7202ec2a30f1601720f1c0cf088a00020efc2a7046a3eaa08dc11b1bfa3a0a0edc3ab083a0ec424341d59f4a03e40b241d3891608cc24441cf88e2132c05540b58e3602d41598d8a839307ac3e641c38a4615a2040c08109ae25aa0dfc2bb0d2220ec1858d64820b1adc3da406381b20a4a022c47b012d010631082bd0d220e4c11f86f10c06207415385811eb236cc0318e530a86182414c403b870e0512018c031020a196a018c04104de1ae41778321007620ac41287eb1a42146c4a68dab0b32256425f80a300623de42388044820b256435c89611c0220ac3f5851b0976041425f40418082256200bc01710e506f600b863e8377005c40c40d3802e034a07ec01701f906b600b85b68353005c14841a1802e117a0cfc0170551066600b82ac832f005c1604193802e1ba20c2c0170cc905ce00b8650812b005c04a416d802e08a20b5c01706b5057e00b837082af005c14b4147802e0b1a0a1c01705c9048e00b84128243005c208411d802e0f7a08cc0170775045e00b839080a7005c029410b802e0dfa084c0170685023e00b833e80ff005c19e4069802e0ce2033c017064d019600b832480c7005c18c404b802e0c5a024c017060100ae00b802a808f005c03f40418d722584700882b0fd6146c25f8471008e2584700882b0fd625342cc832109fe25244b1869712ca1acc0208592808f11c44b08e0110561fac28d84bb098d00c64b086af05de13fc4278471006100ee33b803a808b1abc020c1df006319dc01884bb0a36205c394803b96262562018c2b512c2256434d8e0110561e5c17d81070965007615e86ed0062192430f80311c361bb442f801d0e3a06ec38f89c505920af4348803b0d920f6c2cb8ebf06de224201dc60105923dc46a58dfb0076005c15e833f08ee17bc18281b905be05a201dc017016a) (q (ReplayFast.packedGroup 6 0x7c03c80030de20e4c428802b0c42359409c8f4b05321f94153808d02d100ae1c982bd06ba2d6c14481af1a9228fc02081d6803f01cc03d8011057a1a44378862b0c7a18dc319819d013209ac00f8b5b06ba20d41d180b7053206bc6a480671c2d007e09a80790472090411f81f91c2a383c2c384b08007000c198819c80070044001832f0b7e3abc00f8d3100060cbc00886910b7e0d4436f871d009a054a00fc003009a01f403a846a8007004415e86910de200ac354806500d2186c2a1847b03421bc40a6801f083a000a00fc6a9003e1b5a015c5c9023a12aa00fc41d0f19004615e8d6504d604f40dd82230022007c19686d50da6200c0ca8b5b05e20a6468e83a2803f102415e8d65027a09ac111804701be04740dd86910de2381c27281b5094200dc02c80890bda090c12080c1003e00ac0a48e08818300a41d94089857a0d740a88088815f151439d8030813f087410c82a081330ca41958046810f05bc0434031812200c442a409192d600c404c809112bd0266018895f12b60b6c28389608123257428c895a806f11c417640318132256c2398b3d09e6106c018895d0a1a2584268871f0d62324401d84dd09b2171400bc71f0bda176400b819f00ea3f0405b80050de500c67428959013217244b38b3d006e25a430f84730d5e073c769816b12c20df44a584ff0062254467780908133026474289588133107c4b5895b0a2625840e7852512b9024642f824e80e33a143fb406f8ba61ea2035c7ef089227fa02dc80b055e14843f7405984723e9a02bc3f3000d01562a784aa80a33dcc0bd81771749013e3008405081a10e200cc6ed0031013626d86830e4a1ffc0e98e831575012e38f80ee8047008c7804043820e21e200fc34d003d00f611b81c8806f17fc0264027846e158200fc35501f9004e0b6810b0a95003e0c78191176d00363618864800b103410f40018026003400980bd0002027c5fa4001801e33f40008c4f000a126467c84930026016402b8c23023e03140618cfb197a0ff476c804b0c7615f47388d011f4616aa002c0130002313c00f818117ea02fc0bf8005173d007e0078cfd0002313c42b8c228027003c00f8807006e00046278c2301d6047c013801318f1009e00f852f007a33e41fe800f19fa00046278c2301d6047c01f8b4501c611ac300841f004e124c25e8ad107b63b646b08cf7074a18740d185d5076e17bc02387b902721d6466e81010426085c16687a3197a3404129856a804f00f467c83fd003e14bc071846b083e00dc5fa8001189e308c075811f0bba03fc0bf875518c21d0478e8026807b00dc00f852f001e33f40008c4f184603ac08f803f07d6126439a804301c600f467b800f19fa0004627849907d6308c075811f1b8e3a7c038841f0b4a3eec68040439846000462786810bb900f62018042806f007c007803719f200f44034043840603e409c8046807b003c67e8001189e14bc5a28e5301222e7c201840b00dd00de00f852f168a00dc1fe8090806f007c0078806803f007c0078cfd0002313c61180eb023e2d143c380ff0bba0fd41f883f907d602643a78cfb19ee340467c856d0eb6161408782ef01ca32bc17a82f319ea337403180d30d01007e000867b001f00dc007801f18f203242978001189e39846114037803e31e40008177189d007e0008c4f003e3e540c18f2718c1007e0078cff0a8e33ec09d8001189e308c08f802f007e007c3a787550eb61d8c3a0880d093a33e41ff81a702e6080c01b8159173e032c3b78d8107ee07b417b8d00806f33fc0008c4f18c213a42418bf50dce257a013c159173d007e0008c4f1d4e308a007c00f19f60004627801f18f205dc3a5401f910a003c67d80011f2a04444b040138d023bda007c00f10720592007c839001e124c6118001189e17740008f4b0d01003e0008c4f002633e424e800e8027004c20483af1cfd004e67f8c230002313c63c81770a6a0324730400f9846000462785dd1e963e52002c15918c10006002800f0a9e001400084ab1d06323a006c0c918f100160078c790192003400f80130336308c3b487510002003c63c8d770009004e007803d18f10036000800f18f205c4002cc1b18c100060028489001e31e40028cfd0a72124c0138001083e003467d843502d1003609780cf0abd00060078c79000a33f409785390926009c0008cfb019e157c0068e53173e10a467f4001800233e401b847d001b00dc0078c79000a33f429c898712c100060078c79000a33f40978539006e124c01383cb07d6130c3e787d10f761b8c02a83d319ee00340218cfb002600040288a20802731e420f84350e862e7a000c04319f6124c0028cfd07d6009c0078c79025e14e426187cf0f760f4c1d2805519ee0f5c3ea80130002033406380c1197a2e7c0ec8bf48027080c2d080f9002634040058d75041a3262021c493004e001467e83eb001e31e4097853909861f543df80cf08b100160078c79000a00f60938c22800b003c63c800519f614ec25184a9006e2d1401e868d0a8620bc4b089eb02fa049201ec00f18f2001467d853b019e00f426684a719f2010c09b849300b6013c005806b02fa05c467a8c61186e308c66e802f0aad01ae01b8137094e13340028cfb092633e401e800f18f2033c29d805b009e002c5c5802703d61d9c3b687bb03c6) (ReplayFast.packedGroup 6 0x132008c01d01c2046426c8010803b00442a485470b9a004426c817300233adc00e80110276375c323401d808a1b5400e816d0eca010405885d70bbe1912008c011016501161158011011d00ae2f68fbe803f3ba40e740118da6381c381808c80171c7c64840038e0e1abc35880110e3e012c1cb80030a9e37f42a88091107a1b72001c6b10d5e38dc008800b0d5a1a94031802b08ce151c1f0801f06de000a00fc33500b6007a015c04b0d621abc71b839700221c7c00586ad0d4a011476f802b066a152c37e85a9055e0282022c011034e018c02583970e3e1ac435686a50d5e198c6b380611ac60cd42a58e350dfa01ac2d482af008901862ae84b70bc5012e02580110e3e1ab435280830c4e08fc018806105363d2c68f806500ea1f7a041c6af00961ac45b2803100221c7c69e817502b637e2030c0110e3e1abc3588b650cc63504691815b02e9012e008871f0d621abc33187071c56018404880871c6e062a008c01112c2004400585271401004601885110017026c00586af1415002e00886af0cc6002c1cb8e291329002e35789ab0d5e1ac438f80950dda1c343568011132a180c049881d16920274041840f0096002a041cbe5196a11344fe404b809616a431d8a0f03c2254c0568c030afe3032025ca3903c2278a005c71f0d621ab435786930016012c69489f10b32022413b827504e22a4c547809f01160784041409f8bee1ce43f989db0b06283a044cb1f17ca32d458e827304f611340448a390bee200204ec1ff1a8e3f0204ac71f00221ac43578663012a018404e8989128a36844d1409d8e3e1ac435286af1b820cd406a8cde812b25744d5838b13b5018604a8d3d06bd004604e809b0d621ab435286af1416276c50789ab0e3e08bc018838b0c3e01841b7801080c328444ed80d5137e0ad4229806104a2166414f8efb141902761cb809b0d5e282c38f8d16802300ac008409b8d5e00c428a89fc812f045c024401b831a006a04ac23f1b89023e206813d008d018630a86a3050101260248060811b0124393408b80922792044c0491475020e0248a50810301241bd407f858a048203cce530ee101b61628f80807b0b1401e4069810602fc39e809a80cf007c25889f0800b04ec00240659e963c9c2aa40638e3e054405440598c42067c0f4405583e20c6a027c311022501364178eee8093013c08683770386013402489c0809f1e54036804e809b01b40ab837900aa01240268795137a26ec02789b7131617ec118809d0c99015679980490c1600c44e18515137901360e88b3d06e61784026837d071e1c6438a404d88e60df4026805506e6020202ac701168501366778373006201241bb804d009f01244e4404d871226da024c2b900923ccc51080310a2a280a024cf33009225840368fa9144901260368dc306f207f44b581fd0dd6267c05189ef04620adc1b186890a162874239884d0282053c0a58347091e1e9c1da8669066e28a40c282d90fa5011662f84e919e5004e2a8854b0f2218d409d801280871be45cd8ce2808308ac787403984ca02940e28046806f1c7c4fd402b86de00aa00fc043188e1254621401d827a1b543274019801239a200bc0170735004600182bd0d2200443238041003e006403c803704d615546f88489095600742b34037857a000c2ae835d0c8e1e441b686030f0611b43478db30c3a3c5c04585c11c8e10040c940198006007c2aa8019057a00443238517008a00dc01c84aa806f000c00f85550082004432386910b82101c01b4045803e0af400180110aba0d7432387910bfa06b4322877d1a7a039c0458d6504d607342b8804908820b8200cc2bd0006004432385170082201415e8018803f00443c08041057a000c2ae8b5b0c8e1a443788d650a2e04f402380451c0e007a022c0030aa101060018011057a191c02086d51ac9010600180110082191430083810d22074a020c003002215745ad80410d0a0bc2020c0030c8e1b540ce40378dc212aa008c2bd04d600441ae823f01ba0582008c2bd04d6000c348801116b6178c1a98571011e123a00fc54305fe1b1c7874011857a3594008813d04d6000c0a6816904b2037461a804f033d004615e8d65000619542aa8c370cbe21da001c0370006007c00880550082038c6a5819c8083007c0018011006e015415e84670c2205ca01bc19d006e11a423380990006004415e8dd50d22051431586330de220d4230869103b61e340478df4806f000c00f84aa80330cec6b24003857a0064358861f003a000c0088d65138a00dc1b6881d1b52110201bc00300321ac415e8d651ee200dc00e8322806f0064358800300570af434540198de21a4415e854308ea004400e802b00fe023c01b809700321f941588488806f1a442a18475012e1e32015c47f191e10dc04a863309de006200fc2bd0d2200dc022804d0056004415e804106ba007c51e86f11c4e0eb4258404d8de202c2015c6f100821f9415e835d16b6000c17883a30bde3d2c037809f00562142022c6f100821e34319863d0c560af41ae8b5b003e000c3488063009a118408e809f05320e8c08288370089013631986911331010600882bd0d2211e4032401f857a1a4402080650d66050c11f8239003e01cc0018011033a224461888031e2e1b82020c07300f62d6c02083a301320672020c2bd06ba))) (q (ReplayFast.packedGroup 6 0x27fc28a80308013142c01840078a5600c2000c01f04f20014003812100423c040188025034a3b6c00580010a96047402c83a1001100067b0800d001609e40038121004237dc008801309ea056c0cb80008017001c09080251db61524005400d800e3e340ac8b30801709e4002845b000e04840108f0100623ac4426804902b6003c7418065073e0e843fd805480131ddc5fb818d18a1001e00f8009000e0484010800b1e6e00c400d82eb02a200342a7871f0741003600381210042002c79b8009015d002e2a8871f000e04840108009006202ec175804f0035001e0038121004202dc06c85510e3e15d40184007801200c409082eb003605440038f690015001e0038009090200c4175815100921dc4040825700562cf2003c03100120bac0a8801b0dde1a44003800b08e60bfa005c005073d001e01880090e7600240188f6100160bac0a8815500360484010871f073e3da40f88f6d00da07343308db109e21bec01580fb186a001c21580370a5227c2005c1210062002417581510036002c2a6854f0e3e0e7c7b481c70239002e0188121004201ec03980b705d6006c0a8800b09ba153c09f871f01320e7a005c121004201cc05b803105d6054439d871f0062006c11e839f009207c43b88775054e0202004c121004a0454777807b00c9001638f807d000a00240d2871f0016134404186530cc20e6c287819e800b00240d381a50e3e187c0028e830e1d001638f861f01de002c41c86450c8e06f42688083000a194c330839b1ece008c037400985b61c7c041854f1bfa3ec4018800b0dda0024175839b051e01dc4198f7e80131c7c04182db0a9e37f4018884b0aa1001e5bb817702f62d9a001c003000e194c0a240038062000c00380091d0a1c2c35686af0d4a1ac4331865308e62c0c00e8605016a13cc59e848f0dea347c31a8f17176a058c0384003800e002438580030d62187c376884d00c62cf441a801308ce00ec26e80168013002400580070d5e1a94331865308e6187c758850f091e012c30281a91aca058c1ba804d0052014c0e681b10e121bea004c009000e194c23987108013001c00180310d5e1ac432986ed0236002c35686a50cc617f46e5812100d60cd403880090102057414581cb004d002666a818f1881001e3768473000e1a342a1800902a2045c1a58826801300240038d830dda11cc346854302be187c0308717191e01fc27b8b3d02423d843ed8085073605ac0d981b70c4a217403580711e4618e431b802b1ca602dc0448b930c0a336466b842900cd00263768473000e1a342a18b5f00fe3d84042805a800f021c30f806108e61724742884d00d62cf47b080070172036c0ad8159001211bc6f940099e3e28ac02286ff03b9001e30f8061010e1c5c2e4884d02963d840908b3d04f23a142398009005e1bec73689eb014e33bc69e82e70bda27ac18881b9026e3bbc2668c370bb2001c0ae87e1095a00e47668642800f39b436889eb05de3bbc2498137099a06ac0188169010209140068033007a17040cc80bd0b8e001c0168c7d002a017c32e87c10e7e2a1c3d78b830d7a2e1200ac5c7087e1d7c00a812900d22dc200ac6b518de31d46328015170210ac2bf89b0800f001c093812d0069001e01986d1000e006413f8785007e32cc5ff8041198d00fe3de87370f120a8c64f401999d233c439b8ca8800f171c01986d10032001c01ac17b1751001e0198035007e1974003876b11022eaa01ac04316e500662e386d1006a0064021817b16d5010e29a805c803300fc00c85ac807f1d7403486a6806b1ad401a8057000e0f9c6754035972e2e7439b8b8c805f37cc0558382801b3bbc4f584cd026e00f402340098c3e018404387170b92323c59e85ed0bb200c47b0812100d611cc27b8279109a3a1427386ed00f205740408089001200bc00687fb02120192017c051005e05541228b3d0bda17647b08667176a01c4036860d04ce03cc1f1863d0c7217d43378721042e010c03a803507ee1504214803f0b6613aa01ac66d0eaa05ec0bb803480eb3a144f8851100e9010e33785f50cd62ddc2bb8102801300c42e4861f0cbe34f47a580b7052a1e841cc86710e0601c433380430012319c6158c71182a31b435f8246801305dc6088b7918921e740044079806201e40b440898696051c0d9808103be0e6a043c47302d613d437684730d22150c15f8f6100a502162d785fd05ae120407640838d62323a03bcaf50f21006e03b801a80131e6428080090b461f7200dc01b177205ec617404f82a20e82022ce7b0f22106420a85ed022e0234022813b16063ed404286af0296014c0278b4b01e61a1c173825e809f04ec365804f037101160188419082a17b40b481650646394c0a5805300e61dc40228b0f009e0c340dc40018092000203ec003191d003e00781e480ef006c0be8191176101d674289f10a4e28ba038c80b094a1454157406b86c2025a032cf6100e100ee38f803a803b1bb400e401b831e006a02cc07d00b1018e38f881080c31c7c387405d825a017201fc03f0c1d016e35780f3161e01da026c4f508e61a447588375091e16f437b402d97ba2f2c5d38b69179a2f54094802c808b011463b8191179d012e35286af0e3501160be8fb2805b00b43de87370e7e207a00cc65d0031010610380c304ea353200ecdfd0d62) (q (ReplayFast.packedGroup 2 0x7c001800e8003001c0028001000e007c008400193fa000428f8a08800b001c0008004800f00340044005800a001a008c1c3000f003c00389fe8007000c152400f80062872006c0030401002e0018a128013000c5128fa90061001628e8030800700240028003142a00240028a010a4200c2004c0030012) (ReplayFast.packedGroup 0 0x1c00280010016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21121 : (runProg 6 (evenMask 217) (s21121,get4 s21121 0) p21121).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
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
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h47 h64 h74 h78 h79 h96 h103 h106 h110 h120
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s21121 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3803,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z969,(R (R (R Z5601 u32 32) u96 96) u103 103),Z969,Z969⟩,⟨(R u68 Z1854 68),Z7020,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u120 (R u117 Z2782 117) 120)⟩,⟨⟨Z175,Z4296,Z175,Z175⟩,⟨Z1151,Z6052,Z1151,Z1151⟩,⟨(R u121 Z2128 121),Z7472,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2974 121)⟩,⟨⟨(R Z464 u42 42),(R Z4536 u103 103),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1372,(R Z6386 u110 110),Z1372,Z1372⟩,⟨(R (R Z2370 u14 14) u42 42),(R Z7768 u64 64),(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,(R Z3207 u110 110)⟩,⟨⟨Z717,(R Z5034 u79 79),Z717,Z717⟩,⟨Z1565,Z6782,Z1565,Z1565⟩,Z2634,Z3534⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1008 68),(R (R Z5635 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1929,(R (R Z7127 u64 64) u74 74),Z1929,Z1929⟩,(R u120 (R u117 Z2836 117) 120)⟩,⟨⟨(R Z254 u14 14),(R (R Z4372 u32 32) u96 96),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z6122 u74 74),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2217,Z7576,Z2217,Z2217⟩,(R u57 Z3013 57)⟩,⟨⟨(R u4 Z551 4),Z4622,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1398,(R Z6448 u64 64),Z1398,Z1398⟩,(R u47 Z2416 47),(R u120 Z3301 120)⟩,⟨⟨(R Z783 u32 32),Z5130,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R (R Z1603 u79 79) u96 96),Z6848,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,Z2675,Z3589⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4080 u79 79) u103 103),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1067 117),(R Z5731 u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1975 u110 110),Z7238,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u120 Z2907 120)⟩,⟨⟨(R u4 Z339 4),(R (R Z4440 u32 32) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1271 121),Z6208,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2261,Z7660,Z2261,Z2261⟩,(R Z3075 u64 64)⟩,⟨⟨Z599,Z4722,Z599,Z599⟩,⟨Z1450,(R Z6554 u110 110),Z1450,Z1450⟩,Z2469,Z3376⟩,⟨⟨Z887,(R (R Z5344 u32 32) u96 96),Z887,Z887⟩,⟨Z1744,(R Z6913 u110 110),Z1744,Z1744⟩,Z2716,Z3651⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4196,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1119,Z5970,Z1119,Z1119⟩,⟨(R u120 Z2070 120),(R Z7361 u64 64),(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u68 Z377 68),(R Z4470 u103 103),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1329,Z6302,Z1329,Z1329⟩,⟨(R u106 Z2284 106),Z7706,(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3104⟩,⟨⟨(R u78 (R Z699 u74 74) 78),(R (R (R Z4984 u32 32) u79 79) u96 96),(R u78 (R Z699 u74 74) 78),(R u78 (R Z699 u74 74) 78)⟩,⟨Z1500,(R Z6694 u110 110),Z1500,Z1500⟩,(R u121 (R u117 Z2551 117) 121),Z3427⟩,⟨⟨Z935,(R (R Z5442 u32 32) u96 96),Z935,Z935⟩,⟨(R Z1816 u103 103),(R Z6958 u64 64),(R Z1816 u103 103),(R Z1816 u103 103)⟩,(R u117 Z2744 117),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3823,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z978 4),(R (R Z5617 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1862 68),(R Z7032 u110 110),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2786 117)⟩,⟨⟨(R u65 Z202 65),(R (R Z4318 u32 32) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1160,Z6078,Z1160,Z1160⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u110 110),(R Z7484 u110 110),(R (R u106 (R Z2184 u74 74) 106) u110 110),(R (R u106 (R Z2184 u74 74) 106) u110 110)⟩,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨Z512,(R Z4548 u103 103),Z512,Z512⟩,⟨Z1376,Z6402,Z1376,Z1376⟩,⟨(R u47 Z2404 47),(R Z7822 u64 64),(R u47 Z2404 47),(R u47 Z2404 47)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u47 Z721 47),Z5064,(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1569,Z6791,Z1569,Z1569⟩,Z2648,Z3547⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3875,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1015 68),(R (R Z5642 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1939,(R Z7187 u64 64),Z1939,Z1939⟩,(R u120 Z2891 120)⟩,⟨⟨Z277,Z4386,Z277,Z277⟩,⟨(R u120 Z1215 120),(R Z6146 u74 74),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2225,(R Z7584 u110 110),Z2225,Z2225⟩,(R u121 Z3028 121)⟩,⟨⟨(R u4 Z560 4),Z4632,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1422,Z6474,Z1422,Z1422⟩,(R u47 Z2420 47),Z3331⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R (R Z5236 u32 32) u96 96) u103 103),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u65 Z1689 65),(R Z6890 u74 74),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2690,Z3596⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4116 u79 79),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1088,Z5790,Z1088,Z1088⟩,⟨(R u47 Z1986 47),(R Z7244 u110 110),(R u47 Z1986 47),(R u47 Z1986 47)⟩,(R u120 Z2911 120)⟩,⟨⟨(R u4 Z346 4),(R (R Z4448 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1279 121),(R Z6232 u64 64),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2268 u42 42),Z7671,(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3091⟩,⟨⟨(R u78 Z631 78),(R (R (R Z4924 u32 32) u79 79) u96 96),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1473,(R Z6600 u64 64),Z1473,Z1473⟩,Z2499,Z3385⟩,⟨⟨Z895,(R (R Z5351 u32 32) u96 96),Z895,Z895⟩,⟨Z1761,(R Z6931 u64 64),Z1761,Z1761⟩,(R u53 Z2725 53),Z3692⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4220,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1126,Z5986,Z1126,Z1126⟩,⟨(R u120 Z2076 120),Z7428,(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u121 Z2941 121)⟩,⟨⟨Z387,Z4486,Z387,Z387⟩,⟨(R Z1338 u74 74),Z6322,(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R u47 Z2299 47),(R Z7714 u110 110),(R u47 Z2299 47),(R u47 Z2299 47)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R (R Z4989 u32 32) u79 79) u96 96),(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨Z1518,Z6716,Z1518,Z1518⟩,Z2582,Z3470⟩,⟨⟨Z944,(R (R Z5514 u32 32) u96 96),Z944,Z944⟩,⟨(R u4 Z1825 4),Z6983,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2749 117),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3837,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z986 4),(R (R Z5622 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1874 53),(R Z7042 u74 74),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2817 53)⟩,⟨⟨(R u65 Z213 65),(R Z4328 u103 103),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1164,(R Z6098 u64 64),Z1164,Z1164⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u110 110),(R Z7500 u64 64),(R (R u106 (R Z2188 u74 74) 106) u110 110),(R (R u106 (R Z2188 u74 74) 106) u110 110)⟩,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨Z535,Z4594,Z535,Z535⟩,⟨Z1384,Z6422,Z1384,Z1384⟩,⟨(R u47 Z2408 47),(R (R Z7839 u64 64) u110 110),(R u47 Z2408 47),(R u47 Z2408 47)⟩,Z3259⟩,⟨⟨(R u47 Z725 47),(R (R Z5115 u32 32) u96 96),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨Z1573,(R Z6828 u64 64),Z1573,Z1573⟩,Z2660,Z3566⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3880,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1032 53),Z5681,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1957,Z7194,Z1957,Z1957⟩,(R u120 Z2897 120)⟩,⟨⟨Z303,Z4414,Z303,Z303⟩,⟨(R Z1229 u96 96),(R (R Z6168 u64 64) u74 74),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2237 u111 111),Z7597,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u121 Z3038 121)⟩,⟨⟨(R u4 Z566 4),Z4650,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1436,Z6508,Z1436,Z1436⟩,(R u47 Z2455 47),Z3352⟩,⟨⟨(R u65 Z843 65),Z5253,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),Z6902,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2696,Z3632⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4138 u32 32) u96 96),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1101,Z5809,Z1101,Z1101⟩,⟨Z2030,(R Z7264 u64 64),Z2030,Z2030⟩,(R u57 Z2929 57)⟩,⟨⟨(R u4 Z353 4),(R (R Z4459 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1300,Z6250,Z1300,Z1300⟩,⟨(R u106 Z2272 106),(R (R Z7684 u64 64) u110 110),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3096⟩,⟨⟨(R u78 Z635 78),(R (R (R Z4953 u32 32) u79 79) u96 96),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1479,Z6646,Z1479,Z1479⟩,(R (R Z2504 u110 110) u111 111),Z3413⟩,⟨⟨Z905,(R Z5370 u103 103),Z905,Z905⟩,⟨Z1782,Z6937,Z1782,Z1782⟩,(R u53 Z2736 53),Z3726⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4243,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1130,Z6022,Z1130,Z1130⟩,⟨(R u121 (R u106 Z2112 106) 121),Z7438,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u1 Z398 1),(R Z4518 u103 103),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1346,Z6342,Z1346,Z1346⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z7728 u110 110),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u47 Z709 47),(R Z5000 u79 79),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨(R u78 Z1534 78),(R Z6733 u74 74),(R u78 Z1534 78),(R u78 Z1534 78)⟩,Z2602,Z3489⟩,⟨⟨Z954,(R (R Z5589 u32 32) u96 96),Z954,Z954⟩,⟨(R u4 Z1833 4),(R Z6991 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2758 53),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z999 68),(R (R Z5629 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1914 117),(R (R Z7094 u64 64) u74 74),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u53 Z2821 53)⟩,⟨⟨Z228,Z4359,Z228,Z228⟩,⟨Z1178,(R Z6106 u74 74),Z1178,Z1178⟩,⟨Z2198,(R Z7530 u64 64),Z2198,Z2198⟩,(R u57 Z3002 57)⟩,⟨⟨(R Z544 u79 79),Z4604,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1390,(R Z6434 u110 110),Z1390,Z1390⟩,(R u47 Z2412 47),(R u120 Z3292 120)⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R Z5120 u32 32) u96 96),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1597,Z6833,Z1597,Z1597⟩,Z2666,Z3577⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3884,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1058 117),(R Z5720 u103 103),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1971 u110 110),Z7200,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u120 Z2903 120)⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R (R (R Z4428 u32 32) u96 96) u103 103),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R u57 Z1248 57),Z6184,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2241 u111 111),Z7641,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3052⟩,⟨⟨(R u68 Z589 68),Z4683,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1444,(R Z6532 u64 64),Z1444,Z1444⟩,(R u47 Z2461 47),Z3359⟩,⟨⟨Z859,(R Z5329 u103 103),Z859,Z859⟩,⟨Z1735,Z6908,Z1735,Z1735⟩,(R u120 Z2705 120),Z3641⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4156,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1114,Z5954,Z1114,Z1114⟩,⟨(R Z2055 u56 56),(R (R Z7289 u64 64) u110 110),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u68 Z367 68),(R (R Z4465 u32 32) u96 96),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1311,(R Z6278 u110 110),Z1311,Z1311⟩,⟨(R u106 Z2279 106),(R Z7693 u110 110),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3100⟩,⟨⟨(R u78 Z680 78),(R (R (R Z4979 u32 32) u79 79) u96 96),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1496,Z6666,Z1496,Z1496⟩,(R u57 (R u53 Z2518 53) 57),Z3420⟩,⟨⟨Z914,(R (R (R Z5432 u32 32) u96 96) u103 103),Z914,Z914⟩,⟨Z1799,Z6941,Z1799,Z1799⟩,(R u117 Z2740 117),Z3732⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4270 u103 103),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1137,Z6036,Z1137,Z1137⟩,⟨(R u121 Z2121 121),(R Z7452 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u65 Z430 65),(R Z4526 u103 103),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1364,Z6358,Z1364,Z1364⟩,⟨Z2350,(R Z7753 u64 64),Z2350,Z2350⟩,(R Z3181 u64 64)⟩,⟨⟨Z713,(R (R Z5011 u79 79) u103 103),Z713,Z713⟩,⟨(R u78 Z1546 78),Z6753,(R u78 Z1546 78),(R u78 Z1546 78)⟩,Z2610,Z3501⟩,⟨⟨Z964,(R (R Z5596 u32 32) u96 96),Z964,Z964⟩,⟨(R u4 Z1838 4),Z7009,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2762 53),Z3797⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3805,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z970,(R (R (R Z5605 u32 32) u96 96) u103 103),Z970,Z970⟩,⟨(R u68 Z1857 68),(R Z7021 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u120 (R u117 Z2783 117) 120)⟩,⟨⟨(R u1 Z176 1),Z4302,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1155,Z6058,Z1155,Z1155⟩,⟨(R u106 Z2164 106),(R Z7473 u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z4542 u103 103),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1373,Z6394,Z1373,Z1373⟩,⟨(R (R Z2371 u14 14) u42 42),(R Z7790 u64 64),(R (R Z2371 u14 14) u42 42),(R (R Z2371 u14 14) u42 42)⟩,(R Z3208 u110 110)⟩,⟨⟨(R u47 Z718 47),(R Z5035 u79 79),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1566,Z6785,Z1566,Z1566⟩,Z2635,Z3540⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1010 68),(R (R Z5636 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1933,(R (R Z7136 u64 64) u74 74),Z1933,Z1933⟩,(R u117 Z2843 117)⟩,⟨⟨(R u78 Z262 78),Z4374,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z6126 u74 74),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2219,(R Z7577 u64 64),Z2219,Z2219⟩,(R u57 Z3014 57)⟩,⟨⟨(R u4 Z554 4),Z4624,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1415 u32 32),Z6450,(R Z1415 u32 32),(R Z1415 u32 32)⟩,(R u47 Z2417 47),(R u120 Z3304 120)⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z5139 u103 103),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z6873 u64 64),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,Z2680,Z3591⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4088 u79 79),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5732 u103 103),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1976 u110 110),Z7241,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u120 Z2908 120)⟩,⟨⟨(R u4 Z340 4),(R (R Z4442 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1274 121),Z6210,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2264 u42 42),Z7665,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3085⟩,⟨⟨Z615,Z4727,Z615,Z615⟩,⟨Z1469,Z6564,Z1469,Z1469⟩,Z2472,Z3380⟩,⟨⟨Z888,(R (R Z5345 u32 32) u96 96),Z888,Z888⟩,⟨(R u106 Z1746 106),Z6915,(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u53 Z2721 53),Z3689⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4202 u32 32) u96 96),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1123,Z5974,Z1123,Z1123⟩,⟨Z2071,(R Z7369 u64 64),Z2071,Z2071⟩,(R u121 Z2938 121)⟩,⟨⟨(R u68 Z378 68),Z4478,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1335 u74 74),Z6306,(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨Z2287,(R Z7708 u110 110),Z2287,Z2287⟩,Z3105⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R (R Z4985 u32 32) u79 79) u96 96),(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨Z1505,(R (R Z6700 u64 64) u110 110),Z1505,Z1505⟩,Z2560,Z3441⟩,⟨⟨Z938,(R Z5455 u103 103),Z938,Z938⟩,⟨(R Z1817 u103 103),Z6964,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u117 Z2745 117),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3830,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z980 4),(R (R Z5618 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1863 68),(R (R Z7033 u64 64) u110 110),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2787 117)⟩,⟨⟨(R u65 Z206 65),(R (R Z4320 u32 32) u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1161,(R Z6086 u110 110),Z1161,Z1161⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u110 110),(R (R Z7485 u64 64) u110 110),(R (R u106 (R Z2185 u74 74) 106) u110 110),(R (R u106 (R Z2185 u74 74) 106) u110 110)⟩,(R u121 Z2979 121)⟩,⟨⟨Z514,(R Z4552 u103 103),Z514,Z514⟩,⟨Z1377,Z6406,Z1377,Z1377⟩,⟨(R u47 Z2405 47),(R Z7826 u64 64),(R u47 Z2405 47),(R u47 Z2405 47)⟩,Z3244⟩,⟨⟨Z722,(R (R Z5075 u32 32) u96 96),Z722,Z722⟩,⟨Z1570,(R Z6805 u64 64),Z1570,Z1570⟩,Z2649,Z3548⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3876,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1016 68),(R (R Z5646 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1942,Z7191,Z1942,Z1942⟩,(R u120 Z2893 120)⟩,⟨⟨Z281,Z4388,Z281,Z281⟩,⟨(R u120 Z1218 120),(R (R Z6154 u74 74) u110 110),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2230,Z7586,Z2230,Z2230⟩,(R u121 Z3029 121)⟩,⟨⟨(R u4 Z561 4),Z4639,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1423,(R Z6492 u64 64),Z1423,Z1423⟩,(R u47 Z2421 47),Z3339⟩,⟨⟨Z811,(R (R Z5238 u32 32) u96 96),Z811,Z811⟩,⟨(R u65 Z1692 65),(R Z6893 u74 74),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2691 u56 56),Z3603⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4118 u79 79),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1090,Z5795,Z1090,Z1090⟩,⟨Z1990,(R Z7247 u64 64),Z1990,Z1990⟩,(R u57 Z2920 57)⟩,⟨⟨(R u4 Z347 4),(R (R Z4450 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1280 121),Z6234,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2269 106),(R Z7672 u64 64),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3092⟩,⟨⟨(R u78 Z632 78),(R (R (R Z4939 u32 32) u79 79) u96 96),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1474,(R Z6628 u64 64),Z1474,Z1474⟩,(R (R Z2501 u110 110) u111 111),Z3386⟩,⟨⟨Z897,(R Z5366 u103 103),Z897,Z897⟩,⟨Z1765,Z6933,Z1765,Z1765⟩,(R u53 Z2726 53),Z3694⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4224,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1127,Z6002,Z1127,Z1127⟩,⟨(R Z2078 u103 103),(R Z7433 u64 64),(R Z2078 u103 103),(R Z2078 u103 103)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u1 Z389 1),Z4490,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1339 u74 74),Z6326,(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨(R u47 Z2306 47),Z7716,(R u47 Z2306 47),(R u47 Z2306 47)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z706,(R (R (R Z4990 u32 32) u79 79) u96 96),Z706,Z706⟩,⟨(R (R Z1521 u14 14) u32 32),Z6719,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,Z2585,Z3471⟩,⟨⟨Z945,(R (R Z5515 u32 32) u96 96),Z945,Z945⟩,⟨(R u4 Z1827 4),Z6984,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2750 117),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3841,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z987 4),(R (R Z5624 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1903 117),(R Z7070 u74 74),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u53 Z2818 53)⟩,⟨⟨(R u65 Z214 65),Z4336,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1169,(R Z6099 u64 64),Z1169,Z1169⟩,⟨Z2189,(R Z7511 u64 64),Z2189,Z2189⟩,Z2999⟩,⟨⟨(R Z540 u79 79),Z4596,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1386,Z6424,Z1386,Z1386⟩,⟨(R u47 Z2409 47),(R (R Z7845 u64 64) u110 110),(R u47 Z2409 47),(R u47 Z2409 47)⟩,(R Z3260 u111 111)⟩,⟨⟨Z758,(R (R (R Z5116 u32 32) u96 96) u103 103),Z758,Z758⟩,⟨Z1590,Z6829,Z1590,Z1590⟩,Z2661,Z3568⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3881,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1038 53),(R Z5717 u103 103),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1962,Z7196,Z1962,Z1962⟩,(R u120 Z2899 120)⟩,⟨⟨Z304,(R (R Z4422 u32 32) u96 96),Z304,Z304⟩,⟨Z1235,Z6170,Z1235,Z1235⟩,⟨(R Z2238 u111 111),(R Z7614 u110 110),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u68 Z577 68),Z4652,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1441 u96 96),Z6510,(R Z1441 u96 96),(R Z1441 u96 96)⟩,(R u47 Z2456 47),Z3353⟩,⟨⟨(R u65 Z845 65),(R Z5263 u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1706,Z6903,Z1706,Z1706⟩,(R u120 Z2697 120),Z3633⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4140 u32 32) u96 96),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1103,Z5817,Z1103,Z1103⟩,⟨Z2032,(R Z7277 u64 64),Z2032,Z2032⟩,(R u121 Z2930 121)⟩,⟨⟨(R u68 Z361 68),(R (R Z4460 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1302,Z6254,Z1302,Z1302⟩,⟨Z2273,(R Z7687 u64 64),Z2273,Z2273⟩,Z3097⟩,⟨⟨Z644,(R Z4957 u79 79),Z644,Z644⟩,⟨Z1484,(R Z6650 u64 64),Z1484,Z1484⟩,(R Z2505 u111 111),Z3415⟩,⟨⟨Z908,(R Z5371 u103 103),Z908,Z908⟩,⟨Z1787,Z6938,Z1787,Z1787⟩,(R u117 Z2737 117),Z3727⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4262 u32 32) u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1132,(R Z6028 u64 64),Z1132,Z1132⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z7440 u110 110),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z424 65),(R Z4520 u103 103),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1349,(R Z6346 u64 64),Z1349,Z1349⟩,⟨(R (R Z2344 u110 110) u111 111),(R (R Z7729 u64 64) u110 110),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3158⟩,⟨⟨Z710,(R (R Z5004 u79 79) u103 103),Z710,Z710⟩,⟨(R u78 Z1536 78),(R Z6736 u74 74),(R u78 Z1536 78),(R u78 Z1536 78)⟩,Z2606,Z3493⟩,⟨⟨Z956,(R (R Z5590 u32 32) u96 96),Z956,Z956⟩,⟨(R u4 Z1834 4),Z6992,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2759 53),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1002 68),(R (R Z5630 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1917 117),(R Z7098 u74 74),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u53 Z2822 53)⟩,⟨⟨(R Z249 u14 14),Z4362,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1179,(R Z6110 u74 74),Z1179,Z1179⟩,⟨Z2204,(R (R Z7563 u64 64) u110 110),Z2204,Z2204⟩,(R u57 Z3003 57)⟩,⟨⟨(R Z545 u79 79),Z4610,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1391,Z6442,Z1391,Z1391⟩,(R u47 Z2413 47),Z3293⟩,⟨⟨(R Z780 u14 14),(R (R Z5121 u32 32) u96 96),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z6835 u110 110),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,Z2668,Z3583⟩⟩,⟨⟨⟨Z88,Z3886,Z88,Z88⟩,⟨(R u117 Z1059 117),(R Z5723 u103 103),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1972 u110 110),(R Z7201 u64 64),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u120 Z2904 120)⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R (R Z4434 u32 32) u96 96),(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R u121 Z1265 121),Z6188,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2242,(R Z7642 u64 64),Z2242,Z2242⟩,Z3072⟩,⟨⟨(R u68 Z590 68),Z4699,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1445 u96 96),Z6542,(R Z1445 u96 96),(R Z1445 u96 96)⟩,(R u47 Z2463 47),Z3372⟩,⟨⟨Z864,(R (R Z5340 u32 32) u96 96),Z864,Z864⟩,⟨(R Z1736 u42 42),Z6909,(R Z1736 u42 42),(R Z1736 u42 42)⟩,Z2706,Z3642⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4160,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1115,(R Z5958 u74 74),Z1115,Z1115⟩,⟨(R Z2056 u56 56),(R Z7306 u64 64),(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u68 Z371 68),(R (R Z4466 u32 32) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1312,Z6286,Z1312,Z1312⟩,⟨(R u106 Z2280 106),Z7695,(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3101⟩,⟨⟨(R u78 Z681 78),(R (R (R (R Z4980 u32 32) u79 79) u96 96) u103 103),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1497,(R Z6672 u64 64),Z1497,Z1497⟩,(R u121 (R u117 Z2538 117) 121),Z3422⟩,⟨⟨Z915,(R (R Z5434 u32 32) u96 96),Z915,Z915⟩,⟨(R Z1813 u103 103),(R Z6942 u110 110),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u117 Z2741 117),Z3742⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4272 u103 103),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1139,Z6038,Z1139,Z1139⟩,⟨(R u121 Z2123 121),(R Z7460 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u65 Z431 65),(R Z4528 u103 103),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1365,Z6362,Z1365,Z1365⟩,⟨Z2351,(R Z7758 u64 64),Z2351,Z2351⟩,Z3183⟩,⟨⟨(R u47 Z714 47),(R Z5022 u79 79),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨(R Z1548 u96 96),Z6757,(R Z1548 u96 96),(R Z1548 u96 96)⟩,Z2611,Z3505⟩,⟨⟨Z966,(R (R Z5597 u32 32) u96 96),Z966,Z966⟩,⟨(R u68 Z1848 68),Z7014,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2763 53),Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3806,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z973 4),(R (R (R Z5606 u32 32) u96 96) u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1859 68),(R Z7026 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2784 117)⟩,⟨⟨(R u1 Z180 1),Z4303,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1157,Z6074,Z1157,Z1157⟩,⟨(R u106 Z2176 106),(R Z7478 u64 64),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u121 Z2976 121)⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4543 u103 103),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1374,(R Z6398 u64 64),Z1374,Z1374⟩,⟨(R u47 Z2402 47),(R Z7799 u110 110),(R u47 Z2402 47),(R u47 Z2402 47)⟩,(R Z3209 u110 110)⟩,⟨⟨Z719,(R Z5040 u79 79),Z719,Z719⟩,⟨Z1567,Z6786,Z1567,Z1567⟩,Z2645,Z3543⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1012 68),(R (R Z5637 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1935,(R (R Z7144 u64 64) u74 74),Z1935,Z1935⟩,(R u117 Z2845 117)⟩,⟨⟨(R u78 Z268 78),(R Z4378 u103 103),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1211,(R Z6130 u74 74),Z1211,Z1211⟩,⟨Z2223,Z7579,Z2223,Z2223⟩,(R u121 Z3026 121)⟩,⟨⟨(R u4 Z555 4),Z4626,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1418,Z6468,Z1418,Z1418⟩,(R u47 Z2418 47),(R u120 Z3307 120)⟩,⟨⟨(R u78 Z797 78),(R (R Z5195 u32 32) u96 96),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1659,(R Z6884 u74 74),Z1659,Z1659⟩,Z2681,Z3593⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4092 u79 79),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1076,(R Z5737 u103 103),Z1076,Z1076⟩,⟨(R u47 Z1982 47),Z7242,(R u47 Z1982 47),(R u47 Z1982 47)⟩,(R u120 Z2909 120)⟩,⟨⟨(R u4 Z341 4),(R (R Z4444 u32 32) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1276 121),(R Z6218 u110 110),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2266 u42 42),(R Z7666 u64 64),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3086⟩,⟨⟨Z618,(R Z4912 u79 79),Z618,Z618⟩,⟨Z1471,(R Z6568 u64 64),Z1471,Z1471⟩,Z2497,Z3382⟩,⟨⟨Z891,(R (R Z5346 u32 32) u96 96),Z891,Z891⟩,⟨(R u106 Z1752 106),(R Z6916 u64 64),(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u53 Z2722 53),Z3690⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4204 u32 32) u96 96),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1124,Z5978,Z1124,Z1124⟩,⟨(R u120 Z2072 120),Z7412,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u68 Z379 68),Z4482,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1336,Z6310,Z1336,Z1336⟩,⟨Z2293,Z7712,Z2293,Z2293⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u110 110),(R (R (R Z4986 u32 32) u79 79) u96 96),(R (R u78 (R Z701 u74 74) 78) u110 110),(R (R u78 (R Z701 u74 74) 78) u110 110)⟩,⟨Z1507,(R Z6712 u64 64),Z1507,Z1507⟩,Z2576,Z3445⟩,⟨⟨Z940,Z5479,Z940,Z940⟩,⟨Z1818,(R Z6970 u64 64),Z1818,Z1818⟩,(R u117 Z2747 117),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3833,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z982 4),(R (R Z5619 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1864 68),(R Z7036 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2788 117)⟩,⟨⟨(R u65 Z208 65),Z4322,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1162,Z6094,Z1162,Z1162⟩,⟨(R u106 (R Z2186 u74 74) 106),Z7490,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨Z515,Z4590,Z515,Z515⟩,⟨Z1379,Z6412,Z1379,Z1379⟩,⟨(R u47 Z2406 47),(R (R Z7829 u64 64) u110 110),(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3255⟩,⟨⟨(R u47 Z723 47),(R Z5077 u103 103),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z1571,Z6807,Z1571,Z1571⟩,Z2658,Z3550⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3877,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1023,(R (R Z5652 u32 32) u96 96),Z1023,Z1023⟩,⟨Z1951,Z7192,Z1951,Z1951⟩,(R u120 Z2895 120)⟩,⟨⟨Z301,Z4404,Z301,Z301⟩,⟨(R u120 Z1221 120),(R Z6162 u74 74),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2235,(R Z7587 u64 64),Z2235,Z2235⟩,(R u121 Z3036 121)⟩,⟨⟨(R u4 Z563 4),Z4644,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1424,Z6494,Z1424,Z1424⟩,(R u47 Z2423 47),Z3341⟩,⟨⟨(R u1 Z814 1),(R (R Z5245 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),(R (R Z6900 u64 64) u74 74),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2692 u56 56),Z3613⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4120 u79 79),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1093,Z5796,Z1093,Z1093⟩,⟨(R u47 Z1995 47),Z7248,(R u47 Z1995 47),(R u47 Z1995 47)⟩,(R u57 Z2922 57)⟩,⟨⟨(R u4 Z351 4),(R (R Z4452 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1288,Z6238,Z1288,Z1288⟩,⟨(R u106 Z2270 106),(R Z7677 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3094⟩,⟨⟨(R u78 Z633 78),(R (R Z4941 u79 79) u103 103),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1475,Z6630,Z1475,Z1475⟩,(R (R Z2502 u110 110) u111 111),Z3390⟩,⟨⟨Z899,(R Z5367 u103 103),Z899,Z899⟩,⟨Z1771,Z6935,Z1771,Z1771⟩,(R u53 Z2729 53),Z3696⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4228,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1128,Z6006,Z1128,Z1128⟩,⟨Z2083,Z7436,Z2083,Z2083⟩,(R u121 Z2943 121)⟩,⟨⟨(R u1 Z392 1),Z4502,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1340 u74 74),Z6330,(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨(R u47 Z2308 47),(R Z7717 u64 64),(R u47 Z2308 47),(R u47 Z2308 47)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z707,(R Z4994 u79 79),Z707,Z707⟩,⟨Z1531,Z6725,Z1531,Z1531⟩,Z2598,Z3472⟩,⟨⟨Z950,(R (R Z5519 u32 32) u96 96),Z950,Z950⟩,⟨(R u4 Z1828 4),Z6985,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2751 117),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z989 4),(R (R Z5625 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1905 117),(R Z7071 u74 74),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u53 Z2819 53)⟩,⟨⟨(R u65 Z218 65),Z4340,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1172,(R Z6100 u64 64),Z1172,Z1172⟩,⟨(R u47 Z2194 47),Z7516,(R u47 Z2194 47),(R u47 Z2194 47)⟩,(R u57 Z3000 57)⟩,⟨⟨(R Z541 u79 79),Z4598,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1387,Z6426,Z1387,Z1387⟩,⟨(R u47 Z2410 47),(R (R Z7851 u64 64) u110 110),(R u47 Z2410 47),(R u47 Z2410 47)⟩,(R Z3261 u111 111)⟩,⟨⟨Z765,(R (R Z5118 u32 32) u96 96),Z765,Z765⟩,⟨Z1592,Z6831,Z1592,Z1592⟩,Z2663,Z3570⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3882,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1053 117),(R Z5718 u103 103),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1963,Z7197,Z1963,Z1963⟩,(R u120 Z2901 120)⟩,⟨⟨(R Z328 u79 79),(R (R Z4424 u32 32) u96 96),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u57 Z1239 57),Z6174,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2239,(R Z7617 u64 64),Z2239,Z2239⟩,(R u121 Z3040 121)⟩,⟨⟨(R u68 Z580 68),Z4656,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1442 u96 96),(R Z6518 u110 110),(R Z1442 u96 96),(R Z1442 u96 96)⟩,(R u47 Z2458 47),Z3355⟩,⟨⟨(R u65 Z849 65),Z5293,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,Z6906,Z1712,Z1712⟩,(R u120 Z2703 120),Z3635⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4142,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1104,Z5822,Z1104,Z1104⟩,⟨Z2052,(R Z7279 u110 110),Z2052,Z2052⟩,(R u121 Z2931 121)⟩,⟨⟨(R u68 Z365 68),(R (R Z4462 u32 32) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1305,Z6266,Z1305,Z1305⟩,⟨Z2274,Z7688,Z2274,Z2274⟩,Z3098⟩,⟨⟨Z645,(R (R (R Z4966 u32 32) u79 79) u96 96),Z645,Z645⟩,⟨Z1487,(R Z6652 u64 64),Z1487,Z1487⟩,(R Z2506 u110 110),Z3417⟩,⟨⟨Z911,Z5398,Z911,Z911⟩,⟨Z1789,Z6939,Z1789,Z1789⟩,(R u117 Z2738 117),Z3729⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4264 u32 32) u96 96),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1135,(R Z6030 u74 74),Z1135,Z1135⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7442,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u65 Z427 65),(R Z4522 u103 103),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1358,(R Z6348 u64 64),Z1358,Z1358⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z7740 u64 64),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,(R Z3179 u64 64)⟩,⟨⟨Z711,(R (R Z5005 u79 79) u103 103),Z711,Z711⟩,⟨(R u78 Z1543 78),(R Z6740 u74 74),(R u78 Z1543 78),(R u78 Z1543 78)⟩,Z2607,Z3495⟩,⟨⟨Z958,(R (R Z5591 u32 32) u96 96),Z958,Z958⟩,⟨(R u4 Z1836 4),(R Z7000 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2760 53),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3862,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1004 68),(R (R Z5631 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1919 u103 103),(R (R Z7117 u64 64) u74 74),(R Z1919 u103 103),(R Z1919 u103 103)⟩,(R u120 (R u117 Z2833 117) 120)⟩,⟨⟨(R Z250 u14 14),Z4368,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1181,(R Z6114 u74 74),Z1181,Z1181⟩,⟨(R u47 Z2207 47),Z7567,(R u47 Z2207 47),(R u47 Z2207 47)⟩,(R u57 Z3010 57)⟩,⟨⟨Z546,Z4612,Z546,Z546⟩,⟨Z1393,(R Z6445 u64 64),Z1393,Z1393⟩,(R u47 Z2414 47),(R u120 Z3295 120)⟩,⟨⟨(R (R Z781 u14 14) u32 32),(R (R Z5125 u32 32) u96 96),(R (R Z781 u14 14) u32 32),(R (R Z781 u14 14) u32 32)⟩,⟨(R Z1601 u96 96),Z6837,(R Z1601 u96 96),(R Z1601 u96 96)⟩,Z2670,Z3586⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z4070 u32 32) u79 79) u96 96),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1062 117),(R Z5724 u103 103),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1973,Z7209,Z1973,Z1973⟩,(R u120 Z2905 120)⟩,⟨⟨Z334,(R (R Z4436 u32 32) u96 96),Z334,Z334⟩,⟨(R u121 Z1268 121),Z6194,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2247,(R Z7651 u64 64),Z2247,Z2247⟩,(R Z3073 u64 64)⟩,⟨⟨(R u68 Z592 68),Z4702,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1446 u96 96),Z6544,(R Z1446 u96 96),(R Z1446 u96 96)⟩,Z2465,Z3373⟩,⟨⟨Z882,(R (R (R Z5341 u32 32) u96 96) u103 103),Z882,Z882⟩,⟨(R Z1738 u42 42),Z6910,(R Z1738 u42 42),(R Z1738 u42 42)⟩,(R u120 Z2709 120),Z3645⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4178,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1116,Z5962,Z1116,Z1116⟩,⟨Z2067,(R Z7342 u64 64),Z2067,Z2067⟩,(R u121 Z2935 121)⟩,⟨⟨(R u68 Z372 68),(R (R Z4467 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1316,Z6294,Z1316,Z1316⟩,⟨(R u106 Z2281 106),(R Z7696 u64 64),(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3102⟩,⟨⟨(R u78 Z686 78),(R (R (R Z4982 u32 32) u79 79) u96 96),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1498,(R Z6685 u64 64),Z1498,Z1498⟩,(R u121 (R u117 Z2544 117) 121),Z3424⟩,⟨⟨Z916,(R (R Z5435 u32 32) u96 96),Z916,Z916⟩,⟨(R Z1814 u103 103),Z6944,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u117 Z2742 117),Z3745⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4280,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1141,Z6042,Z1141,Z1141⟩,⟨(R u121 Z2125 121),Z7461,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2955 57)⟩,⟨⟨(R Z436 u74 74),(R Z4532 u103 103),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1367,Z6374,Z1367,Z1367⟩,⟨Z2356,(R Z7762 u64 64),Z2356,Z2356⟩,(R Z3205 u110 110)⟩,⟨⟨(R u47 Z715 47),(R Z5027 u79 79),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨Z1553,Z6780,Z1553,Z1553⟩,Z2613,Z3530⟩,⟨⟨Z967,(R (R (R Z5599 u32 32) u96 96) u103 103),Z967,Z967⟩,⟨(R u68 Z1851 68),(R Z7015 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u120 (R u117 Z2780 117) 120),Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3809,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z976 4),(R (R (R Z5607 u32 32) u96 96) u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1860 68),(R Z7030 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2785 117)⟩,⟨⟨(R u1 Z186 1),Z4306,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1158,Z6076,Z1158,Z1158⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z7482 u64 64),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,(R u121 Z2977 121)⟩,⟨⟨Z493,(R Z4546 u103 103),Z493,Z493⟩,⟨Z1375,(R Z6400 u64 64),Z1375,Z1375⟩,⟨(R u47 Z2403 47),(R (R Z7814 u64 64) u110 110),(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3211⟩,⟨⟨(R u47 Z720 47),(R Z5041 u79 79),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z1568,Z6787,Z1568,Z1568⟩,Z2646,Z3546⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1013 68),(R (R Z5641 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1937,Z7173,Z1937,Z1937⟩,(R u117 Z2847 117)⟩,⟨⟨(R u78 Z274 78),(R Z4380 u103 103),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u120 Z1212 120),(R Z6142 u74 74),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2224,Z7580,Z2224,Z2224⟩,(R u121 Z3027 121)⟩,⟨⟨(R u4 Z557 4),Z4628,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1419 u32 32),Z6470,(R Z1419 u32 32),(R Z1419 u32 32)⟩,(R u47 Z2419 47),(R Z3313 u96 96)⟩,⟨⟨(R u78 Z799 78),(R (R Z5222 u32 32) u96 96),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u1 Z1663 1),(R Z6886 u74 74),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2689 u56 56),Z3594⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4096 u79 79),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1087,Z5789,Z1087,Z1087⟩,⟨Z1984,Z7243,Z1984,Z1984⟩,(R u120 Z2910 120)⟩,⟨⟨(R u4 Z345 4),(R (R Z4446 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1277 121),Z6226,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2267,(R Z7669 u110 110),Z2267,Z2267⟩,Z3088⟩,⟨⟨(R Z621 u14 14),(R Z4914 u79 79),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1472,Z6578,Z1472,Z1472⟩,Z2498,Z3384⟩,⟨⟨Z892,(R (R Z5350 u32 32) u96 96),Z892,Z892⟩,⟨(R u106 Z1755 106),Z6917,(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u53 Z2723 53),Z3691⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4212 u103 103),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1125,Z5982,Z1125,Z1125⟩,⟨(R u120 Z2073 120),Z7423,(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u121 Z2940 121)⟩,⟨⟨Z384,Z4484,Z384,Z384⟩,⟨(R Z1337 u74 74),Z6314,(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨Z2295,Z7713,Z2295,Z2295⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R (R Z4988 u32 32) u79 79) u96 96),(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R u78 (R Z703 u74 74) 78) u110 110)⟩,⟨Z1509,Z6714,Z1509,Z1509⟩,Z2581,Z3469⟩,⟨⟨Z941,(R (R (R Z5510 u32 32) u96 96) u103 103),Z941,Z941⟩,⟨(R u4 Z1822 4),(R Z6981 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2748 117),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3835,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z984 4),(R (R Z5620 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1871,(R Z7038 u74 74),Z1871,Z1871⟩,(R u117 Z2789 117)⟩,⟨⟨(R u65 Z212 65),(R Z4326 u103 103),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1163,(R Z6097 u64 64),Z1163,Z1163⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u110 110),Z7492,(R (R u106 (R Z2187 u74 74) 106) u110 110),(R (R u106 (R Z2187 u74 74) 106) u110 110)⟩,(R u121 Z2981 121)⟩,⟨⟨Z517,Z4592,Z517,Z517⟩,⟨Z1381,Z6416,Z1381,Z1381⟩,⟨(R u47 Z2407 47),(R Z7836 u64 64),(R u47 Z2407 47),(R u47 Z2407 47)⟩,(R Z3258 u111 111)⟩,⟨⟨(R u47 Z724 47),(R (R Z5102 u32 32) u96 96),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨Z1572,Z6823,Z1572,Z1572⟩,Z2659,Z3564⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3879,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1027 53),(R Z5656 u103 103),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1954,Z7193,Z1954,Z1954⟩,(R u120 Z2896 120)⟩,⟨⟨Z302,Z4411,Z302,Z302⟩,⟨(R u120 Z1224 120),(R (R Z6166 u64 64) u74 74),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2236 u111 111),(R Z7596 u64 64),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u4 Z564 4),Z4648,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1435,Z6506,Z1435,Z1435⟩,Z2454,Z3351⟩,⟨⟨(R u65 Z840 65),(R (R Z5246 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),Z6901,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u120 Z2693 120),Z3620⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4126,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1098,Z5801,Z1098,Z1098⟩,⟨Z1996,(R Z7256 u64 64),Z1996,Z1996⟩,(R u57 Z2927 57)⟩,⟨⟨(R u4 Z352 4),(R (R Z4458 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1299,Z6242,Z1299,Z1299⟩,⟨(R u106 Z2271 106),(R Z7681 u64 64),(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3095⟩,⟨⟨(R u78 Z634 78),(R Z4945 u79 79),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1476,(R Z6638 u110 110),Z1476,Z1476⟩,(R (R Z2503 u110 110) u111 111),Z3412⟩,⟨⟨Z903,(R Z5368 u103 103),Z903,Z903⟩,⟨Z1777,Z6936,Z1777,Z1777⟩,(R u53 Z2732 53),Z3725⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4236,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1129,(R Z6014 u110 110),Z1129,Z1129⟩,⟨(R u57 Z2095 57),Z7437,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u1 Z396 1),Z4506,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1341,(R Z6334 u110 110),Z1341,Z1341⟩,⟨Z2339,(R Z7719 u110 110),Z2339,Z2339⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z708,(R Z4995 u79 79),Z708,Z708⟩,⟨(R u78 Z1532 78),(R Z6730 u64 64),(R u78 Z1532 78),(R u78 Z1532 78)⟩,Z2601,Z3475⟩,⟨⟨Z952,(R (R Z5520 u32 32) u96 96),Z952,Z952⟩,⟨(R u4 Z1831 4),Z6986,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2752 117),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3859,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z990 4),(R (R Z5626 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1907 117),(R (R Z7078 u74 74) u110 110),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2820 53)⟩,⟨⟨(R u65 Z219 65),Z4344,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1177,(R Z6102 u74 74),Z1177,Z1177⟩,⟨(R u47 Z2196 47),(R Z7521 u64 64),(R u47 Z2196 47),(R u47 Z2196 47)⟩,(R u57 Z3001 57)⟩,⟨⟨Z543,Z4600,Z543,Z543⟩,⟨Z1389,Z6430,Z1389,Z1389⟩,(R u47 Z2411 47),(R Z3263 u111 111)⟩,⟨⟨Z767,(R (R Z5119 u32 32) u96 96),Z767,Z767⟩,⟨Z1594,Z6832,Z1594,Z1594⟩,Z2665,Z3575⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3883,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1056 117),(R Z5719 u103 103),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1969,(R Z7198 u110 110),Z1969,Z1969⟩,(R u120 Z2902 120)⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R (R Z4426 u32 32) u96 96) u103 103),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u57 Z1242 57),Z6178,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2240 u111 111),(R (R Z7629 u64 64) u110 110),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u121 Z3041 121)⟩,⟨⟨(R u68 Z581 68),Z4676,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1443 u96 96),Z6526,(R Z1443 u96 96),(R Z1443 u96 96)⟩,(R u47 Z2459 47),Z3357⟩,⟨⟨(R u65 Z851 65),(R (R Z5327 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1734 u42 42),Z6907,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u120 Z2704 120),Z3637⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4146 u103 103),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1113,Z5842,Z1113,Z1113⟩,⟨(R Z2053 u56 56),(R Z7286 u64 64),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u68 Z366 68),(R (R Z4464 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1310,Z6270,Z1310,Z1310⟩,⟨Z2278,Z7691,Z2278,Z2278⟩,Z3099⟩,⟨⟨(R Z651 u79 79),(R Z4972 u79 79),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1495,(R Z6658 u110 110),Z1495,Z1495⟩,(R u57 (R u53 Z2512 53) 57),Z3418⟩,⟨⟨Z913,(R (R Z5418 u32 32) u96 96),Z913,Z913⟩,⟨Z1790,Z6940,Z1790,Z1790⟩,(R u117 Z2739 117),Z3730⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4266,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1136,Z6034,Z1136,Z1136⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7444,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u65 Z428 65),(R Z4524 u103 103),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1363,Z6350,Z1363,Z1363⟩,⟨(R Z2346 u110 110),(R Z7747 u64 64),(R Z2346 u110 110),(R Z2346 u110 110)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u47 Z712 47),(R (R Z5010 u79 79) u103 103),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨(R u78 Z1545 78),Z6749,(R u78 Z1545 78),(R u78 Z1545 78)⟩,Z2608,Z3498⟩,⟨⟨Z961,(R (R Z5592 u32 32) u96 96),Z961,Z961⟩,⟨(R u4 Z1837 4),(R Z7008 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2761 53),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3864,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1006 68),(R (R Z5632 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1924,(R (R Z7124 u74 74) u110 110),Z1924,Z1924⟩,(R u120 (R u117 Z2834 117) 120)⟩,⟨⟨(R Z253 u14 14),(R (R Z4370 u32 32) u96 96),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1182,(R Z6118 u74 74),Z1182,Z1182⟩,⟨Z2209,(R Z7574 u110 110),Z2209,Z2209⟩,(R u57 Z3012 57)⟩,⟨⟨(R u4 Z548 4),Z4620,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1394,(R Z6447 u64 64),Z1394,Z1394⟩,(R u47 Z2415 47),(R u120 Z3298 120)⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R (R Z5126 u32 32) u96 96),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z6847 u64 64),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,Z2674,Z3587⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z4072 u32 32) u79 79) u96 96),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1064 117),(R Z5725 u103 103),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1974 u110 110),(R Z7237 u64 64),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u120 Z2906 120)⟩,⟨⟨(R u4 Z335 4),(R (R Z4438 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1270 121),Z6206,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2248,(R Z7659 u64 64),Z2248,Z2248⟩,(R Z3074 u64 64)⟩,⟨⟨(R Z595 u74 74),Z4704,(R Z595 u74 74),(R Z595 u74 74)⟩,⟨Z1447,Z6546,Z1447,Z1447⟩,Z2467,Z3375⟩,⟨⟨Z885,(R (R Z5343 u32 32) u96 96),Z885,Z885⟩,⟨(R u106 Z1743 106),Z6912,(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u120 Z2710 120),Z3647⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4182,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1117,Z5966,Z1117,Z1117⟩,⟨(R u120 Z2068 120),(R Z7352 u64 64),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u68 Z373 68),(R (R Z4468 u32 32) u96 96),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1325,Z6298,Z1325,Z1325⟩,⟨(R u106 Z2282 106),(R Z7704 u64 64),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3103⟩,⟨⟨(R u78 Z692 78),(R (R (R Z4983 u32 32) u79 79) u96 96),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1499,(R Z6688 u64 64),Z1499,Z1499⟩,(R u121 (R u117 Z2550 117) 121),Z3425⟩,⟨⟨Z917,(R (R Z5436 u32 32) u96 96),Z917,Z917⟩,⟨Z1815,(R Z6945 u64 64),Z1815,Z1815⟩,(R u117 Z2743 117),Z3746⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4291,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1146,Z6046,Z1146,Z1146⟩,⟨(R u121 Z2126 121),Z7466,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2973 121)⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4534 u103 103),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1368,Z6378,Z1368,Z1368⟩,⟨Z2362,(R (R Z7765 u64 64) u110 110),Z2362,Z2362⟩,Z3206⟩,⟨⟨Z716,(R Z5029 u79 79),Z716,Z716⟩,⟨Z1564,Z6781,Z1564,Z1564⟩,Z2623,Z3531⟩,⟨⟨Z968,(R (R (R Z5600 u32 32) u96 96) u103 103),Z968,Z968⟩,⟨(R u68 Z1853 68),(R Z7018 u110 110),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u120 (R u117 Z2781 117) 120),Z3801⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21121 ok21121)
