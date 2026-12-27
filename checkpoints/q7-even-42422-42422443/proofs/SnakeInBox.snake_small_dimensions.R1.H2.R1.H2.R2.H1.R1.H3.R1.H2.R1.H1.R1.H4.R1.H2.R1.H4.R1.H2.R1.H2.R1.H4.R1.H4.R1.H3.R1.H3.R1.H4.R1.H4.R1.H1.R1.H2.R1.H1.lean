import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s31804 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 2056411) (lf 6936804522011184791584) (lf 90117)) (node (lf 87650737709102135901454371) (lf 1080966174210916410) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 16980091067) (lf 8043618185729653817398) (lf 16980091067) (lf 16980091067)) (node (lf 68725718605909) (lf 1044959918857977888) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 1138699) (lf 3277079) (lf 846777891189915704) (lf 1138699)) (node (lf 1400875) (lf 1035953267681312868) (lf 1400875) (lf 1400875)) (node (lf 125908377247941) (lf 9371873843126332932172) (lf 125908377247941) (lf 125908377247941)) (node (lf 65428391796839) (lf 1022439174357893188) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 5570207763) (lf 3457357) (lf 5570207763) (lf 5570207763)) (node (lf 16174686377) (lf 1026922980225876026) (lf 16174686377) (lf 16174686377)) (node (lf 129756131049668) (lf 1144030862041350228) (lf 129756131049668) (lf 129756131049668)) (node (lf 1859755) (lf 999876089399181324) (lf 1859755) (lf 1859755))) (node (node (lf 1270046982567772170) (lf 3473779) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 135802102669463) (lf 8486430109994477797420) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704738771141) (lf 846754801915494414) (lf 134704738771141) (lf 134704738771141)) (node (lf 2056437) (lf 7305793440084505690132) (lf 2056437) (lf 2056437)))) (node (node (node (lf 1204363) (lf 140203773386943) (lf 8560081973902582349860) (lf 1204363)) (node (lf 99517413499043) (lf 1135019265209892940) (lf 99517413499043) (lf 99517413499043)) (node (lf 140200551866527) (lf 9371927874227233570870) (lf 140200551866527) (lf 140200551866527)) (node (lf 14967070879) (lf 124805710479398) (lf 14967070879) (lf 14967070879))) (node (node (lf 42334217707533) (lf 3227941) (lf 972878680756518968) (lf 42334217707533)) (node (lf 33538393350157) (lf 138547391594616) (lf 33538393350157) (lf 33538393350157)) (node (lf 7896134315035445444742) (lf 8486529206778466173004) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8781695141208057757862) (lf 5903597691702104670220) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 10182981044251920580612) (lf 3408215) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12282388627) (lf 1026933975342153806) (lf 12282388627) (lf 12282388627)) (node (lf 122609439694991) (lf 1135026961187274842) (lf 122609439694991) (lf 122609439694991)) (node (lf 16980517101) (lf 747675608838094862) (lf 16980517101) (lf 16980517101))) (node (node (lf 120409073868947) (lf 3383707) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524279136309) (lf 7822239241346715402292) (lf 66524279136309) (lf 66524279136309)) (node (lf 65427317907527) (lf 1022418280415428628) (lf 65427317907527) (lf 65427317907527)) (node (lf 8389599349) (lf 720658409925640214) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 122887) (lf 3162371) (lf 792724799251415078) (lf 122887)) (node (lf 10847144912192706764806) (lf 1135020364721520718) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 4094107681) (lf 9371864826031473524794) (lf 4094107681) (lf 4094107681)) (node (lf 9371950412022486253726) (lf 882806690289319992) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 9961593089371192508422) (lf 3424565) (lf 8191327249606954909756) (lf 9961593089371192508422)) (node (lf 8707709976289488486564) (lf 1026915283644481580) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13490512069) (lf 963883578008715342) (lf 13490512069) (lf 13490512069)) (node (lf 108807751456828358694338600) (lf 7231799293808627335180) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 118208171548823) (lf 3244381) (lf 118208171548823) (lf 118208171548823)) (node (lf 103915996995749) (lf 1135026963469008986) (lf 103915996995749) (lf 103915996995749)) (node (lf 12396716465226540220432) (lf 1144040757646000230) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16175194343) (lf 693635711844433940) (lf 16175194343) (lf 16175194343))) (node (node (lf 103364831641740) (lf 139648581017726) (lf 103364831641740) (lf 103364831641740)) (node (lf 34638710399003) (lf 8412643138097551884340) (lf 34638710399003) (lf 34638710399003)) (node (lf 9076798002144061571270) (lf 1022421579084578838) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135041811574325428) (lf 7305757412386998288406) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 79791760605869320014184452) (lf 3260685) (lf 8191210149419573297200) (lf 79791760605869320014184452)) (node (lf 3288670245) (lf 1026938371845161046) (lf 3288670245) (lf 3288670245)) (node (lf 14161633475) (lf 9371927876426256826426) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 124807186874428) (lf 1876069) (lf 1876069))) (node (node (lf 2214731789) (lf 3359043) (lf 122052099670096) (lf 2214731789)) (node (lf 12819161231) (lf 837769596852715574) (lf 12819161231) (lf 12819161231)) (node (lf 13893198019) (lf 9298122900026426048596) (lf 13893198019) (lf 13893198019)) (node (lf 893003) (lf 7969786150348663422988) (lf 893003) (lf 893003))) (node (node (lf 3825475609) (lf 3457383) (lf 3825475609) (lf 3825475609)) (node (lf 31339772796951) (lf 7600869300864496861228) (lf 31339772796951) (lf 31339772796951)) (node (lf 14698569923) (lf 1022421578413490188) (lf 14698569923) (lf 14698569923)) (node (lf 132507192074417) (lf 7305703368091958116372) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 122608365592719) (lf 954862086109429812) (lf 122608365592719) (lf 122608365592719)) (node (lf 1548349) (lf 981883682867068980) (lf 1548349) (lf 1548349)) (node (lf 1794139) (lf 1022435873004388378) (lf 1794139) (lf 1794139)) (node (lf 16577781943) (lf 7969786158045244817434) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 548875) (lf 114852565098911132447113276) (lf 828750298540867616) (lf 548875)) (node (lf 12013854883) (lf 1144016568389681157) (lf 12013854883) (lf 12013854883)) (node (lf 16980091053) (lf 9371783759039157452854) (lf 16980091053) (lf 16980091053)) (node (lf 1567320846287667276) (lf 1022420480512458788) (lf 1567320846287667276) (lf 1567320846287667276))) (node (node (lf 1812062219) (lf 3244315) (lf 855785089639366712) (lf 1812062219)) (node (lf 1417387) (lf 1135032459483644004) (lf 1417387) (lf 1417387)) (node (lf 8412670172895966150788) (lf 8855392030659290234956) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731273252903) (lf 124807858061382) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 12013707411) (lf 3457359) (lf 12013707411) (lf 12013707411)) (node (lf 1080961228892078224) (lf 1135009371282964538) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1062962225558880396) (lf 9298140915524447191126) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9224444023323630321834) (lf 666610816350584846) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12550660251) (lf 3375481) (lf 12550660251) (lf 12550660251)) (node (lf 105015642742935) (lf 9371909854331165917228) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098997070630109380) (lf 124804099866638) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2056439) (lf 8191237155624174780436) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1597587) (lf 1148555359906676926) (lf 7231970443788607258660) (lf 1597587)) (node (lf 125905692598437) (lf 1144026464598868044) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325151) (lf 9371972910223507357750) (lf 17114325151) (lf 17114325151)) (node (lf 17114587343) (lf 846773493613166640) (lf 17114587343) (lf 17114587343))) (node (node (lf 9887797121270128132100) (lf 3162407) (lf 855787288662622268) (lf 9887797121270128132100)) (node (lf 90673421238057828838834188) (lf 139646433427463) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8486466157489704943750) (lf 8855473095452583051340) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500755045) (lf 6051198665889813790732) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 12147925139) (lf 3178841) (lf 12147925139) (lf 12147925139)) (node (lf 1482805) (lf 981901277603250260) (lf 1482805) (lf 1482805)) (node (lf 1071970524325265550) (lf 1035953266674679908) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 15906676941) (lf 8560081961807954444302) (lf 15906676941) (lf 15906676941))) (node (node (lf 12684894363) (lf 100066162417718) (lf 12684894363) (lf 12684894363)) (node (lf 3825639449) (lf 7527109350565335220276) (lf 3825639449) (lf 3825639449)) (node (lf 119311441748167) (lf 1022424877485293588) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389566565) (lf 747680006884605974) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1171591) (lf 3416479) (lf 8560118003799113007142) (lf 1171591)) (node (lf 15503532199) (lf 963886877416013908) (lf 15503532199) (lf 15503532199)) (node (lf 499745) (lf 7896161328929044070458) (lf 499745) (lf 499745)) (node (lf 14899937440) (lf 1022435875017654328) (lf 14899937440) (lf 14899937440))) (node (node (lf 10671497359) (lf 3424567) (lf 7305793463174249873470) (lf 10671497359)) (node (lf 8707709976289488437388) (lf 1144008873956327468) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15638012101) (lf 981897976518230094) (lf 15638012101) (lf 15638012101)) (node (lf 132506789404873) (lf 6493947545257412608012) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7895918115861830975622) (lf 3277151) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103916265447573) (lf 125354929750116) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839167571) (lf 9372081028500401651824) (lf 5839167571) (lf 5839167571)) (node (lf 17114718439) (lf 6789122476433113088020) (lf 17114718439) (lf 17114718439))) (node (node (lf 105014166282391) (lf 963864887183458348) (lf 105014166282391) (lf 105014166282391)) (node (lf 94905178124558541550600218) (lf 9371873829932193398836) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076798002144061472918) (lf 124804636835862) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147479) (lf 8191201127926667378710) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1646727) (lf 3244303) (lf 891809488611885104) (lf 1646727)) (node (lf 7046832169) (lf 117656670634070) (lf 7046832169) (lf 7046832169)) (node (lf 55531042021443) (lf 9371972912422530613306) (lf 55531042021443) (lf 55531042021443)) (node (lf 107598678076773038304280644) (lf 124807186972732) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 5436088337) (lf 3227973) (lf 1044957166320730204) (lf 5436088337)) (node (lf 1071953479747289230) (lf 981884784928833590) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 14698504331) (lf 8855464092651374805076) (lf 14698504331) (lf 14698504331)) (node (lf 1007659) (lf 7231952416195958210572) (lf 1007659) (lf 1007659))) (node (node (lf 10805780631) (lf 3260777) (lf 10805780631) (lf 10805780631)) (node (lf 31339772698647) (lf 8043600165833586163756) (lf 31339772698647) (lf 31339772698647)) (node (lf 51132995624981) (lf 1022435872064864268) (lf 51132995624981) (lf 51132995624981)) (node (lf 1085498367919587504) (lf 8191147083631627206676) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 8191210140627843104910) (lf 98965107179572) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 33539064504365) (lf 9371972909123995729972) (lf 33539064504365) (lf 33539064504365)) (node (lf 104576584825608357357961290) (lf 1022408385615937568) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8121131113) (lf 1044919782925271066) (lf 8121131113) (lf 8121131113))))) (node (node (node (node (lf 1138821) (lf 139105000063164) (lf 882793494069411872) (lf 1138821)) (node (lf 29140078370853) (lf 927853682350473292) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341883) (lf 927841586850152502) (lf 8523341883) (lf 8523341883)) (node (lf 69825364451407) (lf 124805576359972) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 13624254603) (lf 3244321) (lf 7969876246530466807864) (lf 13624254603)) (node (lf 1400995) (lf 1135033558995271782) (lf 1400995) (lf 1400995)) (node (lf 98530627489893313900199942) (lf 8855401037858544992332) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777095) (lf 15234465872) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14161207443) (lf 3260753) (lf 14161207443) (lf 14161207443)) (node (lf 3557187619) (lf 963882481047224396) (lf 3557187619) (lf 3557187619)) (node (lf 44535523106831) (lf 1135024762164019286) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584194605) (lf 7305586271203111387150) (lf 7584194605) (lf 7584194605))) (node (node (lf 12550627467) (lf 3473785) (lf 12550627467) (lf 12550627467)) (node (lf 9076653869361651925158) (lf 9371972904725949218860) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098995421161226388) (lf 1044959917650018318) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056419) (lf 999880487445692436) (lf 2056419) (lf 2056419)))) (node (node (node (lf 172037) (lf 1040509) (lf 7969876235535350530084) (lf 172037)) (node (lf 8412490009117514285188) (lf 981897977390645326) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228358177) (lf 9298239977124063477814) (lf 4228358177) (lf 4228358177)) (node (lf 140202699612375) (lf 124806381568048) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 13758472331) (lf 3326247) (lf 882808887232200764) (lf 13758472331)) (node (lf 103915728511141) (lf 1144052852273938439) (lf 103915728511141) (lf 103915728511141)) (node (lf 5973286983) (lf 9298239989218691383372) (lf 5973286983) (lf 5973286983)) (node (lf 66528037642341) (lf 666609716033650700) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14295670933) (lf 3293529) (lf 14295670933) (lf 14295670933)) (node (lf 31339638464533) (lf 1135023664934125652) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843434573) (lf 9298240002412830916708) (lf 62127843434573) (lf 62127843434573)) (node (lf 15906480301) (lf 8560117990604973473806) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805747853) (lf 116558836834388) (lf 10805747853) (lf 10805747853)) (node (lf 101717107974297) (lf 8043618184630142189620) (lf 101717107974297) (lf 101717107974297)) (node (lf 122610110881943) (lf 124804502618132) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852564533) (lf 792716003963699222) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 204807) (lf 3211529) (lf 855775194034716710) (lf 204807)) (node (lf 127005875298467) (lf 116557159006292) (lf 127005875298467) (lf 127005875298467)) (node (lf 401441) (lf 8412679170193105797178) (lf 401441) (lf 401441)) (node (lf 827491) (lf 1044959920468590648) (lf 827491) (lf 827491))) (node (node (lf 13892706443) (lf 3359035) (lf 972885277557784644) (lf 13892706443)) (node (lf 12819243175) (lf 927840489888661556) (lf 12819243175) (lf 12819243175)) (node (lf 5302231115) (lf 9298194954321929224270) (lf 5302231115) (lf 5302231115)) (node (lf 1080992019110461640) (lf 7231844329804901122060) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1253401) (lf 3375461) (lf 1253401) (lf 1253401)) (node (lf 103915996881045) (lf 1135033560538775654) (lf 103915996881045) (lf 103915996881045)) (node (lf 6107586579) (lf 1022398488668962828) (lf 6107586579) (lf 6107586579)) (node (lf 2089199) (lf 720657310414012436) (lf 2089199) (lf 2089199))) (node (node (lf 87421577519247) (lf 1144008871808172037) (lf 87421577519247) (lf 87421577519247)) (node (lf 105016045559963) (lf 954862085102796852) (lf 105016045559963) (lf 105016045559963)) (node (lf 12691760790363645214744) (lf 1022408385213284378) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 8523800631) (lf 8560172038198548529174) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1646725) (lf 3195157) (lf 999895880608383024) (lf 1646725)) (node (lf 12416524455) (lf 1144031962022789206) (lf 12416524455) (lf 12416524455)) (node (lf 97926681079912863791333380) (lf 9371981919621785370682) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307766132901) (lf 1022424880303865918) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 11879456911) (lf 3162439) (lf 11879456911) (lf 11879456911)) (node (lf 1450033) (lf 100066162311222) (lf 1450033) (lf 1450033)) (node (lf 44535388872717) (lf 8855473099850629562452) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941731) (lf 7305793435686459179020) (lf 1941731) (lf 1941731))) (node (node (lf 12416393365) (lf 3391851) (lf 12416393365) (lf 12416393365)) (node (lf 93696104730989123407855638) (lf 8855274919476792344620) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51132995510293) (lf 1022398488803180558) (lf 51132995510293) (lf 51132995510293)) (node (lf 958563) (lf 7969822183543728963604) (lf 958563) (lf 958563))) (node (node (lf 158331889188880) (lf 1144013270459334708) (lf 158331889188880) (lf 158331889188880)) (node (lf 8389107765) (lf 1080962874669400116) (lf 8389107765) (lf 8389107765)) (node (lf 122610245066907) (lf 846764697520144416) (lf 122610245066907) (lf 122610245066907)) (node (lf 66527500640313) (lf 7231862355198526914592) (lf 66527500640313) (lf 66527500640313))))) (node (node (node (node (lf 1138823) (lf 8523735103) (lf 87967104892960) (lf 1138823)) (node (lf 88253503491431971867082756) (lf 981896877879017548) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 105015911309471) (lf 9371900852629469298742) (lf 105015911309471) (lf 105015911309471)) (node (lf 1576329145188270158) (lf 846767996055027750) (lf 1576329145188270158) (lf 1576329145188270158))) (node (node (lf 11476885643) (lf 3424547) (lf 8191246182614638837816) (lf 11476885643)) (node (lf 12550758539) (lf 1144046255673950320) (lf 12550758539) (lf 12550758539)) (node (lf 118211393167559) (lf 8486484170782192386124) (lf 118211393167559) (lf 118211393167559)) (node (lf 128108608413863) (lf 1044959922616074328) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1220629) (lf 3473749) (lf 1220629) (lf 1220629)) (node (lf 12148170915) (lf 1135019266887614540) (lf 12148170915) (lf 12148170915)) (node (lf 100949364644900102929465414) (lf 1026940569861783642) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389501005) (lf 6493974567954688507918) (lf 8389501005) (lf 8389501005))) (node (node (lf 120407194820755) (lf 3416479) (lf 120407194820755) (lf 120407194820755)) (node (lf 9076653868811560468630) (lf 9372026947921477763116) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65427317923927) (lf 1022407285298987028) (lf 65427317923927) (lf 65427317923927)) (node (lf 1859763) (lf 6493974572352735019030) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1220741) (lf 8389599345) (lf 1044925280483409956) (lf 1220741)) (node (lf 1368103) (lf 1035941173053407310) (lf 1368103) (lf 1368103)) (node (lf 4228259873) (lf 9372080996614564446262) (lf 4228259873) (lf 4228259873)) (node (lf 140202699612319) (lf 846777893270290488) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 7527046280383705464964) (lf 3522861) (lf 891816086486958140) (lf 7527046280383705464964)) (node (lf 130304007577741) (lf 918828892587393068) (lf 130304007577741) (lf 130304007577741)) (node (lf 7047028805) (lf 9372081008709192351820) (lf 7047028805) (lf 7047028805)) (node (lf 66527500738601) (lf 8559955859918876213260) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10256777027746147745798) (lf 3440987) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 93091568025196665124454420) (lf 1135024764445753430) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 62127843418129) (lf 9372081021903331885156) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584211023) (lf 6493929535256949604372) (lf 7584211023) (lf 7584211023))) (node (node (lf 87971266199692) (lf 10604290168) (lf 87971266199692) (lf 87971266199692)) (node (lf 833265998702641304) (lf 9297996781644673400884) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 122609976631447) (lf 1022413882503069718) (lf 122609976631447) (lf 122609976631447)) (node (lf 16980549813) (lf 7305739397988488773654) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 598033) (lf 3326217) (lf 828759094633889840) (lf 598033)) (node (lf 2751782949) (lf 1144030862041055239) (lf 2751782949) (lf 2751782949)) (node (lf 13624713411) (lf 9371909862027747311674) (lf 13624713411) (lf 13624713411)) (node (lf 1876195) (lf 1022424880169648188) (lf 1876195) (lf 1876195))) (node (node (lf 1140973581) (lf 3506491) (lf 999906875724759108) (lf 1140973581)) (node (lf 16040583345) (lf 1080962877219536948) (lf 16040583345) (lf 16040583345)) (node (lf 13893214411) (lf 9372081009808703979598) (lf 13893214411) (lf 13893214411)) (node (lf 1080992019110232232) (lf 7231862344203410636812) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 5972893719) (lf 3506533) (lf 5972893719) (lf 5972893719)) (node (lf 9002839869819446395028) (lf 138549069316216) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916691) (lf 1022413881831981068) (lf 14295916691) (lf 14295916691)) (node (lf 7584161873) (lf 7231862348601457147924) (lf 7584161873) (lf 7584161873))) (node (node (lf 122608365592731) (lf 819754097153851444) (lf 122608365592731) (lf 122608365592731)) (node (lf 9224227824150620029082) (lf 8855401024664405458996) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564384921) (lf 1022420479841370138) (lf 14564384921) (lf 14564384921)) (node (lf 17114783975) (lf 7305631313796454940698) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1384601) (lf 3326229) (lf 7010609525898806263864) (lf 1384601)) (node (lf 15637749925) (lf 1135026961791287386) (lf 15637749925) (lf 15637749925)) (node (lf 125907840311491) (lf 1135009369001230394) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074085041039229092) (lf 1022425980218163268) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 792721505079378060) (lf 3293511) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 7583703085) (lf 927843788423544890) (lf 7583703085) (lf 7583703085)) (node (lf 100344827939109294114947140) (lf 1080980466855444564) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958115) (lf 891789698207891468) (lf 1958115) (lf 1958115))) (node (node (lf 14564139161) (lf 3482023) (lf 14564139161) (lf 14564139161)) (node (lf 105015777091735) (lf 7822338316140471222316) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762974726246480931749908) (lf 1022407284896333838) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 811059) (lf 846758099175309332) (lf 811059) (lf 811059))) (node (node (lf 1319065) (lf 1135007170716205110) (lf 1319065) (lf 1319065)) (node (lf 12685107381) (lf 9372080995515052818484) (lf 12685107381) (lf 12685107381)) (node (lf 1126021967331803290) (lf 1022425977802244128) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1007707) (lf 7010555469509138186272) (lf 1007707) (lf 1007707)))))) (node (node (node (node (node (lf 286725) (lf 2056379) (lf 7010591498306157215776) (lf 286725)) (node (lf 11208532131) (lf 102263507845178) (lf 11208532131) (lf 11208532131)) (node (lf 12685058221) (lf 8412553067204515938358) (lf 12685058221) (lf 12685058221)) (node (lf 68725718605901) (lf 1022408385884373028) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 1006739467) (lf 3293463) (lf 8191201146618365050936) (lf 1006739467)) (node (lf 3959791659) (lf 1080989263955099748) (lf 3959791659) (lf 3959791659)) (node (lf 7822338331541218279556) (lf 7896161338824648720460) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61029942616103) (lf 1044959921273897028) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1812127763) (lf 3490125) (lf 1812127763) (lf 1812127763)) (node (lf 16174686353) (lf 1035930179480633402) (lf 16174686353) (lf 16174686353)) (node (lf 112713499443340) (lf 9372081013107238862932) (lf 112713499443340) (lf 112713499443340)) (node (lf 2056395) (lf 5903624714399380570126) (lf 2056395) (lf 2056395))) (node (node (lf 1270064574753816586) (lf 3506547) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 105015642841255) (lf 9371873825534146887724) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311307415701) (lf 1022420479036063758) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007267) (lf 882786896194338836) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1335435) (lf 1148555360443678942) (lf 7231952429390097743908) (lf 1335435)) (node (lf 125905692565667) (lf 1144026463994478597) (lf 125905692565667) (lf 125905692565667)) (node (lf 12819292319) (lf 8855464076158700388406) (lf 12819292319) (lf 12819292319)) (node (lf 14967038159) (lf 1022435873809694758) (lf 14967038159) (lf 14967038159))) (node (node (lf 9887652990688889487364) (lf 3260709) (lf 999900278654992440) (lf 9887652990688889487364)) (node (lf 33538124849165) (lf 138546787581959) (lf 33538124849165) (lf 33538124849165)) (node (lf 8486430125394151096454) (lf 8855464088253328293964) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870067985174806694) (lf 6493893502061884063756) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 83418980840614172431630340) (lf 3424599) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12550824099) (lf 113260301844558) (lf 12550824099) (lf 12550824099)) (node (lf 122609439662223) (lf 1144034160576233562) (lf 122609439662223) (lf 122609439662223)) (node (lf 16175177933) (lf 792711605111881742) (lf 16175177933) (lf 16175177933))) (node (node (lf 8043618172539877081226) (lf 3408255) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 3825655833) (lf 819754096281436212) (lf 3825655833) (lf 3825655833)) (node (lf 52232641372183) (lf 846758100450377748) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121131109) (lf 8560009908611962896406) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 188423) (lf 3195139) (lf 8560081975002093977638) (lf 188423)) (node (lf 10847144912192639614982) (lf 1135020364855738446) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 499769) (lf 8043708259921224646714) (lf 499769) (lf 499769)) (node (lf 14967054497) (lf 1022425979412856888) (lf 14967054497) (lf 14967054497))) (node (node (lf 1216014781417381894) (lf 3473717) (lf 8560262131081817030716) (lf 1216014781417381894)) (node (lf 8707655931444491223180) (lf 1080958479173025836) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14564270279) (lf 9298122896727891165262) (lf 14564270279) (lf 14564270279)) (node (lf 108807751488355205487591464) (lf 675616915288408076) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 118209782145171) (lf 3342685) (lf 118209782145171) (lf 118209782145171)) (node (lf 103915996995733) (lf 1144034162723766362) (lf 103915996995733) (lf 103915996995733)) (node (lf 12396716465226540187664) (lf 9372081023002843512934) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 17114734831) (lf 8559982885914686996500) (lf 17114734831) (lf 17114734831))) (node (node (lf 88521357615255) (lf 139648581034110) (lf 88521357615255) (lf 88521357615255)) (node (lf 34638576115739) (lf 8486430114392524308532) (lf 34638576115739) (lf 34638576115739)) (node (lf 8191327264458147414166) (lf 1022424877619511318) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023543) (lf 846759198686937110) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1187975) (lf 3326221) (lf 882802289357127728) (lf 1187975)) (node (lf 3825541157) (lf 1035945570965700694) (lf 3825541157) (lf 3825541157)) (node (lf 8338874188302428700867) (lf 8855464078357723643962) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 59930430971973) (lf 972880880249536572) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 3288473613) (lf 3490115) (lf 127550328897616) (lf 3288473613)) (node (lf 16040386703) (lf 918834390145531958) (lf 16040386703) (lf 16040386703)) (node (lf 14698537163) (lf 981901275053113428) (lf 14698537163) (lf 14698537163)) (node (lf 892971) (lf 792710506405560332) (lf 892971) (lf 892971))) (node (node (lf 5972959257) (lf 3506535) (lf 5972959257) (lf 5972959257)) (node (lf 34638441930791) (lf 810742498980167724) (lf 34638441930791) (lf 34638441930791)) (node (lf 14698569875) (lf 1022424876948422668) (lf 14698569875) (lf 14698569875)) (node (lf 132507057856689) (lf 792714903646765076) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7010483411371519295630) (lf 1026919680013271092) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4094124085) (lf 9298140896832749518900) (lf 4094124085) (lf 4094124085)) (node (lf 52233044189267) (lf 124804905271322) (lf 52233044189267) (lf 52233044189267)) (node (lf 16577650871) (lf 792718202986954778) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 286739) (lf 139105000128748) (lf 8560118000500578123808) (lf 286739)) (node (lf 8338730055520019054755) (lf 1144016568860000314) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1135011022429913260) (lf 8412634131997808754742) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1826911) (lf 1022424878559035428) (lf 1826911) (lf 1826911))) (node (node (lf 9597722763) (lf 3277083) (lf 855785090444673080) (lf 9597722763)) (node (lf 11611234467) (lf 1144039658604183652) (lf 11611234467) (lf 11611234467)) (node (lf 8412670172896167501956) (lf 954875279242330188) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 108203214782563847118798918) (lf 1022439174492110918) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 14161191059) (lf 3178833) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 1144016570537721914) (lf 1466419) (lf 1466419)) (node (lf 129756131000460) (lf 9371972927815693402198) (lf 129756131000460) (lf 129756131000460)) (node (lf 1941613) (lf 8559955861018387841038) (lf 1941613) (lf 1941613))) (node (node (lf 14698143899) (lf 3408249) (lf 14698143899) (lf 14698143899)) (node (lf 135802505322647) (lf 981879284820557868) (lf 135802505322647) (lf 135802505322647)) (node (lf 972894631594852500) (lf 1022435872199081998) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2023651) (lf 8560181044298291658772) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1597603) (lf 9408965512754617893054) (lf 846766895268331556) (lf 1597603)) (node (lf 125906229469349) (lf 954876379626373198) (lf 125906229469349) (lf 125906229469349)) (node (lf 1144019321196298398) (lf 1035927977907241014) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 14966972575) (lf 1022420481317765168) (lf 14966972575) (lf 14966972575))) (node (node (lf 9887797121270329483268) (lf 3211559) (lf 7969849227131725791292) (lf 9887797121270329483268)) (node (lf 90673421238059478307602444) (lf 139647037456504) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1646665) (lf 1035940072535146572) (lf 1646665) (lf 1646665)) (node (lf 57731273498697) (lf 6493920523659648335884) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14295408787) (lf 3211609) (lf 14295408787) (lf 14295408787)) (node (lf 29140480991253) (lf 1026937273877037140) (lf 29140480991253) (lf 29140480991253)) (node (lf 1071978770998050958) (lf 9298194966416557129828) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 15906676909) (lf 6936804512115580141582) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403094669) (lf 102265185673274) (lf 10403094669) (lf 10403094669)) (node (lf 8120639541) (lf 7600896326860307644468) (lf 8120639541) (lf 8120639541)) (node (lf 119311441748119) (lf 1022425976996937748) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566549) (lf 6789194535126662774806) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1237127) (lf 3514795) (lf 7010609516003201613862) (lf 1237127)) (node (lf 127005875314855) (lf 963886877550231636) (lf 127005875314855) (lf 127005875314855)) (node (lf 3825606689) (lf 8855392020763685584954) (lf 3825606689) (lf 3825606689)) (node (lf 1818784) (lf 101161714286648) (lf 1818784) (lf 1818784))) (node (node (lf 13892722831) (lf 3178809) (lf 891820483728162884) (lf 13892722831)) (node (lf 11879669927) (lf 819754098831573044) (lf 11879669927) (lf 11879669927)) (node (lf 15638143177) (lf 9298140911126400680014) (lf 15638143177) (lf 15638143177)) (node (lf 132506789404841) (lf 693631313797922828) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7896026202252887867526) (lf 3318163) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101716973625493) (lf 1135032461027147876) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107603027) (lf 1144052852273938552) (lf 6107603027) (lf 6107603027)) (node (lf 16040911055) (lf 6936696429023057936404) (lf 16040911055) (lf 16040911055))) (node (node (lf 122606352326807) (lf 1080958477629521964) (lf 122606352326807) (lf 122606352326807)) (node (lf 94905178115550791936065562) (lf 8043735278220454035508) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9076798001593970114710) (lf 1044959918186889238) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147447) (lf 855766397941694486) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1187973) (lf 3260687) (lf 8560181059691454447664) (lf 1187973)) (node (lf 7046897705) (lf 117656804851798) (lf 7046897705) (lf 7046897705)) (node (lf 55531042054213) (lf 8855473085556978401338) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678076773038304280612) (lf 999902478013808700) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 5436219409) (lf 3260741) (lf 5436219409) (lf 5436219409)) (node (lf 1071961176731369614) (lf 1026920781202620470) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 8043708269824413548682) (lf 1026937271326900308) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 614443) (lf 828739302619283468) (lf 614443) (lf 614443))) (node (node (lf 12416393367) (lf 3309929) (lf 12416393367) (lf 12416393367)) (node (lf 34638307581975) (lf 9371765739143089799212) (lf 34638307581975) (lf 34638307581975)) (node (lf 51133264076869) (lf 124803965747212) (lf 51133264076869) (lf 51133264076869)) (node (lf 132507124990128) (lf 8560081965106489327636) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 8191210140627843072142) (lf 1144013269854748677) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 68723570860085) (lf 1035926878395613236) (lf 68723570860085) (lf 68723570860085)) (node (lf 104576584825608357357895706) (lf 1022413883174158368) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8121032793) (lf 6789140497428692369440) (lf 8121032793) (lf 8121032793))))) (node (node (node (node (lf 1204357) (lf 1139548161054703804) (lf 8560172043696106668064) (lf 1204357)) (node (lf 55528357437477) (lf 927853682484691020) (lf 55528357437477) (lf 55528357437477)) (node (lf 8523341879) (lf 9298086854736732602422) (lf 8523341879) (lf 8523341879)) (node (lf 69825364418639) (lf 1044959919126413348) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 10403045515) (lf 3277089) (lf 882806688208945208) (lf 10403045515)) (node (lf 1532075) (lf 1144040758115811430) (lf 1532075) (lf 1532075)) (node (lf 98531217785703672605851654) (lf 963882478497087564) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777063) (lf 124809468690512) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 12013756563) (lf 3342673) (lf 12013756563) (lf 12013756563)) (node (lf 3959873587) (lf 981896879556739148) (lf 3959873587) (lf 3959873587)) (node (lf 61029271347279) (lf 1144031961552978006) (lf 61029271347279) (lf 61029271347279)) (node (lf 8389501029) (lf 675618014800035854) (lf 8389501029) (lf 8389501029))) (node (node (lf 14698111115) (lf 3187075) (lf 14698111115) (lf 14698111115)) (node (lf 9076653869361651925142) (lf 8855473077860397006892) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098997070629994644) (lf 1022399588717477908) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 2056403) (lf 6493947550754970746902) (lf 2056403) (lf 2056403)))) (node (node (node (lf 303109) (lf 8523817073) (lf 882795693092667428) (lf 303109)) (node (lf 8412526037914533249156) (lf 981897977524863054) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228325425) (lf 9372026953419035902006) (lf 4228325425) (lf 4228325425)) (node (lf 122610245099679) (lf 1044959919931719728) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 11611021453) (lf 3375405) (lf 8191237177614407335996) (lf 11611021453)) (node (lf 97318390243469) (lf 1144052852877934716) (lf 97318390243469) (lf 97318390243469)) (node (lf 7047028807) (lf 9372026965513663807564) (lf 7047028807) (lf 7047028807)) (node (lf 62129454227529) (lf 7969660049559096819724) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 7822230218758660702340) (lf 3342681) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 33538661720085) (lf 1144030864188883028) (lf 33538661720085) (lf 33538661720085)) (node (lf 44535523155985) (lf 9372026978707803340900) (lf 44535523155985) (lf 44535523155985)) (node (lf 9298240007367613317292) (lf 7010609502809062080526) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12684894357) (lf 117658348478550) (lf 12684894357) (lf 12684894357)) (node (lf 833265998702641304) (lf 8412553066105004310580) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 135804250415303) (lf 1022401787874983958) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852433461) (lf 8560081966206000955414) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 204805) (lf 3227913) (lf 6936804530807277813808) (lf 204805)) (node (lf 15503646887) (lf 116557293224020) (lf 15503646887) (lf 15503646887)) (node (lf 4765294659) (lf 8855401027962940342330) (lf 4765294659) (lf 4765294659)) (node (lf 843875) (lf 855787289937690684) (lf 843875) (lf 843875))) (node (node (lf 13892837519) (lf 3391803) (lf 999906875724660804) (lf 13892837519)) (node (lf 11879637135) (lf 954862087652933684) (lf 11879637135) (lf 11879637135)) (node (lf 6107537483) (lf 9372026966613175435342) (lf 6107537483) (lf 6107537483)) (node (lf 1080992019110461608) (lf 720652911562194956) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1677910037) (lf 3391845) (lf 1677910037) (lf 1677910037)) (node (lf 6936804533563976614036) (lf 131951999516784) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430150867) (lf 1022399588180606988) (lf 14430150867) (lf 14430150867)) (node (lf 1958095) (lf 8560009907512451268628) (lf 1958095) (lf 1958095))) (node (node (lf 105014032031895) (lf 1144008872278605868) (lf 105014032031895) (lf 105014032031895)) (node (lf 105015911276699) (lf 9298113875234985246772) (lf 105015911276699) (lf 105015911276699)) (node (lf 12691900403601495359512) (lf 1022413882771505178) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 7986798679) (lf 8560181045397803286550) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1253521) (lf 3227925) (lf 1044931877553176624) (lf 1253521)) (node (lf 15637749927) (lf 1026940570734198874) (lf 15637749927) (lf 15637749927)) (node (lf 97926681115941660810297348) (lf 1080966173204283450) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 134705812644005) (lf 124807321092158) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 10805715085) (lf 3211591) (lf 10805715085) (lf 10805715085)) (node (lf 3288703017) (lf 1135007172259708982) (lf 3288703017) (lf 3288703017)) (node (lf 59929625501773) (lf 1035944470581657684) (lf 59929625501773) (lf 59929625501773)) (node (lf 2056429) (lf 882782498147827724) (lf 2056429) (lf 2056429))) (node (node (lf 14563877013) (lf 3441003) (lf 14563877013) (lf 14563877013)) (node (lf 105015777091763) (lf 837764096744439852) (lf 105015777091763) (lf 105015777091763)) (node (lf 102762974726248130400632900) (lf 1022399588314824718) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 974947) (lf 828743701471100948) (lf 974947) (lf 974947))) (node (node (lf 10805829777) (lf 918834388602028086) (lf 10805829777) (lf 10805829777)) (node (lf 8389107757) (lf 9372026952319524274228) (lf 8389107757) (lf 8389107757)) (node (lf 122610245001371) (lf 1022420480244023328) (lf 122610245001371) (lf 122610245001371)) (node (lf 113643491687329514818043960) (lf 747685504442744864) (lf 113643491687329514818043960) (lf 113643491687329514818043960))))) (node (node (node (node (lf 1204359) (lf 8523604031) (lf 1044923081460154400) (lf 1204359)) (node (lf 88255274414891845003001860) (lf 1035940073541779532) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140200551866551) (lf 963870383869182006) (lf 140200551866551) (lf 140200551866551)) (node (lf 14967070935) (lf 1022420480646676518) (lf 14967070935) (lf 14967070935))) (node (node (lf 13624369291) (lf 3457315) (lf 8560181064089500958776) (lf 13624369291)) (node (lf 1417261) (lf 1144046255204073479) (lf 1417261) (lf 1417261)) (node (lf 127008023060679) (lf 8855419052257054507084) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407143297191) (lf 127558583386204) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 46732801122323) (lf 3490133) (lf 46732801122323) (lf 46732801122323)) (node (lf 12148170899) (lf 1144026466142371916) (lf 12148170899) (lf 12148170899)) (node (lf 100949364644899552838074382) (lf 9371972930014716657754) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389500973) (lf 6789122473134578204686) (lf 8389500973) (lf 8389500973))) (node (node (lf 102815008776331) (lf 3441021) (lf 102815008776331) (lf 102815008776331)) (node (lf 1515577) (lf 1135001672419835948) (lf 1515577) (lf 1515577)) (node (lf 52232775720983) (lf 1022408384810631188) (lf 52232775720983) (lf 52232775720983)) (node (lf 1728691) (lf 6789122477532624715798) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1351813) (lf 1024121) (lf 999889283538714660) (lf 1351813)) (node (lf 10846928731713944436742) (lf 1080977169192976462) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 516145) (lf 8043699252721969889338) (lf 516145) (lf 516145)) (node (lf 140202699579599) (lf 855785090914435128) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 1171471) (lf 3309873) (lf 8191246184813662093372) (lf 1171471)) (node (lf 103915460010125) (lf 927836091842150444) (lf 103915460010125) (lf 103915460010125)) (node (lf 5973352521) (lf 8486457150283939741774) (lf 5973352521) (lf 5973352521)) (node (lf 66528037642313) (lf 5903633720499123699724) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 84023517546404981246148614) (lf 3473755) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103916265447603) (lf 1026940572411920474) (lf 103916265447603) (lf 103916265447603)) (node (lf 12396716465226540220488) (lf 9298240003512342544486) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 8523735143) (lf 6789077440436839301140) (lf 8523735143) (lf 8523735143))) (node (node (lf 103364831690900) (lf 10604306552) (lf 103364831690900) (lf 103364831690900)) (node (lf 101717040758936) (lf 9371783757939645825076) (lf 101717040758936) (lf 101717040758936)) (node (lf 118211661586583) (lf 1022418280549646358) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443547861) (lf 828744800177422358) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 335897) (lf 3178765) (lf 8191183127821809025072) (lf 335897)) (node (lf 3288670247) (lf 1144030862645379156) (lf 3288670247) (lf 3288670247)) (node (lf 14161584323) (lf 8412697184591615311930) (lf 14161584323) (lf 14161584323)) (node (lf 1892579) (lf 891816086956720188) (lf 1892579) (lf 1892579))) (node (node (lf 2214731791) (lf 3522875) (lf 108857825820742) (lf 2214731791)) (node (lf 16040468623) (lf 98966650683444) (lf 16040468623) (lf 16040468623)) (node (lf 13758980291) (lf 8412679184486756958292) (lf 13758980291) (lf 13758980291)) (node (lf 1080992018976014504) (lf 738667310877016076) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 2214797333) (lf 3539301) (lf 2214797333) (lf 2214797333)) (node (lf 9002857884217955877012) (lf 139648580960376) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14698602707) (lf 1022418279878557708) (lf 14698602707) (lf 14698602707)) (node (lf 7584161841) (lf 738671708118220820) (lf 7584161841) (lf 7584161841))) (node (node (lf 105014031999119) (lf 819754097288069172) (lf 105014031999119) (lf 105014031999119)) (node (lf 9224227824150619963546) (lf 963869284357554228) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14564368585) (lf 1022424877887946778) (lf 14564368585) (lf 14564368585)) (node (lf 17114783959) (lf 6494001596149522546714) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1646745) (lf 3162391) (lf 7305757431078695960632) (lf 1646745)) (node (lf 12416589993) (lf 1135026961925505114) (lf 12416589993) (lf 12416589993)) (node (lf 125908377182403) (lf 1144016568390189114) (lf 125908377182403) (lf 125908377182403)) (node (lf 8707908163813707907236) (lf 124807723745348) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1204243) (lf 3342663) (lf 1204243) (lf 1204243)) (node (lf 11216124826914660876304) (lf 954865386187817018) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 100344827939107644646129676) (lf 9298239993616737894484) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1958091) (lf 972854491232206860) (lf 1958091) (lf 1958091))) (node (node (lf 1269787) (lf 3359091) (lf 1269787) (lf 1269787)) (node (lf 135802505339063) (lf 918828890037256236) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311307530437) (lf 1022408384407977998) (lf 119311307530437) (lf 119311307530437)) (node (lf 679987) (lf 7969840197942238478356) (lf 679987) (lf 679987))) (node (node (lf 1319057) (lf 1144014369836744758) (lf 1319057) (lf 1319057)) (node (lf 139100906021045) (lf 7527109351664846848054) (lf 139100906021045) (lf 139100906021045)) (node (lf 1126020317460381850) (lf 124805307826208) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1007675) (lf 792721500716531744) (lf 1007675) (lf 1007675)))))) (node (node (node (node (node (lf 155655) (lf 2072701) (lf 7305739403486046912544) (lf 155655)) (node (lf 11476967587) (lf 102263642062906) (lf 11476967587) (lf 11476967587)) (node (lf 139100905971885) (lf 8855274924974350483510) (lf 139100905971885) (lf 139100905971885)) (node (lf 68725718556749) (lf 1022418281489170468) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 1812045835) (lf 3326231) (lf 8560136028093227171896) (lf 1812045835)) (node (lf 3959775267) (lf 125353252028516) (lf 3959775267) (lf 3959775267)) (node (lf 8412634141899923931268) (lf 8412670172889455689804) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 65427989127239) (lf 124807857963078) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 10134659219) (lf 3408207) (lf 10134659219) (lf 10134659219)) (node (lf 132503030833321) (lf 1080966175754420282) (lf 132503030833321) (lf 132503030833321)) (node (lf 1062962225558880396) (lf 8412697199984778100822) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056363) (lf 6493920524759159963662) (lf 2056363) (lf 2056363))) (node (node (lf 10671579283) (lf 3539315) (lf 10671579283) (lf 10671579283)) (node (lf 105015642841239) (lf 9371900847131911159852) (lf 105015642841239) (lf 105015642841239)) (node (lf 134704738771093) (lf 1022424877082640398) (lf 134704738771093) (lf 134704738771093)) (node (lf 2007251) (lf 7969876226739257507860) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1597579) (lf 1148555360443678910) (lf 828752496758816804) (lf 1597579)) (node (lf 125906229436579) (lf 1144026464464650316) (lf 125906229436579) (lf 125906229436579)) (node (lf 17114325175) (lf 1026920778652483638) (lf 17114325175) (lf 17114325175)) (node (lf 17114587351) (lf 1044959919260631078) (lf 17114587351) (lf 17114587351))) (node (node (lf 9887797105876965343236) (lf 3309861) (lf 1044936275599786040) (lf 9887797105876965343236)) (node (lf 90671650296583557193433100) (lf 138547525812344) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8486466154191170060422) (lf 1026932873280389196) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908841) (lf 639588118269378572) (lf 1908841) (lf 1908841))) (node (node (lf 10182981059645083369476) (lf 3473751) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12550824083) (lf 1135020366399242318) (lf 12550824083) (lf 12550824083)) (node (lf 1071978770998051014) (lf 9372081016405773746266) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175177901) (lf 7969786151448175050766) (lf 16175177901) (lf 16175177901))) (node (node (lf 10805797013) (lf 3473791) (lf 10805797013) (lf 10805797013)) (node (lf 8120639543) (lf 9297978767246163886132) (lf 8120639543) (lf 8120639543)) (node (lf 103367511432038939215151174) (lf 1022420479438716948) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121131093) (lf 8560027923010472411158) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 319495) (lf 3227907) (lf 6936804525309719674918) (lf 319495)) (node (lf 100616656707747) (lf 1144027563976278094) (lf 100616656707747) (lf 100616656707747)) (node (lf 4094042145) (lf 8412643141396086767674) (lf 4094042145) (lf 4094042145)) (node (lf 1818840) (lf 101161714188344) (lf 1818840) (lf 1818840))) (node (node (lf 1216014781350232070) (lf 3522869) (lf 999902477678247996) (lf 1216014781350232070)) (node (lf 8707709976289488486540) (lf 94568604172332) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15638012103) (lf 8412697195586731589710) (lf 15638012103) (lf 15638012103)) (node (lf 132506789404901) (lf 675616916093714444) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 118209782210711) (lf 3162463) (lf 118209782210711) (lf 118209782210711)) (node (lf 99517816152213) (lf 1035953269224816740) (lf 99517816152213) (lf 99517816152213)) (node (lf 12396716465226405969936) (lf 1135039055815180400) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16175194319) (lf 6051252713483388846100) (lf 16175194319) (lf 16175194319))) (node (node (lf 88521357615247) (lf 837764097616855084) (lf 88521357615247) (lf 88521357615247)) (node (lf 94905178124558541550665770) (lf 927840487338524724) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9076798002144061571222) (lf 1022425977131155478) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523817079) (lf 7969840199041750106134) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1253511) (lf 3162383) (lf 882802290162434096) (lf 1253511)) (node (lf 7046766629) (lf 1080981567239487574) (lf 7046766629) (lf 7046766629)) (node (lf 1613893) (lf 1026922977675739194) (lf 1613893) (lf 1613893)) (node (lf 59930430971941) (lf 1022435875286089788) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 5435957261) (lf 3178821) (lf 1044957166320730192) (lf 5435957261)) (node (lf 855780697633505422) (lf 927841589400289334) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 13893197963) (lf 9371927890719907987540) (lf 13893197963) (lf 13893197963)) (node (lf 811083) (lf 8560081960708442816524) (lf 811083) (lf 811083))) (node (node (lf 5973155865) (lf 3178857) (lf 5973155865) (lf 5973155865)) (node (lf 34638441930775) (lf 9297969755648862617644) (lf 34638441930775) (lf 34638441930775)) (node (lf 8043744303020015894674) (lf 1022425976460066828) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507124990184) (lf 7969786154746709934100) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 8191075032088930599054) (lf 1080962875676033076) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4094124077) (lf 9371927873127721943092) (lf 4094124077) (lf 4094124077)) (node (lf 52233044189211) (lf 1044959918455324698) (lf 52233044189211) (lf 52233044189211)) (node (lf 66528440295513) (lf 8560081968405024210970) (lf 66528440295513) (lf 66528440295513))))) (node (node (node (node (lf 548883) (lf 1139548161054703804) (lf 855771895499833376) (lf 548883)) (node (lf 1351717) (lf 1144016568389681159) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 918834387595395126) (lf 1564735) (lf 1564735)) (node (lf 52232909938767) (lf 1022425978070679588) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 10403029131) (lf 3178785) (lf 8191210153817619808312) (lf 10403029131)) (node (lf 12550774955) (lf 1144039658738401380) (lf 12550774955) (lf 12550774955)) (node (lf 1630279) (lf 9298113888429124780108) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798886) (lf 1044959921408114758) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10403111059) (lf 3211601) (lf 10403111059) (lf 10403111059)) (node (lf 3691421747) (lf 927853684028194892) (lf 3691421747) (lf 3691421747)) (node (lf 1695823) (lf 9298239994716249522262) (lf 1695823) (lf 1695823)) (node (lf 7584194661) (lf 5903633721598635327502) (lf 7584194661) (lf 7584194661))) (node (node (lf 12550627475) (lf 3424633) (lf 12550627475) (lf 12550627475)) (node (lf 135801968320663) (lf 9371927868729675431980) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098997070630109332) (lf 124804099964942) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2023635) (lf 81370035126292) (lf 2023635) (lf 2023635)))) (node (node (node (lf 7158066364012550996100) (lf 8523849849) (lf 846766896073637924) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 963883578881130574) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228358201) (lf 9298194941127789690934) (lf 4228358201) (lf 4228358201)) (node (lf 17114587295) (lf 1022424879364341808) (lf 17114587295) (lf 17114587295))) (node (node (lf 9731940491) (lf 3227943) (lf 855787289467928636) (lf 9731940491)) (node (lf 97318390292645) (lf 1144052852273938437) (lf 97318390292645) (lf 97318390292645)) (node (lf 4899528773) (lf 9371981929517390020684) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642343) (lf 6936642381429482881036) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 12147957909) (lf 3227993) (lf 12147957909) (lf 12147957909)) (node (lf 33538930286629) (lf 1035944473131794516) (lf 33538930286629) (lf 33538930286629)) (node (lf 1071978770998018190) (lf 9371981942711529554020) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980484301) (lf 7010591488410552565774) (lf 16980484301) (lf 16980484301))) (node (node (lf 12684845205) (lf 112160790339660) (lf 12684845205) (lf 12684845205)) (node (lf 94300641405253634983526424) (lf 7822257255745224917044) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 122610110881991) (lf 124804502519828) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389566517) (lf 792716003158392854) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1368199) (lf 3383707) (lf 846767995585265702) (lf 1368199)) (node (lf 12282290339) (lf 981901275925528660) (lf 12282290339) (lf 12282290339)) (node (lf 466993) (lf 9371900854828492554298) (lf 466993) (lf 466993)) (node (lf 14899937440) (lf 124806918537272) (lf 14899937440) (lf 14899937440))) (node (node (lf 10671480971) (lf 3277113) (lf 891820484533469252) (lf 10671480971)) (node (lf 12819243179) (lf 837768497341087796) (lf 12819243179) (lf 12819243179)) (node (lf 1044953874296258756) (lf 9298185947122674466894) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 132506789388489) (lf 6493974566855176880140) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7896026205551489900678) (lf 3342687) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 134702591025317) (lf 1144039660281905252) (lf 134702591025317) (lf 134702591025317)) (node (lf 6107619411) (lf 138001326563388) (lf 6107619411) (lf 6107619411)) (node (lf 1958119) (lf 7010483405318030360596) (lf 1958119) (lf 1958119))) (node (node (lf 105014166282383) (lf 94566926450732) (lf 105014166282383) (lf 105014166282383)) (node (lf 94905178124557991190806554) (lf 8412670159695316156468) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1777753) (lf 1022405086678351898) (lf 1777753) (lf 1777753)) (node (lf 8523800679) (lf 882787995705966614) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1253509) (lf 3326223) (lf 972874282441506864) (lf 1253509)) (node (lf 11342766245) (lf 1135024762768031830) (lf 11342766245) (lf 11342766245)) (node (lf 55531042086981) (lf 1035930176930496570) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076771388835266596) (lf 1044938474623098940) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 9731956877) (lf 3293509) (lf 9731956877) (lf 9731956877)) (node (lf 1071961176731336846) (lf 1035927980457377846) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1679437) (lf 9298185950421209350228) (lf 1679437) (lf 1679437)) (node (lf 109412288176133264657432618) (lf 828739303424589836) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14563877015) (lf 3342697) (lf 14563877015) (lf 14563877015)) (node (lf 65425170161703) (lf 7896044227642150830124) (lf 65425170161703) (lf 65425170161703)) (node (lf 51133264076821) (lf 1022439170599796748) (lf 51133264076821) (lf 51133264076821)) (node (lf 132507124957360) (lf 7231952420594004721684) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 8191210140077751713934) (lf 1144013270325116980) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 68723570860077) (lf 9298194940028278063156) (lf 68723570860077) (lf 68723570860077)) (node (lf 104576584816600607743361050) (lf 828750299010629664) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8121032761) (lf 6936714450018637217824) (lf 8121032761) (lf 8121032761))))) (node (node (node (node (lf 1335429) (lf 2089087) (lf 891800692518862880) (lf 1335429)) (node (lf 55528894308389) (lf 963882479369502796) (lf 55528894308389) (lf 55528894308389)) (node (lf 69823216705591) (lf 9371873831031705026614) (lf 69823216705591) (lf 69823216705591)) (node (lf 1576312102422495310) (lf 1022413883576811558) (lf 1576312102422495310) (lf 1576312102422495310))) (node (node (lf 11476787339) (lf 3326241) (lf 8560172056890246201400) (lf 11476787339)) (node (lf 1400971) (lf 1135039056553410672) (lf 1400971) (lf 1400971)) (node (lf 98531217821732469624815622) (lf 9371909871923351961676) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805324288199) (lf 127558583386192) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 14161240211) (lf 3375445) (lf 14161240211) (lf 14161240211)) (node (lf 12282405043) (lf 1026932875830526028) (lf 12282405043) (lf 12282405043)) (node (lf 52232238784527) (lf 9372081014206750490710) (lf 52232238784527) (lf 52232238784527)) (node (lf 7315693645) (lf 8559964868217642598414) (lf 7315693645) (lf 7315693645))) (node (node (lf 14698373275) (lf 3219847) (lf 14698373275) (lf 14698373275)) (node (lf 9076626847213796245654) (lf 9371981911925203976236) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1761367) (lf 1022401787740766228) (lf 1761367) (lf 1761367)) (node (lf 2056371) (lf 6051252714582900473878) (lf 2056371) (lf 2056371)))) (node (node (node (lf 565253) (lf 1040505) (lf 8191237164420267802660) (lf 565253)) (node (lf 8412526040113556504708) (lf 1026933973664432206) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228325409) (lf 1135007169977974838) (lf 4228325409) (lf 4228325409)) (node (lf 140202699612367) (lf 846777891659677752) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 13758505101) (lf 3440941) (lf 891816085681651772) (lf 13758505101)) (node (lf 130304007577765) (lf 819749700785061932) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436416069) (lf 1135019264605880396) (lf 5436416069) (lf 5436416069)) (node (lf 62129454227497) (lf 666609716838957068) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1237015) (lf 3359067) (lf 1237015) (lf 1237015)) (node (lf 93091568025198314593337380) (lf 1026938373388664918) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62127843434513) (lf 1135032458745413732) (lf 62127843434513) (lf 62127843434513)) (node (lf 1957999) (lf 1044913185855504398) (lf 1957999) (lf 1957999))) (node (node (lf 12684894349) (lf 119857371734106) (lf 12684894349) (lf 12684894349)) (node (lf 101717040857256) (lf 8855274923874838855732) (lf 101717040857256) (lf 101717040857256)) (node (lf 119311441649815) (lf 1022405086409916438) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980549861) (lf 6936804516513626652694) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 204817) (lf 3260681) (lf 7010591507102250238000) (lf 204817)) (node (lf 8486322021408760414342) (lf 1144030862041055237) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97322144410151951708749891) (lf 963872582892437562) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 811075) (lf 1022421581634715708) (lf 811075) (lf 811075))) (node (node (lf 7600770206283894702214) (lf 3440955) (lf 1044942872669454404) (lf 7600770206283894702214)) (node (lf 16040468647) (lf 963869286907691060) (lf 16040468647) (lf 16040468647)) (node (lf 6107553867) (lf 1135020364117508174) (lf 6107553867) (lf 6107553867)) (node (lf 8855486620552901755048) (lf 720652912367501324) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 2214797335) (lf 3424613) (lf 2214797335) (lf 2214797335)) (node (lf 9002857885867424759972) (lf 1135039058096914544) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698586323) (lf 1022401787203895308) (lf 14698586323) (lf 14698586323)) (node (lf 1974385) (lf 6789140490831622602772) (lf 1974385) (lf 1974385))) (node (node (lf 122606218076311) (lf 1144008871808172039) (lf 122606218076311) (lf 122606218076311)) (node (lf 105015911211163) (lf 9371900851529957670964) (lf 105015911211163) (lf 105015911211163)) (node (lf 12691900403601361141784) (lf 1022418280818081818) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 7986798647) (lf 82469546754070) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1384593) (lf 3277077) (lf 1044931877553274928) (lf 1384593)) (node (lf 11879653541) (lf 1080983766262743130) (lf 11879653541) (lf 11879653541)) (node (lf 97926681115943859833552900) (lf 9298239979323086733370) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 128108474179749) (lf 1022435875420307518) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 11879456909) (lf 3227975) (lf 11879456909) (lf 11879456909)) (node (lf 62125695672361) (lf 1144014371514466358) (lf 62125695672361) (lf 62125695672361)) (node (lf 51132727140365) (lf 9298194957620464107604) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941707) (lf 7969876222341210996748) (lf 1941707) (lf 1941707))) (node (node (lf 12416458905) (lf 3457387) (lf 12416458905) (lf 12416458905)) (node (lf 101717107957911) (lf 9297996777246626889772) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974726248130400632852) (lf 1022401787338113038) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974931) (lf 8560117993903508357140) (lf 974931) (lf 974931))) (node (node (lf 1319071) (lf 100064484589622) (lf 1319071) (lf 1319071)) (node (lf 68723570810925) (lf 1135006070466347060) (lf 68723570810925) (lf 68723570810925)) (node (lf 1126021967331868874) (lf 1022421579755667488) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1024123) (lf 6789194540624220913696) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1335431) (lf 115457101795695841518534718) (lf 1044923081460252704) (lf 1335431)) (node (lf 95119098552483) (lf 112159112495180) (lf 95119098552483) (lf 95119098552483)) (node (lf 12819325087) (lf 9298122883533751631926) (lf 12819325087) (lf 12819325087)) (node (lf 14967070927) (lf 1022421580158320678) (lf 14967070927) (lf 14967070927))) (node (node (lf 7453250302387237781643) (lf 3178789) (lf 101161244426296) (lf 7453250302387237781643)) (node (lf 24741897609229) (lf 1144046255808168048) (lf 24741897609229) (lf 24741897609229)) (node (lf 118211393151171) (lf 981896877006602316) (lf 118211393151171) (lf 118211393151171)) (node (lf 9076870068535266394310) (lf 1044959923018727518) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 46732801155093) (lf 3539285) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550856883) (lf 954876381304094798) (lf 12550856883) (lf 12550856883)) (node (lf 122609439695047) (lf 9298239996915272777818) (lf 122609439695047) (lf 122609439695047)) (node (lf 7315497005) (lf 720654011073822734) (lf 7315497005) (lf 7315497005))) (node (node (lf 120407194820747) (lf 3473789) (lf 120407194820747) (lf 120407194820747)) (node (lf 3825655861) (lf 1144008871808794668) (lf 3825655861) (lf 3825655861)) (node (lf 48934106488855) (lf 1022413882368851988) (lf 48934106488855) (lf 48934106488855)) (node (lf 9224480056518695862450) (lf 7010483406417541988374) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1613957) (lf 1024113) (lf 1044925280483508260) (lf 1613957)) (node (lf 10847144904496058220550) (lf 113258624122958) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 516129) (lf 918836586618650682) (lf 516129) (lf 516129)) (node (lf 122609976598687) (lf 1022421581366280248) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 1215980696489771014) (lf 3375413) (lf 1044938474622943292) (lf 1215980696489771014)) (node (lf 130304812884109) (lf 954857689606422572) (lf 130304812884109) (lf 130304812884109)) (node (lf 7047094345) (lf 9298113889528636407886) (lf 7047094345) (lf 7047094345)) (node (lf 66528037642281) (lf 6493929530858903093260) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10256777044238822162438) (lf 3490139) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 101716973740197) (lf 1035947771666677850) (lf 101716973740197) (lf 101716973740197)) (node (lf 12396576851988690042896) (lf 9372026979807314968678) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7449927759) (lf 7231799298206673846292) (lf 7449927759) (lf 7449927759))) (node (node (lf 103364831690892) (lf 138549069389948) (lf 103364831690892) (lf 103364831690892)) (node (lf 101716906541208) (lf 918833288083767348) (lf 101716906541208) (lf 101716906541208)) (node (lf 122609976533143) (lf 846759199962005526) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443547829) (lf 8560117995003019984918) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 598041) (lf 3195149) (lf 8560118009296671146032) (lf 598041)) (node (lf 3825541159) (lf 981902375437156438) (lf 3825541159) (lf 3825541159)) (node (lf 13624729795) (lf 8855419042361449857082) (lf 13624729795) (lf 13624729795)) (node (lf 1859779) (lf 1022425979681292348) (lf 1859779) (lf 1859779))) (node (node (lf 3288473615) (lf 3350935) (lf 1044943972181082182) (lf 3288473615)) (node (lf 11476983951) (lf 1135006072748081204) (lf 11476983951) (lf 11476983951)) (node (lf 14698520779) (lf 8486466160781729382484) (lf 14698520779) (lf 14698520779)) (node (lf 893027) (lf 7231916387398939181068) (lf 893027) (lf 893027))) (node (node (lf 3825410069) (lf 3408231) (lf 3825410069) (lf 3825410069)) (node (lf 9002857885867424645268) (lf 1144052854421438588) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134467) (lf 846753702403866636) (lf 14430134467) (lf 14430134467)) (node (lf 62129454063665) (lf 8560027921910960783380) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 122606218043535) (lf 927840488345157684) (lf 122606218043535) (lf 122606218043535)) (node (lf 9224218816401005428890) (lf 9298122882434240004148) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14564368537) (lf 1022425977399590938) (lf 14564368537) (lf 14564368537)) (node (lf 17114783927) (lf 6789194537325686030362) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1646761) (lf 3211543) (lf 846777890384609336) (lf 1646761)) (node (lf 15637815465) (lf 1144034161046044762) (lf 15637815465) (lf 15637815465)) (node (lf 117111747322053) (lf 9372080998813587701818) (lf 117111747322053) (lf 117111747322053)) (node (lf 9003056068993060733092) (lf 1022435875822960708) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1543675923) (lf 3375437) (lf 1543675923) (lf 1543675923)) (node (lf 11879686289) (lf 963872585442574394) (lf 11879686289) (lf 11879686289)) (node (lf 112713566560397) (lf 9372026969911710318676) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958059) (lf 999876089399083020) (lf 1958059) (lf 1958059))) (node (node (lf 50031738707987) (lf 3391859) (lf 50031738707987) (lf 50031738707987)) (node (lf 101717107859607) (lf 9371864818334892130348) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311307530389) (lf 1022413881966198798) (lf 119311307530389) (lf 119311307530389)) (node (lf 111830139851395718072385586) (lf 846758099980615700) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2617548835) (lf 954865384510095418) (lf 2617548835) (lf 2617548835)) (node (lf 12685107373) (lf 7822257256844736544822) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956382669815962) (lf 1022435873407041568) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072827) (lf 792721501521838112) (lf 2072827) (lf 2072827)))))) (node (node (node (node (node (lf 155659) (lf 8389369917) (lf 828750297735561248) (lf 155659)) (node (lf 12013838499) (lf 1135009369739460666) (lf 12013838499) (lf 12013838499)) (node (lf 16980091061) (lf 9297996782744185028662) (lf 16980091061) (lf 16980091061)) (node (lf 1567303803656110156) (lf 846766896543399972) (lf 1567303803656110156) (lf 1567303803656110156))) (node (node (lf 2885787659) (lf 3162395) (lf 7305766438277950718008) (lf 2885787659)) (node (lf 3959775243) (lf 125353386246244) (lf 3959775243) (lf 3959775243)) (node (lf 8412670170696942895236) (lf 8486457149184428113996) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 65427989127207) (lf 1022435875957178438) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 10403094675) (lf 3440975) (lf 10403094675) (lf 10403094675)) (node (lf 132503030833297) (lf 102265185566778) (lf 132503030833297) (lf 132503030833297)) (node (lf 129756131049612) (lf 981902374564741206) (lf 129756131049612) (lf 129756131049612)) (node (lf 1663147) (lf 666610815545278478) (lf 1663147) (lf 1663147))) (node (node (lf 10671579275) (lf 3252619) (lf 10671579275) (lf 10671579275)) (node (lf 100617327796375) (lf 8043744281021662281772) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704470204565) (lf 1022425976594284558) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007219) (lf 882786896999645204) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1335443) (lf 1148555360443547838) (lf 828752497564123172) (lf 1335443)) (node (lf 99517413531813) (lf 1144026463994478599) (lf 99517413531813) (lf 99517413531813)) (node (lf 140200551833759) (lf 9298185933928534933558) (lf 140200551833759) (lf 140200551833759)) (node (lf 14967038111) (lf 1022418282294476848) (lf 14967038111) (lf 14967038111))) (node (node (lf 81000834017446539126980612) (lf 3326245) (lf 7305766440476973973564) (lf 81000834017446539126980612)) (node (lf 90673421238059478307651620) (lf 139646903238776) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8486466157489772093574) (lf 9371972922318135263308) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129454243941) (lf 5903624713299868942348) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10182981059645284720644) (lf 3490135) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 6863008549520194945170) (lf 963886879093735508) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 999912930287337614) (lf 8855473108646722584676) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16980484325) (lf 792711605917188110) (lf 16980484325) (lf 16980484325))) (node (node (lf 10805797005) (lf 3506559) (lf 10805797005) (lf 10805797005)) (node (lf 3825639465) (lf 9371765743541136310324) (lf 3825639465) (lf 3825639465)) (node (lf 122610110882003) (lf 1022421578950361108) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121131061) (lf 6936723451720333836310) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 581639) (lf 3260675) (lf 828753596270444582) (lf 581639)) (node (lf 12282306727) (lf 1144027564110495822) (lf 12282306727) (lf 12282306727)) (node (lf 499761) (lf 9371873833230728282170) (lf 499761) (lf 499761)) (node (lf 14899937440) (lf 124806918438968) (lf 14899937440) (lf 14899937440))) (node (node (lf 9731956875) (lf 3408183) (lf 1044938474623041596) (lf 9731956875)) (node (lf 8707709974640019669132) (lf 1135001674701570092) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14564270277) (lf 8486484171881704013902) (lf 14564270277) (lf 14564270277)) (node (lf 128108608659625) (lf 8559964867118130970636) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 6715326495144419672198) (lf 3244383) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 103916265447589) (lf 1080989265498603620) (lf 103916265447589) (lf 103916265447589)) (node (lf 1728595) (lf 1144046255204139120) (lf 1728595) (lf 1728595)) (node (lf 1974511) (lf 6493974571253223391252) (lf 1974511) (lf 1974511))) (node (node (lf 88521357582479) (lf 954857687928700972) (lf 88521357582479) (lf 88521357582479)) (node (lf 94905178124558541550665754) (lf 9298086853637220974644) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076770979996205891734) (lf 124804636737558) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147495) (lf 846759199492243478) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1384583) (lf 3211535) (lf 8560172052492199690288) (lf 1384583)) (node (lf 3825606697) (lf 1080981567373705302) (lf 3825606697) (lf 3825606697)) (node (lf 55530505150531) (lf 9298185936127558189114) (lf 55530505150531) (lf 55530505150531)) (node (lf 57731139018789) (lf 103360737542204) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 3288604689) (lf 3195205) (lf 1044953867785830488) (lf 3288604689)) (node (lf 1071961176731369638) (lf 963870386419318838) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 14698504387) (lf 8486529211176512684116) (lf 14698504387) (lf 14698504387)) (node (lf 811051) (lf 7010591487311040937996) (lf 811051) (lf 811051))) (node (node (lf 10268893333) (lf 3228009) (lf 10268893333) (lf 10268893333)) (node (lf 65425170178103) (lf 9371756731943835041836) (lf 65425170178103) (lf 65425170178103)) (node (lf 1744981) (lf 124803965648908) (lf 1744981) (lf 1744981)) (node (lf 1085498367919587504) (lf 792714904452071444) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 8191210140627843104918) (lf 98964972961844) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8389107771) (lf 1026919679140855860) (lf 8389107771) (lf 8389107771)) (node (lf 52232909905947) (lf 1022407286104293408) (lf 52232909905947) (lf 52232909905947)) (node (lf 66528440295481) (lf 6936804518712649908250) (lf 66528440295481) (lf 66528440295481))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139105000128700) (lf 882793493264105504) (lf 77978150488493595035746308)) (node (lf 55528894275619) (lf 1144016568994218042) (lf 55528894275619) (lf 55528894275619)) (node (lf 4228341815) (lf 9371864823832450269238) (lf 4228341815) (lf 4228341815)) (node (lf 69825364451415) (lf 124805576261668) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 11476770955) (lf 3211553) (lf 882806687403638840) (lf 11476770955)) (node (lf 11611234443) (lf 1080990363466727526) (lf 11611234443) (lf 11611234443)) (node (lf 56630687948871) (lf 9371900864724097204300) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563297027211302) (lf 124809065988176) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 12013723795) (lf 3244369) (lf 12013723795) (lf 12013723795)) (node (lf 3959857203) (lf 954875281792467020) (lf 3959857203) (lf 3959857203)) (node (lf 52232238784583) (lf 9372026971011221946454) (lf 52232238784583) (lf 52232238784583)) (node (lf 7584194637) (lf 6493929531958414721038) (lf 7584194637) (lf 7584194637))) (node (node (lf 14698111123) (lf 3449251) (lf 14698111123) (lf 14698111123)) (node (lf 7010591510958326464662) (lf 8855464070661142249516) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9002984002601856041108) (lf 1022439170734014478) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023603) (lf 1044916484390387732) (lf 2023603) (lf 2023603)))) (node (node (node (lf 106501) (lf 8523849841) (lf 882795692287361060) (lf 106501)) (node (lf 6641602578041397330052) (lf 963883579015348302) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228358193) (lf 9371981917422762115126) (lf 4228358193) (lf 4228358193)) (node (lf 122610245099727) (lf 1022425978875985968) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 11610988683) (lf 3309863) (lf 7969876248729490063420) (lf 11610988683)) (node (lf 97318390292621) (lf 1144052852743716988) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436416071) (lf 1080976068808933452) (lf 5436416071) (lf 5436416071)) (node (lf 62129454243913) (lf 7231790286609372577804) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 14295441557) (lf 3277145) (lf 14295441557) (lf 14295441557)) (node (lf 33538930286613) (lf 116558836727892) (lf 33538930286613) (lf 33538930286613)) (node (lf 8781650092016033906830) (lf 1080989262948466788) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980484269) (lf 828740402130911246) (lf 16980484269) (lf 16980484269))) (node (node (lf 12684845197) (lf 113260301967438) (lf 12684845197) (lf 12684845197)) (node (lf 101717107974313) (lf 7896044232040197341236) (lf 101717107974313) (lf 101717107974313)) (node (lf 135804653084887) (lf 1022435872601735188) (lf 135804653084887) (lf 135804653084887)) (node (lf 7852564565) (lf 7969786155846221561878) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1630343) (lf 3178761) (lf 8560136018197622521894) (lf 1630343)) (node (lf 15503515811) (lf 1026937272199315540) (lf 15503515811) (lf 15503515811)) (node (lf 466977) (lf 8043744288718243676218) (lf 466977) (lf 466977)) (node (lf 1769632) (lf 101163324899384) (lf 1769632) (lf 1769632))) (node (node (lf 113810124955787) (lf 3309881) (lf 8560181070686570725444) (lf 113810124955787)) (node (lf 11879669903) (lf 918833290633904180) (lf 11879669903) (lf 11879669903)) (node (lf 1663051) (lf 9371972923417646891086) (lf 1663051) (lf 1663051)) (node (lf 132506789388457) (lf 6789122472035066576908) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7896026205551422750854) (lf 3514795) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 134702591025301) (lf 126454441377894) (lf 134702591025301) (lf 134702591025301)) (node (lf 6107586627) (lf 1022395190134030348) (lf 6107586627) (lf 6107586627)) (node (lf 17114718415) (lf 720657309608706068) (lf 17114718415) (lf 17114718415))) (node (node (lf 122606352326799) (lf 1135001673158066220) (lf 122606352326799) (lf 122606352326799)) (node (lf 105016045559987) (lf 8486457135990288580660) (lf 105016045559987) (lf 105016045559987)) (node (lf 66526426882133) (lf 1022407285701640218) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523800663) (lf 882787996511272982) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1384581) (lf 3178773) (lf 96763197915184) (lf 1384581)) (node (lf 11879653543) (lf 1135024762902249558) (lf 11879653543) (lf 11879653543)) (node (lf 97926090784102505085681668) (lf 9298194943326812946490) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 130307766132933) (lf 1044959920737026108) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 10805715087) (lf 3342661) (lf 10805715087) (lf 10805715087)) (node (lf 1071961176328683662) (lf 1080963976731164726) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 51132727140421) (lf 9371972926716181774420) (lf 51132727140421) (lf 51132727140421)) (node (lf 1958125) (lf 8560117989505461846028) (lf 1958125) (lf 1958125))) (node (node (lf 10805780629) (lf 3359083) (lf 10805780629) (lf 10805780629)) (node (lf 93696104730989123407855654) (lf 8043618180232095678508) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48933972254741) (lf 1044959917515800588) (lf 48933972254741) (lf 48933972254741)) (node (lf 132506990739632) (lf 828743700665794580) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 1318945) (lf 1144013269854748679) (lf 1318945) (lf 1318945)) (node (lf 4094074925) (lf 9371981916323250487348) (lf 4094074925) (lf 4094074925)) (node (lf 104576584825607806998102042) (lf 1022418281220735008) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8120901689) (lf 7010501426313609642016) (lf 8120901689) (lf 8120901689))))) (node (node (node (node (lf 1597573) (lf 8523735135) (lf 8560181050895361425440) (lf 1597573)) (node (lf 55528894341157) (lf 963882479503720524) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819325111) (lf 954863184614424630) (lf 12819325111) (lf 12819325111)) (node (lf 1576329145188302926) (lf 1022418281623388198) (lf 1576329145188302926) (lf 1576329145188302926))) (node (node (lf 13624270987) (lf 3359011) (lf 7969885253729721565240) (lf 13624270987)) (node (lf 12550758563) (lf 1144046255204073477) (lf 12550758563) (lf 12550758563)) (node (lf 98531217821735768226848774) (lf 8412697194487219961932) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805324288167) (lf 124809066020952) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 7748434236364146507923) (lf 3424597) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550840499) (lf 112160790216780) (lf 12550840499) (lf 12550840499)) (node (lf 52232104501263) (lf 8855464095949909688410) (lf 52232104501263) (lf 52232104501263)) (node (lf 7315693613) (lf 6493947546356924235790) (lf 7315693613) (lf 7315693613))) (node (node (lf 102815008776339) (lf 3375485) (lf 102815008776339) (lf 102815008776339)) (node (lf 9076653869361651826838) (lf 1080958476622889004) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232775721031) (lf 1022405086275698708) (lf 52232775721031) (lf 52232775721031)) (node (lf 1859795) (lf 6125039690877872898070) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1155205) (lf 1040497) (lf 90166128148516) (lf 1155205)) (node (lf 8412526040113757855876) (lf 1035941172919189582) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 516153) (lf 1144014369366933558) (lf 516153) (lf 516153)) (node (lf 122610245034143) (lf 1022420481854636088) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 13758734477) (lf 3457325) (lf 7969885255928744820796) (lf 13758734477)) (node (lf 103915728511117) (lf 837764099294576684) (lf 103915728511117) (lf 103915728511117)) (node (lf 5973286981) (lf 1144026463994839116) (lf 5973286981) (lf 5973286981)) (node (lf 66527500738633) (lf 8191020978444014092300) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10256632912558071889926) (lf 3391835) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 93091568025198314593337364) (lf 117658348355670) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62127843418185) (lf 1144039658134372452) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584211047) (lf 5903633724897170210836) (lf 7584211047) (lf 7584211047))) (node (node (lf 12684796045) (lf 126454441500774) (lf 12684796045) (lf 12684796045)) (node (lf 101717040857240) (lf 837768494790950964) (lf 101717040857240) (lf 101717040857240)) (node (lf 135804250415255) (lf 1022407285433204758) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980549845) (lf 7010591492808599076886) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 335889) (lf 3293449) (lf 828759093828583472) (lf 335889)) (node (lf 1384489) (lf 1144030862511161428) (lf 1384489) (lf 1384489)) (node (lf 13356277955) (lf 9298122885732774887482) (lf 13356277955) (lf 13356277955)) (node (lf 811043) (lf 882808887701962812) (lf 811043) (lf 811043))) (node (node (lf 1187857) (lf 3473723) (lf 8560262135479863541828) (lf 1187857)) (node (lf 12819243151) (lf 981883685417205812) (lf 12819243151) (lf 12819243151)) (node (lf 6107521035) (lf 1144027563506466894) (lf 6107521035) (lf 6107521035)) (node (lf 1049465172316979368) (lf 8560009903114404757516) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3825410071) (lf 3457381) (lf 3825410071) (lf 3825410071)) (node (lf 9002857885867424759956) (lf 1144046257351671920) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916739) (lf 1022405085738827788) (lf 14295916739) (lf 14295916739)) (node (lf 62129856913489) (lf 6936714443421567451156) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 122606218076303) (lf 1144008872412823596) (lf 122606218076303) (lf 122606218076303)) (node (lf 9224227824150620029098) (lf 8043744285419708792884) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14564384981) (lf 846761398985261082) (lf 14564384981) (lf 14564384981)) (node (lf 7986667575) (lf 1044917583902015510) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1646737) (lf 3293461) (lf 8560289146082511536176) (lf 1646737)) (node (lf 12416524453) (lf 119855693889626) (lf 12416524453) (lf 12416524453)) (node (lf 117111747289283) (lf 9372026955618059157562) (lf 117111747289283) (lf 117111747289283)) (node (lf 9003074085041039229124) (lf 1044959920871243838) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 11879587985) (lf 3260743) (lf 11879587985) (lf 11879587985)) (node (lf 3288702993) (lf 918836589168787514) (lf 3288702993) (lf 3288702993)) (node (lf 51132458639373) (lf 9371981933915436531796) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941675) (lf 8191237151226128269324) (lf 1941675) (lf 1941675))) (node (node (lf 14563942553) (lf 3285391) (lf 14563942553) (lf 14563942553)) (node (lf 105015777091751) (lf 9371783753541599313964) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974708232082422267924) (lf 1022405085873045518) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 811091) (lf 7231970434992514236436) (lf 811091) (lf 811091))) (node (node (lf 10805829785) (lf 100064618807350) (lf 10805829785) (lf 10805829785)) (node (lf 103916399665325) (lf 1144013269855305780) (lf 103916399665325) (lf 103916399665325)) (node (lf 1126021967331868826) (lf 1022424878290599968) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1040507) (lf 6936768493214165762080) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1597575) (lf 140204310257855) (lf 7231916400593078714404) (lf 1597575)) (node (lf 99517145063587) (lf 112159246712908) (lf 99517145063587) (lf 99517145063587)) (node (lf 17114325179) (lf 981884782378696758) (lf 17114325179) (lf 17114325179)) (node (lf 17114587355) (lf 1022424878693253158) (lf 17114587355) (lf 17114587355))) (node (node (lf 1155085) (lf 3195173) (lf 1044936275599687736) (lf 1155085)) (node (lf 26941055082509) (lf 138546787581957) (lf 26941055082509) (lf 26941055082509)) (node (lf 127008023109831) (lf 9371927886321861476428) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870068535266394278) (lf 5460875833932270125068) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10182836929063844724740) (lf 3359063) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12282388643) (lf 981897979068366926) (lf 12282388643) (lf 12282388643)) (node (lf 113813078204559) (lf 9372026973210245202010) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175177957) (lf 8560009904213916385294) (lf 16175177957) (lf 16175177957))) (node (node (lf 120409073901723) (lf 3506557) (lf 120409073901723) (lf 120409073901723)) (node (lf 31339772813353) (lf 9372080991117006307372) (lf 31339772813353) (lf 31339772813353)) (node (lf 52232641470487) (lf 828743701940862996) (lf 52232641470487) (lf 52232641470487)) (node (lf 2007157) (lf 720658409120333846) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1105927) (lf 991345) (lf 6789194543922755797030) (lf 1105927)) (node (lf 88859811120682653817520134) (lf 113258758340686) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4094107697) (lf 9298077849736501100602) (lf 4094107697) (lf 4094107697)) (node (lf 140202699514015) (lf 1022424879901212728) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 9961593089371192508422) (lf 3391797) (lf 972880879779774524) (lf 9961593089371192508422)) (node (lf 6936768500368374268044) (lf 981879287370694700) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7047159881) (lf 9371900865823608832078) (lf 7047159881) (lf 7047159881)) (node (lf 108807456308923179341512744) (lf 6936651388628737638412) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 100615985504407) (lf 3539291) (lf 100615985504407) (lf 100615985504407)) (node (lf 101716973740181) (lf 119857371611226) (lf 101716973740181) (lf 101716973740181)) (node (lf 101553901283135817486237712) (lf 1135033558257041510) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523735119) (lf 6493947549655459119124) (lf 8523735119) (lf 8523735119))) (node (node (lf 103364428988556) (lf 138549069406332) (lf 103364428988556) (lf 103364428988556)) (node (lf 1531963) (lf 9371864822732938641460) (lf 1531963) (lf 1531963)) (node (lf 135804116066455) (lf 1022420479572934678) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443416757) (lf 7010609507207108591638) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 598057) (lf 3244301) (lf 855780691592855600) (lf 598057)) (node (lf 7046766631) (lf 1026938371710943318) (lf 7046766631) (lf 7046766631)) (node (lf 14161600707) (lf 981886981401952314) (lf 14161600707) (lf 14161600707)) (node (lf 1859747) (lf 103360737443900) (lf 1859747) (lf 1859747))) (node (node (lf 5435957263) (lf 3547567) (lf 1044943972181180486) (lf 5435957263)) (node (lf 12819193999) (lf 1144013272002838580) (lf 12819193999) (lf 12819193999)) (node (lf 13758980235) (lf 963886876543598676) (lf 13758980235) (lf 13758980235)) (node (lf 1007725) (lf 792710505600253964) (lf 1007725) (lf 1007725))) (node (node (lf 5972893717) (lf 3424615) (lf 5972893717) (lf 5972893717)) (node (lf 1499191) (lf 6862999537914772619308) (lf 1499191) (lf 1499191)) (node (lf 14430134419) (lf 1022420478901846028) (lf 14430134419) (lf 14430134419)) (node (lf 7583965233) (lf 6789194534027151147028) (lf 7583965233) (lf 7583965233))) (node (node (lf 122608365592727) (lf 954862085975212084) (lf 122608365592727) (lf 122608365592727)) (node (lf 9224227823600260169882) (lf 9371909858729212428340) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 977398781112287384) (lf 124804905173018) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 16577781975) (lf 792718202181648410) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 7379454317793767374980) (lf 3227927) (lf 7969840217733447778360) (lf 7379454317793767374980)) (node (lf 15637881001) (lf 1144034161180262490) (lf 15637881001) (lf 15637881001)) (node (lf 125908377215173) (lf 8855365009061525962828) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003074083391570215076) (lf 124807723843652) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1812111379) (lf 3440973) (lf 1812111379) (lf 1812111379)) (node (lf 16174686381) (lf 981886983952089146) (lf 16174686381) (lf 16174686381)) (node (lf 130305886822541) (lf 1135023662652391508) (lf 130305886822541) (lf 130305886822541)) (node (lf 1859787) (lf 1044912086343876620) (lf 1859787) (lf 1859787))) (node (node (lf 50031738707979) (lf 3424627) (lf 50031738707979) (lf 50031738707979)) (node (lf 135802102669479) (lf 8412643133699505373228) (lf 135802102669479) (lf 135802102669479)) (node (lf 117112149942421) (lf 1022418280012775438) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023669) (lf 8560136008302017871892) (lf 2023669) (lf 2023669))) (node (node (lf 2885984291) (lf 963872583764852794) (lf 2885984291) (lf 2885984291)) (node (lf 139100906021037) (lf 7896044233139708969014) (lf 139100906021037) (lf 139100906021037)) (node (lf 51133398294605) (lf 124805307924512) (lf 51133398294605) (lf 51133398294605)) (node (lf 2089211) (lf 8560081971703559094304) (lf 2089211) (lf 2089211)))))))
set_option maxRecDepth 524288 in
private def p31804 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14ba8b1d0f717ee1bcc3778ba310461e3437a85f4a1ef18e45fa8721106e2fc25d1c63917ea1c845f8883717ee18b456d496f91be236a31cc63916c61c944b749618c06187c5f0477b92f2258231cc7fb07da18e44d089970ef62fdc40c896f907a2fc240cc70b0dea1bcc391871f177a2f9c3d488090c0a180c5e88be10aaa187c2fa477b882218e44d0899705060fb43fd870b0dea1bcc4178bf10e461c7c5de8be70ca21ea440486030c0a2f845e88555220a17ec5e2817b0e7e13441e486ed22ca235a31ccadb07da23443bd8be10c722fdc208877b17c2188446887fb05060fb41e4817b0ef62f8437a86f30bf1205e3fd841522c518e61418adb0c7243dc8b58ba28ef72b6c468828307da1fec37986ef0ef62fdc316882922d610348b18ba28ef70a0c3fd877b12de1c2c417881917e21c8c38f8bbd17ce134c8c1477b92de24d4468828307da1fec38583c50ef61de44178bf10e462ef426986030dda205c2f451c7a22e265a87bc3130ff61bd437986ef21ee0f140bd840d0bfa1e34415516b8de61bbc21390ea92031fec20791628e231c9c5f3872f16c61c845f8872d177a458449e8bf70c522f1426a87f9019e200c20091910e222f44480916b22ed1a3e329868ea38b03c406a51c38dfe1e5c2fd51c1891e1a2a8dfc477005946f62008803102146ee36991b984f60ef28dbc4d90a0146b6264807ea307194437650f1900643c41ee90f306460c948c148879326221a8d3c85500c143c64018707052e0a64878497184f21b62482c97113322412467c94b119d45868d68bf522c246b45fa91a7236b200c20f8828909b213445951b38e461d928d8c78f07ad46b620091ac92eb25d437651af8e86208a8d6c8031022203c37787210efe2fc4411883717ed46ae3a382e6a353203c3c285f4a34f20c45fb518190061e6c1918325230217f28d2c2930e11468e069852aa3431204280519d8e6246728cfc28d07fa467605b82c4a337268449a5195893e16ba8c8c7b7101d45ce2008803220d444e3a18828a1f304340a745c98aae156401640cf852617240678bf70c16200c56d8421105117262e48bdb019e2fdc30588030df61d3c5e2860d17c22b6c0cf842122260f7a2e4c5c915b527a61f98b628b93033c5fb87db0c16200c21088268b871f8c0a28398819f2b6c4019191019e45ca0d0c5c90f1a170a067c9e913ce0c8c19280cf0342465c5f086111789033e40180cf178a43e456d40cf95b606243cd919517b60c94191860b13d2279c56d80cf005a12748ccc0d30a4d033e401860b23220f6c56d80cf013a06d40f451958c16200c30791950bfa2f828cbc4e509c200b28cac60f17c2067c56d519384fa1b5a8c8c41d15b5463e32d874b093e1f7c35141a189ce13a4305880313d2279c0d0802d0ac617da8c6c7db1045462e20f8824a31321344b786ec927b24f4418840117e924f6401883717e220c45fa87211021212e425893ca30f177403f5185816e0b1a49bc999126d460e27491808343026c0d0918189ce00b28bfc4df09b600b2424c849126d45f604d8461022a00b28bdc65d0cbe00b28bcc97912011c464019107177a13442988711101e1e1c3db83dd17a206542368be10bfe13e28bbc54b0bfe17a28bac80322e706241ef51718fc605141c950f98c1618443098be117b6067c87c516f8f36172a8b6c98f12bd1a3e247868ea2d725e449d516992c225e449251678dda24ec8b2c97912e9458e18983c4a2c31d1c5f8882f0ea22fda8afc5490b4945762ad87e30c6605142e5515b8f6e202a83bc75f0eb241da8acc9351342265a8abc74d04a94556082813290ab25dc42a515388ae128a8a8c03d012213f405c514f807609b4101823286bb0de41d9435386a61e1c1ae514d90e2452e4ca888ea293156c2fb5147821604243ce5145862e0f5a876c1470fc605222d7c7e121d9169e2d385af0f39402e8058ff504d63ffa805c26704d2402a8a1c03902e201fa897c699098a44ba34dc65b0d361c228a0c203046144fe027845d09b2128289ec6590cba1212809d13d202612d480d451d8a3a1174250513d897a12e4807513b90060a34384513982f2132c89b512d851244b2000c009000215bc237512f809a44ba89bc04d04e201fa89ac751085544ce2f98708a2631374384512f84aa00ac252512d8e9a0ba2895c04f098a01fa894c75b0ebe406a893c65b0ffe1f643ce5125836206d41ad489f932a227a00ac04d0029448e136804d0406095200ac255002a01fa478c99311e144860fa862d0c91447e3fe87270f6a203288ed11b1012265c42688d112f60f14373877ca2371b74371877d078a44664bf898f11a944162aa819d90021874882419983320674016511793422342424c849134544560a281eca2271e6c2fe50efa1de17f287fc6510f621c5c87f5111828a1712887c31706b5443649a854b08da213448a85728cef196433b510b841a442617882a6a20f1cb4408462f9002156c317910589c617d2881c659090219fa880c9a311a7266446950ff842e19b287ec4c90db143ee14683daa1f3156c2fe43b78dda268c4cc8970876b0edc03c83b4a1ef0c4c1e550f58ff2152c30085e890271edc40950f38bf61e6c1ee50f18bf643be2b08563005943b632d874d04a61a8a875c7dd10551b4e039807906111b46368807d0da5) (ReplayFast.packedGroup 6 0x25ae4bc8974840325e41004859931e21624aac98f131923064c788c0922f263c48b494d931e255246ec8dd1299250e46e894291df2374477494b91ba25b2499c8dd1265244e46e891291f7237447d4945929625aa45dc94b117522be4a588ae914b252c4524843932a210a473c99511cd21064c9884091c7264c4a248a9932622a23bec9850ef923864c1877c913726043be489992f61df2376c9730dd911564718454912f238422a42019136080242cc8990401215e44b820080c32164030485190ae0182427c85100c1211e4278060801f211c0074845908a003a421c843001d493e23687150f5e13ec04f82c7041a19b21e2c7fb07890f363fd83cc878f1fec1e343cb8ff60f2a404c7f5101120763fb881c8bd71fe42f545ef8ff217ba2f4c7f90bd117b63fc85ec8cd71944335466d8ca219b291dc049247548d632e9234a297012c8a551fd8ffe47f28e2c049238947ee32d91faa49b1c8c90c519f8e62467a910c723244143de02790f692c3200c4b049e9900627a2889c7ff222546be3ff91aea36b1d448da518d8ffe4632876c04b21d9455e0269156a3231ff48c85155807245528a9c04f22a543e602590f8a20f1ff48835149900245228a2c80322891476027851ca28309b48a0512f84e644ba12ac04d04a9129602784a48953013c25444a3809e128a250c04f0941129e02784a6904f1ffc41348258ffe2092414c7ff1051208e3ff882290571ffc41550eb8ffe43aa118c03b046117e640085f88bef20042fb43df90060f7a2fec8010bf917d640085f48bf720042fd490590022412407c7fd101d082e32f820a88c7197423146a38cb61a8a0a4c04b0291052e025814a829f012c0a7414d8096053206ac04901a902e601b80b8826700e409941478096051a33cc6590cf119f632c867c8d43196c350469f8cb61a7a34ec65b0d3908be01d822e846f00ec11b4233807608ca11ac03b0469121601e8484890700f42414489807a1222243c03d090d122e01e848a87af200c1eb43d990060f621edc80307b50f7640183dc8cf7196433d467f8cb219fa408c7fd102120363fe880c90171ff440552378fea48da916c03b2459482e392920aa38720048e1513d807a44f2925c7ff24952106420800ea49718a44115249895e460a04bc0970e11491e030811f10e22142922c7591f59490e252865d08be1e72920c79d022e414a91fc55d0abe00b2829c70120a547be0af91eea0a71bfc04e917a9fef414c800844d1fed414e227845120a5118623084eb247b00842b250b9838206ec04680b8a09b42e4344904c8d1b1cec346523b812e035291cc717042e0a9a91bc7f90fee34927fec44f1ff944463139110a1d343a481d866721b148d626184c708c548ce0bc83b2a4631d14917c4d90a5548b6033801d046548ae025804d073123463528766909b213446852298f521c4c32887f512a222f44cb866d067215c440449c587e60f9c4e252278c063842912c8c3116f25e445b5223889a0cd2910c037007a142a90fc4d521e9487601c803b1b4a38241988e36a4371d1429652198e8a1daa90bc41b23f924264bc8908a42b068c0dc5211842e4842909c30f0669484638b86510f620fbc186839d0cd6483e19a895792ae25e4461520d85060f94480520b806e00ec17f8289058548264aa898f1169481e186839d06dd481637e876aa23344643be520384b238928f3d1e700c1480616782d707bd47fe1fe82c6a3fb1d0c41251fb8e821a7a8fcc7450ec947de4bc895690cb18ac32640bf8082264c43280be818301040604853930e214c0304895922607c446e8894a307150c8c18060a3eb25544c7899aa3e705ac03f51f1925221ee4c9887aa39305d48e4497d933225f43be4d0983e2342443f51ef806a15bc8f5812123db24ac438c99510e147ae25b85d4a3d3018405191e7a39a21428f2c049009a0ba28f1c5a30a2e28ba8f0c0fd0271452e0b6814690bb452c42e51df881e30e28eec30f06262e92464c98f1191476e3d8897f931e25fc3be48bf933222fa496c9871259476644691d7932621928eac92d1a13261c4484ccb99b2183468a4cc39996330c6844ccb8c1e184c6654c078822104c60351d3912207c28b4c7d30b4a45a434551d18bfe32e28e7c90d239b265442e51cb82ee472607b807ea3630fc41f38bb290ab018442a892ea307460c429518b925a460e4c3890ea2d70c1c03f516580920bba450c9871141458e5458a8d00fd4586181807ea2b705e403f4cc38c22330a87dc74705d5204e3fe881287930f2446d85eea1ef156c22f84a08b270e641c8810d02d605222c5c58b0f0a164a5d1c45f08ae16224f4c18912c30ff487d495f864a0c8c8bf493d8ffe1d448c548db91b6237c49f49358ffe1f643a488248e2320048ad46398ffa456a067c6f70c722edc4af8be1019e1c445fa40cf907a2fc439289e9019d248e8d888249033263c49140cf92be2f8431c8bb7127a2fdc8b0862517b615343148bc509aa1fe4067872310322ef44cb8961134224d42f4495f8c722edc49e8bf70c3e4582482c5550be91cde39c85310dda241428c46398c722fd43978b6305061c9c5f386510e5a2ef43908bf10ff61c2c37a86f30dde2e8c87b8bf7104646343e187d917b62fac39b86a722c62f8426986ed12e6263c4af91c10d162f142468adb01a6)) (q (ReplayFast.packedGroup 6 0x4e2e9b7889ca71301f49c3c07b07754e169be8120a707137448253818ea210a4414537f8dde1bec28352f98e624be29bec8ef10f102fe04480bea6f71f74413516f8fc605148b785c2a6f31f843a682530d3d4dde37a870705810e5e39792fe871f0e5c3c7838ea6eb09fc98248cf83fa015402b88af119e229411f83ad0d52086a9b9c57b0b021e72526ca2b0c2229329b8c319063e0ee29b7c8a904794d060769340a6db19d4243411382261e729b5c0fd02414da63398232a6cf19d436d5365823e001c051536387020dd43ce53619142217c051531fa63e04829afc0ff024125264358948a6bb25cc9adc87d26b321c40905357800e02929aac21b26a708fc454889ca6a3229443b487f810621fa9a7d1cd10cd222618d802c90ff03049a788668307040c0c1813910fe22229a7d1cd01494d3604580ed01a94d2e3cc878b07294d2613a8232a68f1efc098934586ae0d6c9a1c277046146b6186839d06692ee601e91ac96cb2ee41f28b6496eb0fbc1f18b74a683022c05c533f81a610aa999c7af0f621e8c5e84b73a6662dca99ec0dd01b63fea99dc17106920ef299cc08901813d6607480df1e311506018803500663d6229dc53b00b21502743c17106b5388e7438e230d123a6299bc8a510a14cd61bc814c96e70f9c5b9533387e60f9463c523fa47e1712998c1170059264e2608992a65f07f410c532d856608c25afc3f307ce0fc45af5315851a4c543c383dca6370c7498d532b82d20532994c11f10e221f2993c6f707b94c9620f8293127a1e3c1ef532387b20f6c3c786fd10494c8638a92eca63f218443a531d861e0f8c1e3531b882e4c6614983dea62f134c27d4923883e248a98ac72f07fe2032989c25307314c460728545239e029a987c10d02914c363ee841b10494c2e37e83dea6131efc3ce53078e961f7c24f869ca60b132c36d5303842e1ec43355301861a25fa97fc7b910194bf63e3897ea5f70a2416252f985121c2297bcaef25eb1f7421292f38ea22092978c21706694bbe41d8d46a5db11b433652eb845a0d6a974c31725614b9e1fc9144a59f04c496746e58dca17a296ec7ad0e364b72972c08b00594b8e38c9158a5c3059c0a352df845a19e296ec3f510114b6e3df81310b1d4b663858708a5af214c43452d586260f1a969c16d02991df6462877c92471d441498922a5a31efc098858ca59f1efc1ab52cd82ea0eea965c31706ad4a161fe9284a59305a40a352c790e2213a962c22d25871cac33f52c189ba4aa295fc283061e0f2a95ec72f2577102440652b98ea61c2295bc5490ae54ad626e85faa5670c5c3ce52b185260f72957c28d22894ab626e85f4a5571f643a48822a5531cc405b8506a54f1ecc4bf52a5a3ee19a2951c48d0b49247e23687150f5e15242b98919122a47dc48f86690b4a1a94246869ca54306541ee529f89ba468294ec19521e1081e103822ea537115c25051bf82620c648df8590a53311b42b984f9252f45e448c52958f4615342e7911aa5271d243ec84c309961a72948c7490fb21a8c34e928f84e61b6a946c1fb0c9d4a2e42588e0a23711b488d5289821a05ac0a3528784fe1b52942c28d07b94a0e13f86d8a5030fe41ee527f84f60eca93ec851115e08ea93dc77f0f1a163293cc2eb05da0a4412a52778b4a206449c527585260f5a2f5d1590bd549ce3c685f4a4e31aa4877c71521dd446e2ff911b12cd49be37d85f4a2b34564404526d89021622935c84310cd49a626c91a18e524682933c0932389499604980d4a4c717d4930c6f51015497e26c8524a4bb1d448c6525b8ea220a292cc66924af15cc92ac91b12b1494e39487bb090219da928c7270c71492e484893aa4931d3c8c6521784fa01fa900c72d101547862a686032393134c2f451c18e9e492a8d4c6fb1045461613a8236a2ef1c9c3da880aa2d3152c88ec4d50bd1446e2b99111922e24e2879c61b0ab617d2877c46d0cd126863898808933309f436c49958e9e208a483c90710321692293c6fb0a4d264e22b84a492cf134c4b3498f808e49221e4c7fb07911cde2688736931b1fd488e49878ca645a22c9d22b0b25261640090ee8dbf1b7c88d49838fa647024c0c8012351248e3ff892292f7200c879468d8ca61a324bcc7e3222125de3ff921692eb200c9004973808647824b6c27b23910d760b5835c92d31cc48c249678ff245da000c4b7000119a63288668823f00c408f468b8ca61a2a10dc03304350866019821888eb00d423a4471806a11c2237c03508dd11ce01a8472814f00bc05340a9805e02a2051c02f0145029601780a4815700bc055413b808604ea09cc043027104f6021813c826f010c09b41238062048a05ec0410179031602080c481870104061423d808a08f211fc045047d08ee022823a8487011412141278062049a120c045048104960188124824300c40904493808e124a24ac047092912460238490892f011c24b49539332254a44cc9a11131225e4d0889690af268442b491f9342247a007c977001d23ae4bb88ea914725dc451486192ee21824a7c97712d121ae4bb886a922325dc48848f792ee23da422c987108923d64c3896691d3261c47448ad930e22b243fc98710fd21ce4c3887291bf261c47a48c591be231245cc8df117111564a78454924f253c493491b929e246a481c94f1205) (ReplayFast.packedGroup 6 0x1fac2ea54c791f60182a62d1a7112607c2a61c1dd01a9530644681f08593132c92442bf857e1bdc16454bf8b2a177a45dc8bb092952f63f086d6a49305dc92446938d261d1c36c54bb8cea1b5a9fad3f50ba152e624a863b08e550b6a168878a96f1a6412a53f1a7e207c2a5ac4c9090d500626284a4845f08bca008232a96705e4a58c4cb0bbd252622b84c10905185e06f85150bca03044a48616a95f039427880a4a95b13d405254ab810a0292a50c15b294152a625784909a1305546848138a6b715542fd4cf382a64d6c679530f83864c3aa53c08301b20302a52c10f02910e2e0bc83ba870b0e141c5879ca947130c25054a181fa5182a4fc1d128e552762d18490a9370dec1b9879ca92747344739492a93315542fb49c39386270403f54978e9e20a2a4ac27f0779524e27b846f00120292a48c013003601faa47c011003201fa1a6c34d067a1e72a46c4af0a1e14f2a3fc1d528fd4d968e69364a91713dc052548988b21212a43c27f0dad0d3e099833f069e1e72a42c45713261284a41c74b0d3d52065218a41239502460ad935e811f023c0488708a8ff16c4a39547d90a60014090547b8cea1212a3cc51501814fb607480df1e354db6264936c84db09b49f654778a2203029acc03126b151d6018815f09764d62053c08309e2029aa0dc725283551ce0b6930ea49300dc079807e8c77239c47944058c7649221cbc405072d47468e88d24a8e31c7c8fc42cf859e0b6c384546f8b3a04e2155c0ff0662047a152c2a50dc60aaa9b3c4c926cd47560f891d50ba151b6339914ea8d705b42d88148a8d305540818d09026d47b609091ed0ba116e62dc81110291519e290923aa8cb04348a5546384b207f410d535d82a603f49ae546183e24534090545f8982148c94d545d811202f295dc72f0f064aeaa2dc59d1b9551664a9895c888b1114715844b1c6d111622084451c4d515e049917aa89f1c04a275455809601349a55453819a0272a20d4411c0a38dc1998da0a8a3036c6c4544f858e4d241624ce78d5a339aa26c689178550f60a98cf381fa04da657c65b287a33cc2368caf19571a9c655543d8d621aa4654846d19e1480ea1e8e83096a3a52701ce032406384aa25c333265d512643a8120a88f00ec01b82c6a88b021405153498cb2197c9a4544381d603746c45441a88236941968d98a8830cbc1988e089d0f0ed474383ba9c07099412f8e02a87f00d40198e0aa87b12f425c8e7aa87703840748d66a6cb21c49b24e33806200d46d44d7b808a01046bd42fb8eba0bea712ce151c66096c7124e1584d2097c70a54178986505aa1cc0ff23dd50de4b588d7079550d603a8073077950ce03d807d0779369e6d3856f1ce133ce32c865b19f2321e67586a719e532166458c870d523212a18c13923e217425f5cbeb17ce1a9c5f8542f81b2469aa16c9330ba950ae42e81f0931f143c4c75429895e213aa13c6590cb609fc36b807b0779504632c865f2821509688b88bc9bab37546e783311b29508e0aa813899bb05e41de4cdb8cb2196c66e86a919b53926a1187eb0fda3922a11ce510fde3a62a10c4cb0dad507e32c865f04f208ca92cc71508da4962a0ecdf70ade37f2a0dc3070ed544f632c865d090e4fac89e5419928a2142a0bc65b0cba16b425254078072501aa0ac25505cd504e74a875f1c65504613b8232a81f1ec43338334a81b502c6f7844d1bd5502e22784511c4d502617f8766a80f041c046917aa80b1e0c405418f8326063c01652df8f7a4b7a42ac8550ba1500e37786f705d550063958676a7ff05b42da814aa7fb05b42da93fb8986177a9fcc457090d4fde2e8847327eb23ac49753f38b7616fc3ce53f1911e21c408f53ef84e209528aac16722a94fb6101822ea7d71edc90053e986460a5c1eb53e78cfe09e433b53b18e5211e433f49858f464ec20f6c04b009207b214cc19f130a0a628c0c4dd0bf10a660cf829907bd26163cd918085331c1c14b8299130917be2a685ee8cd311b433453e58e424c261fd92fea5c7154c98451e1a3c2180c971476f842e4f223b6c76f0dde1db24c1c65313054f8e0b48148a7c30c343eb8898a01b3fec8068433200d46062fe84e9230143c62f890f091130a2c1478888a2071eec88153df8c3645229d7d3af0cd54f7630d92aca7b718f40a281a0a7b30be415352138756484a9ebc7df0d394f5618e83d6a7a71b143a0876483ef07dc2ec864ca7a31d0c8c653cf8fd615ca9e6c96b11354f2e31492aaa79346b4186877ca78f47dc49d46698cd213e49e2c90312b14f0e30f8822a78309e411b53bf8992122a9dec30d11314eee2478986a7731ffc3ee93b7862a1e729dac28307890d4624087290cfe0d442c853b3845a1cac16053b18d6219a29d7c95313154eb618d812906ad4eae2aa92d0a5bf1cac96f53a98296043e088810f0f394be626c875325f1003600680070a2203049d3c491274b23ec43653a3804e071c0b4824d028d142e0b685b50291140e28586f50a05225607488950a794e86191829707b94e7e3958678a73b03a48e9539b915208ea9ccc02f01ca211a9cbc0e1005e010c07e9359a6b2213a9cac6f70e0e141a9c9c17501de2ee2000c00101494e461a58132a71f132c36b867f0db24e3638f86d6917723ec442452d88a611ba293c5270a590bee42888bb05f5))) (q (q (ReplayFast.packedGroup 6 0x246c47052138e3a0f8c3d2821708da484c4ab866cab93062c31085f6ab8f194c39e896aab8b156c3ce55c38e7a462298bc5ff262d5706313814503cd0c86190802cab7f0a0c1f182a7244a484aab4c7a52ad156f637583ca930b11b44c255bb87c6484aadcc7e104a60e52775c37705d53ba677584ef1dd156de31091818316460246dc8db2b2156d69a081b88da71b4cac155b39c9644621e6c3cd2b2156c63e9897eaad3194c3e39568aa970c64aa555af8e921f6434f55ad8e9e48baad5c10702650f363fd8939127e25fc4b786e7079956a62638482ab2317fcac8539d90a64e727b9c61f2aa53dc620181f9025a565a7b6cf711eda3dcaad3c4d50bd9552e145954aab4b0a44127820aaad755ac0d150eb8ea2109487555a389b2141aad0c0290345567e08981a2ab3b2c241f28ac6a5d71ef49754eeda13a13c477651318e4644c2ac6c5ff2b194c063e59300ab3703d405c55998b9e3452848c71d12d53dc67b9856d0ae242427b6cf6d0ad63dc2acbc0b703814abe1fb92aeab2b01d403983ba974b2e945fa839d18692e961d28ba4ab27351469886a91a7517f63588d3e89ff1e342fe44fd89fa13fc3845319883e4c62ac6c7af08da5634ac8c54b2b21493e8fb9179249d564626985ecab1f22644a8558da78e19b2ac5c4d92345562637795878df61402ac2c4590911560e13d83baab03131c243557f838203d485c54e3882e538aabec459090555ee20e955aaaf3244c29e5573aae62fdc1ce8c36aaef05cc099557582da0522989c7e12625393e7278e4b1131428635492109ee742847b9856f212555ce1d583a5174d55c62a585ecaadf348c66b860d1a2555b617391c505dd55ae0128564aad31fe42a5897c974b0eac5d2556787760d62ab2c62b01a607a2ab1c31d08320f7a8d1c75323455586149841d07bd557e392876aaabb20ec4188d00aab70a4c8a25559820a052292ec62524b919ae3a382ff0e4a1d9c16086a5041a19aaaabc291049a082a87bd3790b5e131487b851d0bf519ae38987a90cd555563109553aa9a063caa8c5f70bf2158c274802caa9f0944105554d8ac2139c2fa4e879d0e0d52aa5c2210415552618b9284a86f1feca1b554784fe1b6a9ecc3e3042e4ed4a1292128e1b0f8c38693d9109a4ed2a98d30d0dfa54c2aa2c39d081e41e29ecc21705064f62aa1c2890e4a1c22aa0c5af26f254fe26284a0aa7b136495453dd8ab64f722f5c4d30c0617aaa9dc811101e1bbc3bf88249303204437a8980a76b0c3c1f493b4aa0f1ec446b88d523ee230433587ed0669339e3588ce681371c0c04d446f82b6541a1a7c4b708dd05c60b8834ea8c3056ca305243809e490a39bc70f0e6d0a3e201828eaa1b12eca86550b897e542aa82c0d92a094ade3d592b69a13040c68446178112185aa49c0e1292554e60aa81f0801b037c006539782aa4e5a1a8c7bd06a14e3e13f938e96e720145b9511b8f5e446aa9bc7212761546e258951a8557057415554cb81be532aa3bc0df28ed51e606f94788d2709cc349548589825212a37c15928dd029e06f80a6a8970964a25553582b6048243fc0d910fd4e4e13f939283ef189c0fb48978caa225a42cc65710b1080632b820090af195c42b44558caa1152a92c0f52a49548e0b69522a97709e4a5d5513898a544aa87c2792a1d4bfe20392fea6d309e49b4536784f24d9aa5bc27f246551ee264947aa89f09cca5b532f84b24cba4c2c70d13094f4e378944ea72305c49c849838e7a260a98ac71f27a50ffe1ff9314a65b09d4996533d81be4cf27acc0eb1eb14cd60b593348d1b1f34346497382a625ca4bbc7dd12ed4fe626093f8a58b1ef4962529b89824a6a8a9c4c122a5450601d9140aa671d4c06982ee8137044c04d81a2aa63106c9ea54f7863653daa97d17f12be06341ee52138f4e484a8f6c15f23d94bee17f92faa7631024408428f8f7a08b44b493b1051e0a2c016831b02520d6aa96c9490d39236e46d83caaa571f84351515b84f6456aa94c74d0d41549e24280250171549613a82b30611548e2db814aaa4325f4463836ea9771324a5d551f8afe161c3ce551d8ea64d32a8dc5970a1e1242a8cc07d00ee0acc9969517804602e2a8ac07d00ee1d1c18455138d32128a932c1d724c954463a98528aa1f19d4119550d8a2a14f2a85c26b02ca214aa84c7250ed1541e2b89460aa0b13dc43f5503a5221b42a80c6ef0dfa0b02a7fc01f090953f604d80990e1153ee148802ca9f30cc4a31538b83fa4e2ca3154f7863200b2a7ac27d0db553ce0158230a9e31d1426c87230e1153be38c84d30c0613e29fac4b50ad613bc237d3f508dd53b63ed91fca567200c95944298ea210a4412513ba50a44eca75c191031a45ea918c72309b20b3c91852b78c0a4adaa74c0db10d2030a176c7210c710b9617686fd05c9539e111820aa9cb47dc33654e3863a49d2a70c65d0cb2121aa6fc0ef24c953762ad86310be9536e391827d177214024c3c48f0d52261a679c0fd19e5527625a84530a1e52729b5c15326d553660b58379028d535e8d3892f0ba544fe2938993129244fc3a5852aa9ab1c7c33c54838942520c2524113822a044aa69c4f529a3020ca6851038da21ca488154d181b20292a54c50f295118562f28614a99f07f411d542ba8560292a66c4c300fd532e0449476a993) (ReplayFast.packedGroup 6 0x58d42e787a50f965b4c3a192210e4646cc3b586a504fa5b0c4df83a52d961fcc314898b164a24dc8b456d3ac6a5b46b6196cd907e2d52b64cbd9107658d441a96c91a4a56dc5ae56c9ac6a20d43e587a50a922d740fa85950ace0c4c3fd83a5107e3524325864f0c56561c66c85df22d205e449c8e4b12fd2f66b6496cd17b220ec5ee4bd9906a2f7c900877f107e2f648d7862d15a95b3692e83bf06be0ed41d2840f21165b1c21556c9ac6a5b24b6656cfac6a5b3641d88351a2a29bc536883f1a1a1d0c39191b30ed609f4b65862d16715b2e32586452b0e472ab64d63524ba20ec41a8b5d2d8f07d4313864aad8b187c95656c38c5a4e02b60c78d2d7f208c89a8826ad7b1d0c8d952a38fb24aacb11860b25454a5e94b84faad771c9cb01484d909a0f12b5cc6f510194f46ae5864d8b9a19324c2cb99172226145be4d058e4a0bfc3b54bd78c4a4f425c3c72125fe45dc40595370efe46bc3128bd7170e4f6468256b785fe54229d9c2ff27655ad61f18334ad67115c24242b583ea0ad2b58c72528131d1ca0456af8e8a14a2848c73f212150c60ac9430a30f1eec2c8858d08fe461ab56c58d0b22176c24255f78e3257dab55c4850b215aa6313812d0bbd59d63d183130742085c9da83e92cea2352882c62b0c9518be0fc84e30c3a1d1431785250c8a44149fd56a7ab0e177ab52c4c70b21561e39184cb098e561c8d94849ad0e184442456a38bb6193ab50c27f0ed95a7e2328590ad3b188c322569b8aa6175c96856998e8e0ba20d0c5530bae06842e2877f0fbe454c2c756978bae1922b4ac72124315a4e3109498ad2307d432552a591361fac952568fa612235a468c2ff11a15a363a291b2ad17182c32556898ca608f2b43c73f0c222072930c5f70bf21e1493056858e7e184c40e568382e606e2b40c61d0c950ad6310864a855b0ab415a8708acff0d2c0e046a18472123435287410d41572e328846d2b9559f60c380cd03d159ee05884df0a0d11e6394917f08f200b2b3cc48d034159ce0b3814a88f311e428049858f4a19444c2563bace6202a9e7c7a5279d18d611c87df0d8a47ea27fc63509c613fcb1d51c7878a471c404562f8e8258bab3bc7850dea17eab3ac8c106692616ac78984ace71e142fa56718efe47f2b37c27305c91b964cd899712fe466c372566d821e053ab35c2e504e649e2b17c71f2c5d59a6364807ea7670a249d943db852610040c483daa6131fec141909189a24242938c7a524e10fee1fd91450dee4c22a6ed209247150961878283042e0f2ca128338a2231004a6e45e98aea44442f45667a3461c1c1755665861e0fa49da82172a0d4f3e23693cf21dd4f363fb86530e764f32b31c7b9101d59863908810acbf445c4a8565d8f72101c40752b58e8e200439192b4acb71c7c33b56598e4a0b0ab2bc24d2ad9570e32995c2acab1aa498144cd89121332b29c1bb038202340d1565191a6262c3f95097891e425a190c31f064157be35295ef0ae518ce0c586328cd70a2433551498e42202a319c6332291593e01e80391ed946a62fb85f90f1a46a21a0c3410f39537640787850f0e593a318d4dd0df618c2b27c19507ba593638385faac9700ec01c835aac93445c9da555982ce5562a96c7412a5944562119114aa5b1b14a968676a5db1c54ac792ecac8b1d0c39091af0c16259c49d91f72c8a43bab23d3bf0ec959163528764ac13262c469c7fb11a65822b21c7e123f52126424911cac831d1c8d255438e8e550a2aec5c503421574251563f8ca61354ae15231a4624932b1ec7ff0ea24692b1dc635132958e61fc9530ac6f194488c56358e5a4bfab19c783101918c6318918cac631f7421391fcac1358244be562f8d8a1da2b16c189263553ee2019328a56b137495a91c30ac2158ca7d8708ac571c8cad15629862e0fe493a539589b21412994c2ff27292e4e07e815326512e3e5c786a91725589e20793d8ac4b1004a715275883e49d29dec7cb27790ec618a812d07620d5ab11c7490d395886263848a879b152c1e65603807a00ec33f555b883e556a88dc54b2235574e31085f70f1a1e6c0fa9603084607b4ae98390ac3f1c8c26e8506ac3b06541fc81bcac37194c39e84d512d558663629378a5fb194c97e56178e3e1da4885d10b0cf158563548cacac270a3417f919cac2318143008c9eabeb0c4c3d595f4ac1f18acac5560d823206e2b05d4f70f3943deaa090f72a9958263738779078957d62a495f4ac0f210442d56058c1a487ab01c037007206e2ab8c6012ae14a0618b9280ac0312f442955ff8f0a17eaafec19f2ac557ee25e853cabf310741ed51698c1a45a2afbc4d112d557d63eb898cabe7013402786a2abe31a94af7c4650cf5569e2a595a6abdb473c29e42918522082aaf5c72b0cf557a60ca93deabcf47640f855e582aa2252a15c08501c250aaaf1c0ff023d4ca69948136a7e303fc0ad93f0abc345340f855df806200d42bc55dd8c32238c48555b18ca656c2aabc31f2aad576e271861d0bf153ee14a94faabb3138c8d15255a4aa19b2aebd3791a8144663fd8313241a1f5c88c55d588da1ebc32884d30bfe1c3c8fb917912d643bc3ab84f8aba70934aaa55d188464c4a4c8c9911a86573e3bd89828193032407c55cd88064e5605b939523394b5620792d4a78b4f1498b55cb8ae6)) (q (ReplayFast.packedGroup 6 0x5902898c8012261498e06f950c801b12bc00652138f9e5a12907c7af264146fe3919394a1df1ebc87746378c6e57628c6c31f2a9d45a638b93029b3f01249c94d1d89964a0a4bdc401032a0f743c396b912f534163c391be9723189cb4b4ac18e8e3412350c12d106a1a84390863925fe2f542078b8722ee2b045c246a1825a20d46868acf232245dc20386a1107e2e42686c83f19f92f6635286a90d3a350a116c72b080604c4962822d058e4bac23d80af29ed2e4641a8bf32c4e2e6258ac7172606085c9074ad58e461d9a567c4090e5e204a560d3d919dd26f62a985d724d9261630f8985101658ec3bf86fb2785261630f86ef0dea25be93993c292ab18948c6493f8c5a46ba468c3711bda2c542a585ff223e0794350c83f1a6518d630295f4826b18043028c9a825b20ec31a8135025a23445eb893f0c3e1d0c9e1878d0bee05ec889840d25561a843d287cb06261fec4de89bf16722d447b983a50a92194c97e91192a4223545638239263a552c56e493fad862d02468c12d026a347431a86a12d99231e41f8d0c8d43187c9c0468b8352192a31ac12d106a04d469282b516b904b609a8b872cba18d48bb83bf06be5b0c345812d16762b5c9098abe825b04b4589468b8c3e5afc3bf878d24c518d641a86350e424bfc0969177170e202c5ec87850d16572441a966515bd1a2e5f28d1b24262e3231ac83506e20f3441f94da879b062c310926086e320fc68f41e58f4a367a09ac985026a07942a587a50f960c4c3fd8bd706e217fc1e68b39074a173cae58b4b0e3e18d43058967127220644aa92fd0fe62d4435292a28c6b173c1d287430a961e943e5831325562d4432995692232262c56388d10fe50f36b61813486e304b4b618b1883cb1c8497f812d0f4a45dc8a495370efe46bc8fe860b0c5a10340f2964512ce2b0449f896f2419079656a8ace826b26142a5812d0f4a20d43e583130ff62e445ae8cb9074a103c09a860b0c4e259c68a89390b9e232440c895525fa0dbc2d287f30d42350a09ac835025a2e4465c85ff03ea26142a587a50f960c4c3fd93d11a721c7c09a8d1503ca2e7c906911911b2194c4258d4322d21b148fc8cd883cb20d409a8d150b9e261438f87a50f960c4c20783a50a964a945fc83e311a6262c3f986a5281104d641a840f074a26142a587a50f960c4c3fd8135173e483446a88c925fa0dbc31a8d42826b261438f8835025a32e43d287cb0626103c1e6817b074a152c1df835f254a2fe41f188d3118e25744c58371026a07940f3933f0e8e0bfc66c87672c5e1a946a187f30e7a1734b3c868aa54b100c9d94b918a9604b43d287cb06261fec1af965d22ee2e1c1da8bd90bfe2e446cfc6512b9611b438a92a4972320d43e583130ff62e441d295b324192f6641a8bbf194e589c5be4b15907e32ca56acab92cea2c524c2c9852da245dc5c38ad52d865b2256ad65d2d865b5a4c2c54b106a37b4b2e86e522ee2e1c3fd83130f9620d4096898507d21e9456a4b878e5e4ec2372c83f17e51b762a586010dca202436e86e112fe24e487a412d90765b3c6cf96c117b204b41d085670f960c4c5eb96a70c3e2d042b38bd72d4e187c3d2920127e21dfc2a491fd081a2e1a6cfcbd92d9e1d0c2a596c1025a0e843d285670f960c4c1df835f1b3e46cc35293f11672173c20783e32ca14fc63919177220e4804b1b83e10efe06d48fe93f1081a5822b67d6c12d9a5b040969177220e1024b64c83f168e589c56156238fb2588ab60d6c317b320ec5ec883516ba04b488391770812599641a8b4d2c4e2b22b1bc5070a064dfc26d94b52365536e41a8b5697b32f6409688352b6e34948bb9107081e346c2049675171939163ad8e2897b3152c09683a10f4a20d43e5831303ea2f64207883f07c6234c6a4898b27e12f6609683a10f4a1f2c88383e11c8a262c5ec93f18c9e17349f6c7f31ee31a9471d4e458a961e943e58313081e234a71dc747236537b641f8d4897b3152c09687a5106a1f2c189910722ee0f842048ad5881e1b7c41f8d332cca2e62373c939127e25fc4b786e707950f2626385de825b20ec5ec83c9025a0efc1af8ded15ae0d7c1df83c917b2367c09687a50f960c4c2a58e3b0e8646cc3528add15aa441c20796d907c2234a71dc3c9025a5b5a5ecc12d079220d456f43c9825a2f6441a83c90c0256dcb618be487935b0c09687a5106a1f2c18987fb17f2441c8bb840917d22d9c328920d11aa56dc4bf854b17c90a3e391876529b61daa096c12d107658d43d283bf06be0f246cf96cf0a92173cb668743244246cc35296350f960c4c3fd83bf137e0e9420787f3131625f446986512b3a0a3c5a54ded89ba187cb6085f49b3f18943ed96be879358d441a8b5c825b20ecb6195b703ea58d43d28567106a34941d2840f107e152c6a4864b0c9e182c313862b2b0e5b3c66c85df09aa05e40968f71173e0a0c1f291190792367c71d8e451bda4fc40f093ec97b358dcb648bd90a921e943e583130ff60d7c1da96d50e8646cc35296d912fa0e9472556d98b9e1e943e5898b074a1fcab6ad6d52d925b5e41f8ad8adab5b0cb1bd6c917b215243d288352c6e5b4e41d8bf8ac6f441c8bb840917d258dc5b356c990765b245ec96350b2a159cb6a96d32d865a9c30f8b40ad4f192c32281f92d4d347641f8d1cadab) (q (ReplayFast.packedGroup 6 0x31e412387d116b225ac24e8d2092d7335439f87230fee194426a8411153e26944b5871729f62e6a54fc74715422a9490996871a221f343b2876b03ee34fc18083032cd11f4612387b92c1e2d62123c7b916b21ee454f824719aa18443098d210c663442123ca9f0c16319c3dc8cb50e2a1efc67f919d18f20b045508aa50f3e034c31b8d210a96134c3078d11048e30d429387d10626127c9e68d3e953f1ee465a8c670f7e33fc1608aa3153e4bf43aa879f0f0a329cae48d20a5430fe4abd4ca789a617fc2a5871508da1fdc3288b0312ce446c49d893923ee45e44b5891721de13ec27c873b0af2099425e80e502be329a8cec7b923390b063dc82c117360a0c63c919d87f24b145ac42c188064bf43dc82ff0e4a1efc67f92a11a421b8c1408c6705820b14106809f2766467465a53b388da4f1490752a18f724ecc63c83f90f724ecc63c878705024a829d9c7b925fa0a0c5608b9aa72b1a9c5a752fda5fa20c497e87b9106e351297ed2fd16a620f49ca53b18d4e260a9cac7b925fa2d629c9c6a721a94e2e30290ef23ea202297ec7b925fa351c41e8d4aa5fb1dfc21452b5ab9e24ea91fc46d21de1d64a774d318f0a5722633c7bd1a62319c91f926f906234da91fcc670f7a34c43bf883d1a5e46bc3168b48a3334c4c9fe85aea2df1d8c3845097825a316a727c0b70e6258da725c743278539063c2877f0c3e49bc9e14d319076319a67cc72324d933c64198d3099db1084316882699d318b42134c678f7a1ee46748d3918ce4bd46134c678f721ef43df8ced1a6a33a469c877f025a24f46334ce98f7a1ee441a8d348c5f18bcb404ce799d233e43548cf0990f339c6434e398d5a1a9c69a429d853a13ea653d4190d852c0e4b393c7241d0c861908b02993f1494638c4c3094931bea7e959e98d703dc18449918126068a4c7c12f0b1518f62719198864318f44c8898f18d60c84638862d235e31b63bf880a931f5b0c4c78c70932318f43908c6b107e31b231ec63d18dd109e213937a8c7b20ec636449d8c424ab224cc5552b910c8641a8c6c848f05143f1863d0ea6034c211911503d62644190824d048e127491f93db0b8a026424c879b05d625b41c9449d82ee01fc26185268643108c31e916f0b8654cc24e829506412646069875301ee599a4c7c83318d926262eb855312f125ee04180bc91a3131c01e804901e2456a372cb5d10762d6a2b4c3fd2589120eb6980a117aa0bb4372421181ea0c220f2d0ef08da4f12050c21103ca02843508401177508460f280a10d4220fc18683e10f4a0e94200840918ee2ddc8bb8c69162a1aa410b86a518e246b43a088c3236647dc9078c4083cb20ec05083e10f4a159c1af83b5074a1a843e58c7d155e2acc5fc83fd173e08446f681e51a4a4ad40ca95db19724f7c66c8d15117e15842418d390912194423682171c824f22241c5cf0f4a159c2b4871f0f0a1e342b086772a5a120c4a48d43098e425a45fd5c916b915a635286c513221fca0f2cc7d07fa2e7c1f0821115662abc1d281e50b9a1fac9088d390e3e22fc65c85ff1c9642942b486cf0d9a07ec0fc807e917f193c0fd81b503f24dfc28191b30d9e2ee20f2c7f90f4a079465c88bf0ca2194c69c93151a8522fe1d287cb277a26249f641e58ff20c343d283a50f9617fc0f28e4f1c9634e448a898927921c7c2b987f3041a57c22b4c7f90f4a0e943e593bd26024f2448a8989127208344b3860b0c9a57bc3f942118a96152469295e91a29028645f883b17f20c345598aaf0d4231f46f6883f06be0ed43e5929d1a4a48dc2a58569197217fc0f28d390e3e2b0455786a118fa2acc94e8d25197217fc269854b246e0c3455687a50ace0e943e58b9f07de1c7471a93c926024ef4106821111fe24e445e959112ce0cdc0bd811d25621e1c33f846512924c5c27c907b0142263a2b4caaf0d4231f4559929d1a4a152c91b830d0f4a0e943e59613173e0fbc71a9081277a15a445e83370ada4fb245fc8bf10221c8437248bf917e0c3435087cb11a2204437b872112f6262e41f8c7691a32344408872106e1234627687f9100a204439088d0917f1e9435087cb2716441c88f8c41144a28a4653929d170e194464f8b7d0ff2152c3b7c3ef0edd15a64c588bf13120c343d28e39066e15a497e538b8d422eec8b98bbea5fb38d49de488b801e222c0c052c585260624afc52b98e4655843cc895f24d94ad60ca92b4a2170394a3a510987f204c43df92ca9a1b0a4c95c49bd8a9a183488e48898c1a47823f4c71f2c5e1b1488546df8e461daa350c83506261fec1df87cb06be20ec20783a511121b7c1da8d0d0d422abc5fc8b9f08160f8c3d39675276a551471a8d3911aa10ac4bf87bb118207d49c583371fee345408c89bd2afd1b7e44483a5081e20ec41a8313025a1f2c19492c50f7e4bac6f68b9f2d360f949068d1511ae235445b877b11920dbc5ae81f52716441466c82391a2a1b7c3d187e91a721c7c4c18d430d8a19dc94d95288dbf0a0c3fd897f0dbe4bf43288d43254634e4884962ea717151c2a6933fab923492975c40723214b16b2e8d02911304b441a8ac11111343641a812d0d42340a444c83f107635245678d0c845b100c09892c5045a4bac23d8888a64303f49ac530389a625aa951c25927154a0e38b9654a4e71fe4b1f526d9006) (ReplayFast.packedGroup 6 0x57c420549c5955e27b44e2921cad0353ac1ee4d5b9c4e381414f8d5aacf356cc32c865f2cce09d417f8230acd3113c71b5667ab66599637c86f10ed545ae32c865f007609d48b58230acab196c32e85b5094959462c1959eac9b1a94ad996418df21bc43b3563f95261aa45535615ac2a32dab19c6a52c2756ccb05c6f90de21d92b04ccf70d523402afcc78b0f320e4c168934aabef06c40d29052abe31c0437895ef85fe0b0aaf4c6f12c65573e69c8217173d470e32f865d238551ae0ee946aa80b1bc4a0255cb81da01faae2c30f07d60cd2adcc6f10f0606d440649798cb619744bc55b38de21e0c4058deca387063c8e1559f898e5382abdc1ad025606dc82955698f161e6416b82d3072111162228df31bde10fc6f555678cb2197c158956384ea08c2aa8c21717312136141830f089610d44269238aa9f0c3c3d88283042e48e49128334aa8b1bfc3cb86590de219743c184c70a0e16342445457821a515aa96c5b50a4954a626586d4aa43548441d8d42aa431aa441d8d38aa1b2fdc5f486a917dd4bbe41e8cfc9bdb4bbc6f68d4aa5df20f497754fba8ea2abaa6fccfd1a021ac467754cd8312558aa3ac83b154d2a8641a8831154150663bf878524452d4e3a2804f00922d4aa04c54d27754fc63a487d92be54fb62b385dea7b71d1437a8764a5c3130c29252a78c52496a0ccd54d03325542935c4c327fe16d401484a08247048c005821aa447012c02785ca931b49ac06044ff8e9e13fc4c6819c9a8f20ec1cb4d4586d208fa697c10525c131ce02794cc97e342c47be856f217d2e5e0f7864e96a71364294439796a6351c6a292a718e62e5c1f183e5072d2e5e9538c73082234bcb2e8b8717e24ed45cb4d2f91aa230446b88b7254e31ccb2e9177170e2fc46978b97061e1ec41418217244648e2953d2a71a8f5b0c6a352a79a8a0f6e20e83da9a8b20c46a24397972e0e5c5f848278c4a209a925c63b0929146e26a89bd2496146a31fc63f2701471e18787ad238d1a3e3e9868e903b07dc40086ff09d2582a3e6c7cd103926363c685f110451de6128952a8eef440490947738a964a9a3b8c7770ee21dcc3bc898ca7a3196c32c86d6a79b26748fb9168a7931c543d4860310114cfe351869f08ba54fa1dcc27f07710c8e13c8230852f0c8c14b83dea5fb136c67c52fb83ee0d6c1ab827725994ade23d85908d1f1cf43474f7b811a00b2573c8012b89261e0fb803b00720d623dfc1f700de00ec01c806d2acd1ee657e812d15cd10a67bd8571215d091e39e898683ef1efc123883b03ee1dfc49e8247256e10a43dc8af3025a2c2295bc42903ee091c3dc877f127e18b46768427107620fc8b04ae995fe04b457450e9a1d230728b0cc31025a31d2874c12d18ad1efe97a81f68cd71aa44c14429a5fa1ee43df877f03ee10a459841f78f7e19ac3dc81f718cf557468141f7848e20ec0fb4bd98c1617343224979898a128a3dec5d90c8107de0fb87b90cd62d72326c72525f507de33587b90f0a4bf499f864d0f7219ac97e8c3903ee319c3cf87850a961ef465c8bd90bfe49644bc8d148f7b19ac97e87b921d2193461c87bd0f7e1e1c0fa864f2d22561c31385df00f238ec0bc816d2b721b5a326c66b048e1ee4096864d107631f2326c24710761e14ae481f70cd6091c63387b90f3e34942a5916119722a7c2ff860b24b207d43265161a1d21efc1fc81f50312193c32581bb2b0e5aa2874c66b048e1ee497e8dec97b307dc63390ef12b2246c236866b048e1ee43cf87850b9e152495b92590bfe4cfa48fc7070a0107de123883b03ed240626e88bf8e46140224dcc7d025a30e20fbc7bf0efe1ee463382470cd61ac46a486a50d52350c8fd87411a061e148d98cb90eca1db437a890105a64f2466c891f03ee345430688bf1a4907de3bf87b918ce091c33586a91a862f643588d490d4a47ec3b6826f155e2acc24d8b5d03ee458248fc77f0f72319c123866b0f7e340c3548d4317b21ac46a487410f7a4fe435291b319721e148fd96b71202247c8a090e8923f182c48f8d150c362a7c69253c9a60e14ac68a860b123f173c3e4891e920317fc692890118fa04b41298c3897b31aa43588d491a861d045ec53c5838a537a97ec83b048d4676129851ea333108c8cc51318196149a653c7450a492a8e15480e3054d25e62e68978953f259c88d893b0fd647dc8774901832a5934940466b906a091a165c74705fe1b7a14ec6eb0539091e12388310cd60b2c63d92a116b50b2e3358c67048e1c4c3df879f07ce0b2c4808d011a4618042a58809132e466c5ad96910c1618ac88e8cd6920320c4123451f8e0e147c17742cb848e20c497e87470cd61ef43df87830efe240465b872309ba46cc36f91310a0209f416593f90992267e35186d692031efc3358d0125fa1d1c12383e718ce1c4c3cf938b0d4a240414196b7173924063cf8c670f7e19ac68082470e260f9c9c58605101226744cb91170d4a1fd43288785120230dc9bc8d41033a335c39e95f68cd71e7c3df8c6725fa091c3bf893f0e864f0c8e091af0c1619aa4b5d21f0c024562335c713165e2c8c59f921f0c0224ec42591f7133e20241f083f30cd62b12123c7b9048e352c3bf842916b11f4636b876c893b152c23685ff0af10b063c2877f0c4e172a123c2c10f724bf46338785233a))))) (q (q (q (ReplayFast.packedGroup 6 0x501461c4483938a066c161c83b186d066e2419405058637b40cd9567270e0bfc9ea960b244e132c3274483a80a0b0c6f6819b2ace4e1c32c8da71c7a390c17f8b9d2db2120a721d3870cb2196ca9083a51ca138f669c883b1a6d369e4e2819b1b4e0fe4ab94da78586489c2629405270e1bfc71e8e471c860b5c6bf95110a22335c41d8cd893a7196c32f826f04a9204e737804d0df21c0420e91651cdd0b0ea029387138a1be4380964d1b4e0b0c21589d310250b0e0cd82c309070fe42418bf69cdf1e64b4b4e55930e27b270ec83916ad274e4e284451ab50b0ea02819b270e196432f832913a60b0c69c8c7d07fa08d4b6c8b9e858750141618d5b8df21bc43b38dec85870ca40cd9387138a1a94a0f82c307fa55ccaf8940d036a356a161c329280a066c205839d0585386e01c865f0cba024c083802c9b4f1be438082e7088a39da4e9c3bf0652274a161c7010df247949c389c50de238f4728842b283e111416182e9006e076c99849d3a70e2714ab9940d1c7a07d42154813adaa0ba2222c65b0cbe09cc12a419b888a39549c38e371026274c0cd921d2ac5066e4e29387033638dc40989ed2ac5066e3cc870107ba38dc409865b0f06261c1aa83570336448cb6d49d393a636fc9c38e37138a10ac0e4844f1be5274e4e993871c6e27143cc86590cb6197c3c183691c360954891827306aa543473749d3a70e0e7471b4813809601349884445a70e1964378844513a6006c032922d13e25104099881315660fd41f595ef141d274e2228da72576274c4f68b6707ca558c5dd49d387de0f8c4e9956316ed369e6d38aaf17f20f8cab18c7c9b4f0fc41f983e713da369a222c9c50cb61e0c9c3879906aa448c37c87010cb2197c2228067009208c41748e13a576193617f8dec888b4e1c3cc878306ae1c04a7583dd088a0f9c73a8e130c9a370641e8c76888b1e6438094eb07ba271432d8783270e0d5489186f91b8231f495d913b088a0ba417381cd08553706a7587830de20f9440693870f32261c3c193ad22f6271432d835522460d5c37f87010de22e7c0579053058a514c16b8d2f1c7a38741b48dc0a9d74e1c3cc89870f060d5c083917b138a196c1aa91230126271437c870129d658cab6dcd2f26215b661ce96d7842e3812b6ac1cd28194c466df83691c35126e24d8d029c5720e46804e098c4e34ba6afce6f1cd238247158d5f1cc213d414f875d26215b4e32c86f10cba1e0c31c920109115b3eb678e84ad9b5b346fc56d18a1a454ab67ce950d123882b66cde90d123802b64c1d905dd5b0625c84bf1cf95ae670594631c3d5ade32d865f27dd5aa66b18d690ade3542b4bc19b2ac15a06626961398321a846805387a70e584ab2fc447089237aa0cdc197033645eab19c18708560bbaaf7c7010f321bc41ee81ab2d2d56ce9778d02aaa334ccaa88bf2aac71c043cc9680a83b103c505538b83b20f729c3c65b0cb209fc4e293870dad4b6e8b4965f276948ae265922784fa4f4289dc6590cbe558a6bdcd6309ea39ea4e2d4052c2635ec4e295b30cb2196c32f827f284e1b5c2659665265a1e643c191250c9d384e01b87010f32501c1ee8e75015e04a48bd4da78df21bfc3cc86f1177627c489d8b669af7197c32c89c5244e35ec1d78da704620d1c32695b29b4f27149138d7b075e58cc37f86590de2196c9158da72676384c36b84c90a0a4b6c5cf8c7d19720f946af8e5909e2398296dc6ff0de2141473a8d5f1cb239842789241907632da73ac3e707e62dda709cd6f1c2639bc1518b9f07ce2dda6d3c9c5244e35ecad987990f060d6c6d386f90de2196c3c18e75271e1d9273ac6f90cb2196c32e84c7290e46cc2424da7a44e35ec6d3879725a25514a704da78f2e489c6bd92db07c227141d796332b661be437f86590de2196c3b587650a0a1b5c0348071271649041bc8da7087a50740fa8b5d1cea2cca920c78b0f2e1e643c8878324820b4c16b8398a71706a4327522ba44e35ec38086f108060b1a73ac7ab107634dc65b87132715369e3cb87830b1e39d46d38c669af72714b1995b30e021bc4a0894272bde102c6bd8b5f1cdd489ead9878b0f32105c98d922b244e53ac973d20b13a5489e3c58799082e48ac98d89c52b661c0432c92e7032a53ac910941113da2abc5458a7d144a085c913541d938a58cc37f87970cb21bc432d87831c02355c6cb827f0dae13242658df70b1e1414a0e8dfb09e2323ab4bc2c72cf3275c4e994eaabe320ec5ce49c5938a57c4a0653318f2e1c043cc86f10cbe197416181b7015e06bc99855f1938a57c4b348def088637cab34c4492cd157c6ad982ff2cf251543cc87832be2102c4c38359035a04a40db956920a557c61f094552c6656cc3cb87010cb21e0c20b931b25ce06b4a759221007a2abc4f68a8b144a16443d687132716295a4e2d6792b66599c17f89c527aa573e0d4931aa7ab1e643c1840b03660d624e2d5b32cce271417f82d12cf21c043cc878306aa4f546bd8b5f1c6e10dc72a4d7b8cb22e7c5fc8c7d07ca573c70449c58f0659e43cc95b32cce1e2c1c8963328aa57e40b483012be20d5407b835f05fe55a4a7189c500fe35ecb42cb5f173e0f9463e4d7b895635ec7378e091c6e386c6c18e61099600cc13181fd0476037c73288a902ca211aaf8c7990f0606d40d98359082e) (ReplayFast.packedGroup 6 0x358c6fb81b5265a369c72c8e0b07370a6ca254379919639ec1bc80eb01be38b41698d8486f30de4b5b837d1b86054c1bb8e710d5600c48d38881138210ec71643798cb2197c1bc888110d60e6c71682d31b0a25ec0618d630a1a14449968e791c1625e41328e8287375adc1bb8e710cb20984705914f068e10bc72c423b90fa08ec1bcc8cd2d6d08ee70f83791b86054c1cd8031008a232c427823b1cf603ac0748e2d1bee09ec96648cb8956196432d88ca9107111c72c437991060de471648839c3e011401886f90e02196c32e82f104b60ba44ba888300ee032c07784a31bee39ec73c815b2851220e0b5823b110639c438086f905e20ba40ed8147004203540a689751c3e096c022803113e639f40af884f097639ea4f9c6230df21bfca96497581d639ea465d4872405220e1bc86f90e021034173437984f605ac1dd823b9c3e1e2c37c88cb06f239c411d89748d1303a40f8423b8476056c0af8df70c8639f211dc3791ce20d7c45580310cb2197c1cd89f31d06220c44e823b03fa382c01d941104ee08c41a392af1cb21a246c280dd01b236ea344c04b0cb61974a2b8ddb07820c843448e790a4616f425449f399e205ac025835f008a22ac4f9827f0cb2197c01d807f095639ec42780e501d636ee6b1932d1c590e6e12c825b04be382c7168e832ace0e6a678c16b0096196432d807719e2096412d825f1c1638b4741916b250d33c606b8077008a196432d884f1106521c74149f3a99e382a465c35f10fa232a4edc5950cb619742cd85a31cfa31c473c49c184f6196c32f8255119b0df41af88cba87a370a44ec04504be213a355c0450086387c1be8dc28737046472c84491bee05d48dc87990cb2196c3c1835b0da20bfc89d401b83960532001c01b073633c4355844f1bee03dc0b780028d5705840b281571bee39f46e1810500961e2c37c86431d02208c094881b1ce20b5c32643a3808a382ca1f81fd24f90e6e355801b0072097402286ff0e02196432f835f06d20d8c6e18e7100960414697917b1b76076c0e9809d1bee36146ed932d02c22274a2e943f25ad000e73d839b0f32196432f878307460ca400180e901ca37dc6b1932d036a0d52355c39b0472196432d8cf11196370c9a58369119a3a0c61286ab185523362559226919712ac44192271d05227606d8e168037006c2278df6910712acb6084b3075b595473c401b873610b41d683691b8636a4705833102ba05a400d442d8f321e0cab3835726910eb66d4815d1c66097411c80451c1607f4198823b115622a444f88cb2d720eb421689f3108e1adc74143a384ba4d2470581fd047622a4a1f8045074636a40ae842d1382211a1d1d3491c16113c6fb889d04ba07f411d88a911960e8c4418dc302ae33c41d648838f2e1e0caac91550bae16221d1c44f1bee0e6c1d18105038e23321d1d3491c16113c6fb889d04ba07f411d88af11060e6c11c8dc32696055c09b89db02060e8c70d8dda8747227473d842d04ba01141d18e05003733c400d4e0582ee05bc0b48e7d1b5238cc6e184bb01fa491a44ec3292692382c198889c803703dc216801b000533c667889f3a44e132c3f78e7c938312ac9139202919b39ec37f86f1036219346b185071cfe515427a89f2874705740ab8da91b8600e40d881a5020a2702001ce7b04ba01141d688cb119a22a411d800303fa469c7059203095e00ec13a912b1cf1006e07b825d008a0da41d18dbb1b86004c00d80fb020a36a4719811f10ea469c2559217240510b612e8e051c1607f42268e2d085a22a411d83631ce20b5c6c280df1cf510b62278df7085a361406c8d630886384a6ddc35f06d20d8c6e18e7102d207240a3489d865a36a40d98e58885b113c6fb889d1b76232c7028e0b00aa097416b8e7106c610b41d68e59066206cc6d44dbb9c0a36ea70bc2d71b0938167028e2d01ce038c21f8df71ac6384e0da8e589c0b559c2218e589b770eac705932f053639ec0728d631b4e037c6c24da78dfe1bc46adc501268133c63f68e82961744ec14d80a2938b020ca3c8e7a9383012c82949759d0220ae415881b0251193601c95f687f712ac3788639072e1964a09819b1c7246c46af42c3906233c469a419b8d521a9c1cb412987f627144ba819b081a1be4380864d05de2c2c09482c3270e1e6424189c115be0f7c1ce94571b760dac70b4b0b8df21c044c3464d8336103437c87010c9a261e024804d05dd19360cd82c30c9a5074206812907f64e1c4e286f90e02196c2078bbb18fa0fc41ce8e371b4e384c17382eb1c4e448c21c9331038e37ba326c19b081a1c043cc917482530fec0cd840d138a1be4380865b0252448c173864d227504a61fd89c5025225d622289d31ab504a69c387990f060d644c382c30336103437c870105ce0bbc0248e1b12ea04a48bd80cd0907103c58543fb83360b0c1fd840f1c090fee95d819b081a4e1c3cc86590cbe0fec11a84831caa204c56f4e05833610dc161819b081a4e1c4e286f90e0210f421d8b0b1bde389c4e982ef1c2e071c1b58dba9b4f2ddc32c8c69270e197c11a96d71775120e3808799033610341ef82c3270e120cb6c967889071964545881316990b0e4e28483058630e2241c9c52cce196461493870de21e0c95d8b6b227620342418e05042e101c5d34483886e066e0cd89c50906)) (q (ReplayFast.packedGroup 6 0x10400187010f321964378865f163e331c32681a72b7206d40d883dd1bb236546b1967b255235eca709347046a373c5b0c33317562f1c1f68b609af700f432c865f0cba01a403e84c9098e00b41188de51bc203ec6e7815f0ada09949ac4d638f2e196432e878309121214263858c8c9b1bfc32c86f10cba141c244848500d25514095864c998f373466380df1aae020c27a95ed0149331e37f86f9017614a406f8041007a1964378865d0f0606ac21781af1b2e36d4406815301fa331c521864f098e567c24285670bba02d49ac825700fd331e0d78cc5900e37ca58fc7970dfe05ec2fd8089091a1be405d8529095e037c01e86590cba1e0c6b184ed0912121403484c9098e1634a3b886d1226150c58f86030cb21bc432d87832af604ac406864d199a35ec6684b1f8cb2196c58f8cc5198e07d46bdc6a71c01358e257890b81be242a6adc76b0da133c606f865b22a61434485c53d017f02fc4854b0b9062330a4e2c6f90cb21bc432d86d1244e1daa441c00b0d573a4c2888e8a888b05a4987442f8096043435542bb9c0237f46fd86f90de210ba005c5150a2e3a12001c0031b5211146ed800b034a37da005c8831d0211146ed82bb1b0a000c6d480db035a06ac72c8d630016020c4e289dba69e028a441c0031b5211146ed81ab13b5111615d8d8511061be437f86f10f06111432194171bee39ec4058e790a52036c25794cb0a2221b44898543107a20fc66a4445888a192a4edcd63057636144418e7f282e39ec6bd8e7910ff144443f42bb910639fc0018da90092386c6ed82bb1b86276c74086431bee05545858d631af650aa585ce7b1106276c74086431bee03a402480031b52386c6ed82bb1b8651a41af86f10f06202c37f85010f2e17ec73f80390f32197c32e808b268200b4942812b036e232c72c862d03c2201c0948c071ce1276e73d89db01d22c2a4edc2bb1b86276c02480031b52386c6ed8d09161711146fb42bb9cf601240018da9110639fc01c8105057645ec74080810116358c6bd80e5014a218c489948d1cf227ce26196549197232c4e08b310c062ca24e0c5ff0c0a2d02465cb191626180458748838c9e111673f80031b521bfc37881b1036607d42848e592bd235ec4038b18885f1d941d6c7eb0eb20e5a1cdc78b0f2e012c02785c686f3012497242fb8dfe1bc428042bb820a51aa0a3c1dd0b8d04ee0248e1a81574734a22400b85360a8c1508e0b227638b2001c003015638fc08c826704c638b42168e0a800739ec0558e3f02ba000c6e180fd0276358c0a3811f10ea002c45180eb085e38b470f95f913a5051e0558e3f0cb2197c1948331065e382c72c82bb046904ee0018dc301fa39ec0558e3f02ba0464072800b023e0cc41bc8e0a801703f40218e7b015638fc0ae80310cb61974437887510f6469c2559203095e39e4252859502760d7c1b484451c3d000e73d80ab1c7e0574018804b07360eb443a800300163614020884f239a051c70583310556047c6ed80fb05f61aae32f865d006e3dea0a3ce7b000600c41cd80ab1c7e05740058d850082213c8e683ad10ea012c32f865d0076051c194811f01f603fc0168ddb011a0bee6b189c129a1051e0558119085a38b40208e3f02ba00c432c865f283e08d4741829b05f5002e73d8003075a21d41cd804b015638fc0ae80310cb2197c0a38e2d0016382c01d94571bb603fc08f8329065e453ca0f82351cb2387c741829b057622746b191cd0475002e1d68875028e38b473d80030736012c0558e3f02ba00c419882ab023e376c002800b28ae213c01b889f1ac60a7c10c4147809602ac71f815d023210b470583310556047c6ed80fb28ae07440369569028d000e0558e3f01d6037c7168d8500061aaa1d6ce7b11460eb407580df085e38b46c286ab85a6387a1d6ce7b073602ac71f815d00621be437891a7008e01140208e791c3e36141d684c3098a39f474182d30fe238b43b4875d072d0eb60188e7b073602ac71f815d234e011c73c80050cb6197425296550b2a39f48f6856d1cfd0e6e25584bb095e0eb473e4379885a1134716435d853e08ee04280e3014502ae1ae8e2d015611446fb40ab86ba38b411d889f06f2387c21791cd0156358c0da88828157027c1cd89c101550e6e32c865f05360a7c9a18e0a86bb08ec44f83791c3e10bc8e6839b1b0a0d746b18083119637dc051829b22761aac70548cb873636141ae8d63010608ec44f83791c3e10bc02288cb239a00c40ad8b0b1c160964a62435d8736361411d889f06f2387c2178045119600c432c865f265a382c12c835d035e376c04481b51bee056c429886901790d7632f8659265a382c1cd827b06f2387c11d889f10e2046437c87010f321e0c72c835b0666512c14d89f3011a376c07f811f02a6370c1ae82ee93e71bfc37885012b352336199811e87471bfc37882b71ab50e6e1bc8e1f0476227c21788cd11960e6c6fb815b074527066bd8e7e8747382c12c82d71ce20e8c1af836b1b8625d60b59582919b012413d823b239a196432f803b282208c499683290536358c9b2944502a6376ca2b8dc2873708ec44f83791c3e382c1cd8d630d571aac72c82a328951aae6b1823b113e0de470f842f239a06a46ed8e7f1af652aa1cdc1b51b4e0e6c72c442f9cf6196432f80eb01be03940748e2d1b0a) (ReplayFast.packedGroup 6 0x594432d94cb26725b446d5464d8cbe1964996800316c259443558d991b5a11040d7864d098e002c01e87970f32012404582d311a245ec6cd8da1022e011412c81612caa36ac466c4af27391aae0018b612b3e159c005803d0d560124045917b01f65182355c441035e03d432f8659265a000c5b0959f0ace131c005803d0d56456c66688cd13ba36cc32f8659265a000c5b0965101ea00f4263915b088206bc6ea8ddf0f321e0c1ac86f90dfe196c0b6965500fe14a413e826f1ba237746f285112899277607f9460919b002c0ad800316c2567c2b384c71afe35d46c48d791ae6098cb2a8d87008e12bc5d546ab8016056c0018b612b3e159c025804f198e52840018b612ca2358c276800b1b8a35cc25786aa888303d432f8659265a000c5b084c72ca2002c01e86f90dfe1e643c1835b08822334468915b13a6012c0278529198e33346e28d731b6e36fc288833313b93336005800316c2567c2b394a0998f002c4e9800316c2567c2b394a11b8d32ee25791a6988b12cc8d34beb85ae39ca466d669001511060018b612ca203d4263800b007a3694466804b22b61102466c00b00062d84b288da51b262334220c4411b412336005815500062d84b288dad01ea358c27684c7007a23448ad804f1b5612bc4664bc38cb2197c712932d1c052f060789264975703fc9ac4b9784fe2ee25c7ccdb19bd2a0632c865b0d621ab45404b81897614f48c585d096ff502c00548558b3a21525b0cb9700152c7e177837d03c52c2e6bd8e889473579ca2e49d381d25142466cd711b5636b4355c5111129193601880331b3114fe74c945b1d1910b60458093037d0aee6fa8de705a637a40fe80fb1b2e1e5c3cc8db5022e0dac0d7939b1be621bc46640bf809200f437f86590de219742638179090a572c283400b8016000c05f82bb1aed0eb613f914285770aec26489c4857737ec024803d0df21bfc378865f0cba380415d87650eb25944263959f1b2e358c283856701da022c01680fb075a37ac4688def0fda0e5a1d6c4ed1bf6380425e86ff0cb2196c07582690a8a243c43988f5024a04849b5815102ba36d403f8def2caa09c413b96cd1bce349c361821725522e3a0e2c759282502fe00180bf098e44f4b288d632b3e00f437c86ff0de2196c32f865d0a0e190c2eb8905132614940e4804901164d340e2802c83931e2c37c882302522c2c6c741c58f2e1e640e381c5022d02fe00180bf0992072205fc0030c8a1bc437c8765017e07243148129075a50cc72483fb906e0e5a1d6c1c900fa1bfc3cb87990cb21bc432f865d0f064b442448507255208c489241c98dfe1e5c32c86f10cba1e0c0e44233838e556205fc6ff0f2e1964378865d0f0602fc0e4d4e1090a16340d88506817f13240e480bf1b2107260fd81f5269a035404086f10df213243b284ab00fa01a40fd96d3007a1bfc32c865b0cbe19742839545091206cc098956327a608cca1983091c92357c1fd8b5f1a7d02fe37886f90eca362c1d68d888017000c37c86ff0f321964378865b0cbe19743c180bb017e14348a981c90016538424494b52b3e01f41918507236610b495481b504620d6ca198e4928822faa005c003017610b43cb87830b1a196c28691530016190c35543239d2a144474641c98cb614348a98df90a2237ea05fc003039202fc6fc86590cba130424284ed27f2196c8a9804f01761be437f87970f0637ec29594171bfa12ec191858d280e33c46e643238dfe1bc428340bf8176000c37c86ff0f2e196432d865d0f0602fca5a832313a6454a191c003017e02ec37f86f90a52196432e84c9090a1c043cc865f0f0610b4954864d1b560c8c0d381b52b7238348928e5d07ba2d8205fc0bb085a28e405d86f90dfe1c043cc86590cb62c7c2948e8d198e358c27681a7016e06d4adc8ddd1cba0f7429f80bf19a20c841f68b808a7f33345bf83ed188902fe25e80df0d4e02fc29f4b1f8df21bfc3cb86590cb61e0c8a993f90a56505c2c64a3981761be437f87970cb2196c3c18e8522a64fe44e9c52b282e10b42c641c98176000c58f8dfb039210b60d8864c83932eac74a84b3091a1be405d87011b5a07242168175147203dc177803d226e274c263835f06fa3a3c6e38dbb19e528e605d86f90e020baa216c6ff091a1be405d85290e020bac7238dad1d2a1e6432c865b0f0610b4707835906622f0c5e086a9178907266d686ff0df202ec29487990cb61e0c0e482d12d9e28e4723842d1c1e0d641988bc29473196c51c8dad007a25b42638e8f1b4e36ec65d4da78f2e1e0c2c641c99d2a010405d8e31288609a46d38da91d1e057c6dd8d8526b2371c07d81c929b136ee2b68e909b53567c2b38d851b8e07242eb93349b4f11347234d8582a64c820c1c5e50b46060a5d5c48d1b0a036432c865d0992121405d8baa9b0b123405d8da7010636126d3c0bb091a196432e84c9090a13b40608867239a02946c2c6590cba13242428bab8df21bfc2948d670dfe1c043cc86590cbe1e0c95481a72b7206d40d8832307ba0d6c7308dad16c2383a58fcb1f1bfe2c7c5d580029af73a5c2ce8dc897571bfc24686f9017614a45d5864c998f02ec3264bab8dfe1c043cc86590cbe1e0c0d395b9036a06c41ee8e691b62358c95493450cb2197c11a8b611c212c7e37f848d0df202ec29484af01be))) (q (q (ReplayFast.packedGroup 6 0x34c00b803b007a12948d1921b0dea1b6433d43dd8a0a0fb403f80170a3e129443b80d307b921de468860b21d60fb403f85050a3e21dc45d8a5d12f3184451648d18c1643ac1f6807f0a0a147c43b87f7002e129431e88bb145a297c53184d108da1c54467920b13922344ae1895124e229a2468c281050657f44ff48cf94c6297c516803d0daa299429893929177182c87583ed00fe141428f88770846184c51a846d146e005c2528567007a22ec2cb85df147a1b5c35490d6917711b401e881b219121de00b84a5007200dc538887714fa07d40c581b890ef182c3068a4501a6149a28fc423002e182c3a685af04a6550428f91a28a0b0fb403f860b21d61412415c7e303ee0c5457347b5905e29b2380c46d21fd1aae54c8839154d141628289c28cd31ed4b5d464d880e171a2adc4090ab5171e0fb83152c95156e144872f288d14f62818a248a0b20d44dc4441906a29da1f6c60b21d60fb4024804b1386108c218c1f503d510be02680490e0e1bec17743ed8c160fb42178431084607b42208a2f0c1e062c51944418c2620d453544319366184c4d7442f809e0134025860b0fc6172c3cd855b0732108c4d7861113690fb6027804907bb182c29343c1947e20d45234379a9a21444af6432589825aca0cbc197064a55821a7c02f008250ba161d35105550af60dc81bb057a02e215dd1550afa16143ce41cf8fba47020e6c3311efd04ee38a866880af20c441a8bf48017002c0fe800308ca1bfc38087990de21e0c02b81b1035606dc6e68dff101a37cc1ee813b1bf6140406f84ef1aee331461f83c105ae37d209dc00b00ae07f40d881b72cbe37ca02bc00b03fa04ec0d381cf03fa015c15d413b801607f43cb8799022e04ec15d87970f32045c005800308ca1e0cadc859105861e6438081b507ba1e5c37f85fb000611943c185910276196432f8d71069e4cb40e6434f800604ec6c68571036a360cadc80370f32197c32e8783224a35e419989e1175a2f2c5e9802d07da180c05780b116f10b0e06f87970dfe17ec00184650de2140474881f511950aee6bb80df1bf5015e32f800b0cb24cb40fe805500ae1e5c3cc813b022e069c16b82ba839f37ac0758dfa839b510c6be413b806e197c32e83788017002c09d80e301b203940fe878b0df237ec6c48e310c863a4c411812910362faa09dc00b01ca000c232878b0df21bfc3cb86590de21e0c09d85c70b8a1894311812912f2141474a880b0eca1624161413b8276002c072800308ca1bfc37885051b8e3a14747859d1d1e000c23287970f063a442c484f70ad6320a09dc00b01b2039402c800308ca1bfc3cb86f10cb619743c19401095214146e38d891d1e3a542918e930b3607341a78ddf0276163c6d6856f171d073637f91a2801707f43c586f91aae002c6b281cf1ada359c06f8d4f039a002c6b281cf00b2000c232878b0df21bfc32c86f10cb619743c185051ace03ac6ac842f09861294411880b0bae04a49138d6f0eca0b0e65782c2885f000c23286ff0de214146b68d530f161e5c32d865d0f0635a42e2859b280235bc1a78d5502765aa42c78b8e869f166c0018659020650c459a846d1621073e0fe8d570006119437f87970de21e0ca0b8d690a1235ac2c48d6709de15ac06f8d4f039e2c3a0e6c1cd10563582005cd53085e0d3c2d18d5101fa000c229800b0a1e359a1a7c42f0006114c6a981fd1aae01542328d6d1ace190c6b596a91ad213bc2ce834e885f354c0fe8d570862168c2ce842f1ad910c600184531aa6359c06f8d4f0276355408184311ada143c005443183fa355c02a80031ad64fd4217c6431ad107f60fe943a874722ec4b941fd81d221dc00189d308ca0e8c73082d7086239ca05fc1fd00b2015c45788a5128a08fca3183a10d81002e02a80590272220447b84908007000c2208b7e80071bc446888cf00062d84b288d630dfe141c35580bf198e14f402384af001502fe2208b6100061be4380865b0cbe095c71280bf1dd60952005c00b0c9a056c0018b612b3e159c5d58d851bca10bc6e54cc78d563334257804716c205e4378844111a2233c00196511ac61bfc283800b0c9a056c276959f0ace131c01e80b5226e2f0c5d58d85198e374c2178db8999b1aac5b081790de2110446888cf000659446b186ff0a0e002c326815b09da567c2b384c7007a196c29e80b5226e385466385d7132638ba29ec64d00062d84acf8567098e002c74696550a79331e01884bd0eba1514487887328f91aae5b081790de2110446880032ca2358c37f85072b3e131c01e865b1c623a5413480b5226e38840228cc709661aac7424cc78016000c5b09651119e1bc46b186ff0a0e19340ad959f0ace2eac6c28ddf085e371a468c6590cb61b442209664919f1104005887781d2039c71846ab8bae264a326c00316c25944005844108a23672220c00316c259446b186ff0de21104283453da942372a220c441035e03d432f8659265a000c5b096511ac613b4acf8567098e002c01e87970f3214f407489d31d2236b47078ddf0092022c16988d1012245ec7108e4710ee21e408b8331128605b4303807f0bca09f47498e950b620774467835f029914f622081af00062d84b288d6309da002c3558dad1b2a19346b88cc710da475c489888d03e2017429e8cf10a2236aa663c00316c2) (ReplayFast.packedGroup 6 0x164c009803708da01bc03683bb007600f4035844113ce085c811406b807200ec2038352806f1574008883514a1004e2ae801314a219a452780110ab6589432689c713fa277c20893d8802701bc036806b00e2068400880130c9a20d43348a8513ce29dc5818217002f156c4e640138c9a156c037806d00d601c40d086690aba004400980170b8e1874310861b0292177caa086d7077a172c01b87470e421d9c405877f0f0e0e4c16883948b9701c4334855d00da177c2e545eb8e421d922e5c06f00da0ef4b2780710dae26e43f787ed21cd00de01c80370b9617ac27b856b1d6517ae0388017094200e401e806f1f0a3e0479e859d119d172e01b803d0ae215b477a84f521a1171e334806d007600f403783bd0b96171c41a8571150a27344f382172069172e01c803b007a40ec7c890d9214611b419889e28b8f00e401b803d1f1213dc75b45c588224ed22e1c5550c4217d22aec55d0b2720d4008455d80220fb417683fa87db2a84008401585264c6c18e919504a61f84a998592802300540088aa707da20fc54c43ed802a00441f682ed155d0fb600a801128e90b7632891da80231d4401c803d2d860fb416e858b0aba4f0c01c80370026004490a455d8c8643acb5f453d8e3217aa28fc4f129a114167f583332001110622089e7073a27d2220c3a507562762218c79b0b210fb649e82dd807200f40f5c77f0f1a164200ac1eb002a07dc55394fb107e452454c401585ba0f8400a81eb14162a9c4f683ab29f620fc3348a9915164b9c9ec843b2a9d0b76037806d00d601c400a81eb05ba068450585c713da0f8c01c80370382295c01e83ed086242c4862856f0c8642fa218c03d0ada15c48598643215d0fb601c8037007a3ddc7568f7d09ee14f20f5c01503d65b0c4d841eb83d65b0c4dc41eba5ea5b0c4d5812d135100560f59325083e0fb43a8829300da01ac008806f00e2062449a8829002a18a4ab643ed8ea24c320f5c1eb2c4a53ea0f5ca5713f62a9c0f580a085bb27ec52b8aa7025a282a160c08301b2276c4bd41eb954e27ec3df86a1062e282a0d0c60b21d60fb403f803d0072141421182c10342034c16e8a570862051488a855303d606a42e38591077a1e1c8b844318c16005c06984310a3e270c252852685bb0fb403f850503420b7431b855d0c1e11022aec83514d1147e211803b007a1eec28f867f04a61bdca99443181a61d4c211921b2346467425243dd8ca24624459923885bb141421881a1858214141f6807f0072182c16e83dd028a15740d08a4c8abb182c1f6807f002e141421183dd028a1ed48ae84a30cb64de4415949487bb0b7416083ed00fe182c8758979135e00e401e83dd145615542c887b710590f7601c803d0c2629242aa85910f6e22ea16ec2c10a0a0fb403f860b21d6295c16e8979093229f216ec3ed00fe182c87582c114ae262428242c18a0a0fb403f948f07ba171431e860b002e108c0a287b50582170c18a83bc8583182c2ae8017084605143da85cd0fc600ec01e90eb04a6128c2e582c122ba151c9c7867d077a0b745128a8b2c7e29f42ff82e38f5e496216ec1450c16108c16e81f503cd0b762e383e1007600f40a2801704a6128c160860b0aba108c3da938f0cfa457427587e30b961e5c3c985470b9a05ec0fa81eb0c9a0b7417192d90cf620bc3028601143120be3d588091336265c48b919b0ae620bc50c846d14e520beac8861114211ed63f18393071e1e6c12986ab8946172a33dca410c2229e231ec50507ba10c60a284230c16034c21845c58a0a583c1ee8505028a108c1f6807f002e00ec01e85c50e52580c33d87870582544c2e145c58c160fb403f850507ba48840a2801721d64f7436d937909460b0490085c50d5618444f08a3a8b8b29f453a882f14f115763f181450b8a15743cd95d087bb14141f6807f006e00f430590eb07ba1ed431e8877237e25e44e4890114f9272601b803d237e184c4808a3090ef28943078613143218dc508463d87da01fc28283dd10ee1ed400b860b21d62724512860f0c262864508863d138612924e4c3ed00fe14141ee88770f6a005c30590eb1392550425089790daa274c4ff8a150c2628dc3538a3a942b2a643538a9293ff00e401e89ff148a2a4c2478f8b219e15c486f49ff806e00f43098a3114761374284872d13c320bc52049d3a2c6184c51a49c9ac1e14123dac60b21d61ed450a49c38db64de2468d16907d253723dac60b2b1623445328a71006e00f44bc8a5d09ba142439687b491a300dc01e91bf12f2240452e487787da01fc30590eb0cd223441f6807f0cd20f7428280170c1621dc307861313861d34aa080d3245e20c451049c3938600ec01e86d90a3e19ec3948a1093871c7cb0187850a3e28c49568a1090ef00dc00b803b007a182c8758a250e52580c33d878510ee1b648df8979255a29f243bd60f2a810f7628283ed00fe182c1ee88772bb2270a355c6ab155d270e334860b21d6234400b84a12a8219a430590eb13862abc5228a930c0a123c4e48a990a62436a4e4c71f1a62580a4e1c6690c2620b6520882d147921de30590eb10ee25e453e89af94ba184c518497992f2183c3068a4492f325e453848778cd2182c875887711a329c445dc83114d921de334860b21d621dc557851f26f21b1435548778cd2183c4188a788a3f)) (q (ReplayFast.packedGroup 6 0x1c1c37e861f12dd0fde1fb94e29af71bfc37c85289af31444a6593a509250bae049809905d5048e0ae8331024535de33a94f328f50b560b191d4855b080c16a804d099219d48a082ad147252222c7c4a12536155c2c74d75821e4f8a6b9c651061e1fec3e9958f198d35c610b92392412483a4bec651042e4bb2490c48f12fa24848af4d6da01e13dc7694d65861e0c4c5d347118e221bd49ad4d63897617526b0c0f100fd357e6af8eb101c63d8a6afc0e501d63aaa6acc6752781355e025804d071d3556026827300fd354e3d7910d2b2135463d787b317d1353ea88864092af06844ab90fe9a6334c43af875b1fd134c67ef87591fc90a9e5ea8b85054e3132415c3331055261e37b86ef130d349e35392da9a1b400c7f783311e993416604830d177533c6435923099d7139c274802c99b70c641184cd1861e0f8c1e24ccd8f3a162423280028c7b0c3c31e4cc78d4e45a265dc17b197533162369257241d32ee40788110f0e4c9a657c27904fe0d62641d1a308461c1c51d824d2a650b7618782dc98e75a942c64beba6662f9c3d98cea97a70a2ca734bcb8992116c243410ba6b617ec085813297571c843a18764971f05642e991f10b252e0607294aa8e6f194c247873686ab0c541aa4b7f8b62072caac4b798206166c09c40c38a2a030a5b0cded07f720d41fd4b3581b2579c4bd47cd84ea0d5239dc73b0f992c5631c8ae78dde208a56ac08f0171092e12586cb2c851fce3d193af0fe51a5e34b9122909b1ec410b884d143a278421c964911792abe3fc9302954f41348634aa184ee0eca40ed54d103929f63898a7d13411c3e01780350bfe134c387929715152a668a3957695271fd42a5928b243d2a2e2a595de950b0ce491282a894fb47d401980350f5219b253cc3691725241e3e9848f0e7a183426a854d120e1462409d0db09e23be2008c011102529de008956294eb00448e14a7380223dca40ec011103929c60088c72833300440cc4a6d80224ae2534c0112d9508b6008822c94cb00448c3429980220a62531c0112afd297e008955294bb0044aaa4a57802254ba528c01129ed293e008915a949b004494e418f8022063a524c01121e1291e0088d04948b004485c4a41802245f251ec011239525b6008896c947700448cb4a39802245fa2e4c0110b9128de0089136946b004489c4a31802244aa016c011005901fe008807e90ab056442a406d946201b483784f120c901b627b806c94633b8c76f84ef1db928be2788ec4935f1e5cb4f800293431ea44d0437b8f2e1e343c987852cd901ae00883f72ac64abc18b880303ee04c44d7910900d616343ce827706f60e2a516c1590b3a14445c046dd8fea1b72515c7af2c8926e602389b88ee71fe43b9484d87ca213228dc60d0a3528961f591c6853b1b8c14e496b8f5625aa510c8031a19234614188d0943b0fa4aa74a198f5a5712241c4130905285637d933e893b1ebc24e41e58e2a0792508c715276527761f489dc89cb1c54ac6411f82a6047a068c4e501a1005620b80149417036ca2e48278fb6209a501c65d25f925ee06c897a876307dc1d849ff83ee4b2a4fec1f7256527ee0fb93ac93eb07dc9dc435583ee0d521adc1f706b50d5e0fb83568f8307dc3e049ed8f021e0c3c2877f0b0a05c24f3c7232c6d278e0fb912493c30c3cb5a47f78fee42424efc7b1162927763d8942493b7062cae949d98f4e4ef24e9c7a7260127363fc95d481371bfc04d49c9995e000a4e3c011099609f48e5411f81fa047a34cc9c30d32490a4e1c1f728d911e600882b3265a023423c959a937303a465d49b1ab3a0f9c1f98ab6935f0044aa483f703ee04c40c8910f044217224d5c6ef0dea14a24d4ced5203213c480847278e4e4bfa4bccec109ea3f324afc8bb0c9d23de26484810dad233e92f85272a3a4dfa45dc1b10b1521de4b393c721dd21ae001846505f50d660fb8358909316c4969482f82c607c2150c315105d08ee150823a905f1f8c971449181b62772060c0db1471002643588f701820024248482d81fa51ba415c6670ade2f323dfc453095a11ca3dac2770f3a0d349b486730db6521c3a087788cf7160c0b983c88cd312d425e90ce8c9b00c40178ea6854f33bc187863d0c9a33bc68094df2c121d0468186a5042e1ec433483e90506085c38b88c3118247dc45b899b21fe0a9c15492dd05e213dc56a8c8e8cd31fb4ae2464d8d4a0fa46778d0129be582439087410ece0bc43f6954e8c7b1ec41f4828311a22c5421992da8c6f00443ca895f2349172e18683a10341171e0fb831b06b5164e0ac813881a30a54068809c8abb401c78d85112009156e008804b23e5110606f851101850fb63d5860122b255c21eec011026207dc1ab93ad0f3634120e6c7410d921d920d0c7b125e100f601e908506663dd2038c7210e861d9a037c71707b901b627a906280d707dc887403d865a073201dc30d05b900e630087ab0e3245644b3401788da181400b40378a96212200bd2dd23ea43fa009c0431b09004600883ed0b26005a008c0111542004c01b85930076085c2ae8011143a0fbc01c803d0802280a01ec4110e1a48841cb403b8b262874b1a89e6806f19a401b80108073294401c803b007a40a47ab85712059004e1f686690022004c01bc8351509004e00885930026273490583fa8027) (q (ReplayFast.packedGroup 6 0x10c08f826b097a4b1a6afc0bd1d3e3c1ca568f08869f05840aa8f3a83e7357c07192ab03e63c647668fff20163fd43f6815d024e20f443a8d3f0d5e0d3a6afcd8f1e8d19c63aa82110c9e025c09880b10ace176c2ee80ed1abe19c2674c83f137519c6327867125d617741dd81f7026226bc32580e32c7227d4674861f0ab2594a338c64f0bb6177407687550422025c09880b10ace19c46afc1af01a21d6469886931ff6124479140ed809203b403f4a2d9e7e3d9c7b18f050c2e3da2338c131037602343384727a67a3d647914705809237da36acffb0eb23ffa349cf6b0eb23d8a338c13103ee0d4c967879b06321644118925308f637fc52242eb9ece3d8c75584f505d519be13a827b06b110960988ddb259d0d4625f94c883e7056c093914d03e50bae7b28f631abe3ce47828a2d1ec107ce0f880e101b63a8a0c3cf391f32124478740d19ffe3dac79484911fc9026604c8824815b02b40c340cd9fba3f847ed8f3f1fbe3e4c764804504ba03f488540cb83f207ec03f40978eaa025c56784031bb203449ba8d1d045a4fc4071409dad7e038a04bc13103ee1d5406584cb012e1e6c3c6857b195e1b6c36c87270e9a37cc04e867f06b2569437b81790b920eec03f80c704a60bbc2128b60813b1e346f981310f3632bc2658671044a07cc2e481771bbd025e3aa80cb099607dc09889af012e09fcaa381790e4e0eec4fa8b60812f1d5409881f70b224d9c06584cb22120d4c6f48359080e00643c78315012e05dc4e381b5035202741a840978eaa04c40fb859126ce0d641a984071bd2032c26580cd00f209cc13e80970ea2038e3aa8b60812f1e3c3ca8407026207dc2c889af012e0bac6ee40cda6ce04c41ac87951bd2032c26581f7135e1b6c36c866f0e9a37e406640d1826207dc96783530f3637b2065c1f7026226bc968858b0f261e6c2ab855309924d9c65786db0db20d64349866f2b4a1d342e48705011e53f40689541259902c607180b104fe1d54065878d1bc2132c68e81790daa032c6f0857b0eaa038c058937502f2132c68e878d04fe0bc409881f71bde0d1c1dd8df30cfe01fc37b918d0b9202b40dc809301f137be0658de10eaa038c05893751a3a1e6c098835b0ce208940f94deb815a03e26f0c0cb0f1a038c058827f02621d542c590fd0c9e05d46f981fb17711c163cd95a503e5032e968813103ee16443aa80e301624dd423d8d1d0e9a05e413f82f10d260eec5cb8d7d04a61c1417480cb2d365502349c04f00ca16bc1dd40b181621e6c0718131195e1e346f084cb0eaa1b6434981770dab07ec6f9807e8d2704c4058879b06b2038c3aa8caf1bc2132c36d82250ce21b640f9c7970f1a1e4c3a68df30b92023c066d4fd0371027614a81f3019a355404e82e8816302c43aa813101c607dc2c8936706b20c543c78de122124bac0fa83518c865afc5b04187830e06e2175c31b026237f436a81b9052a024c17480f91aa902c66f58df501c6378426582f10eaa37bc18a831b0f321e3c3ca840322124bac09881f70b2237a401282eb085644d40588ddd29fa380c0dc40b182620d4405886db037209cc0c9809885d704c40fb85910f32100c7028ddd05d606e46fc808b2cdd0bae04982eb0d260b92702c13106a202c436881b90e9a0baa6f7c0e302621d546f783588dab0d4436a8a469bd34d9c6f483589c072b540478dff80c629426fec3511b521b560338df30da937ae97587552d862d826f4cde90da237ac87e4de98e9a37a26fcc78f0f2a1b6c36c847b0e9a37cc0478a509bef36a49a04df581c604c43aa8def06a5111e2238ff69be71d34af94def826207dc6f6d3670b2137863aa8de101c537ae033847b14a137a63c784c92be6294422b847b251e1a8a6f0c13125a2162c3cd936706b1377e0fd948e9bbb19bc3994097852a025c17440dd81ba3c726ecc13125a2162c3cd936706b536a618d879b0162291a11dc6d927e201fa071c2f10262159c6d48de11a6237743ad83291b5a369c07180ff024a21d4430944504760a7c6ec83470ebe42f26eec75b0ebe37740da8dde9bcf58d4567911f0172008c1184de5809e130403f4de19bba06a43ad875f1bbf111c85e4ddd88a244a26edc27706b537663af90389323075c4c84dc3809a370a6eac6f705cd374e97a92d29ba301047884dcf804202e26d9cdb31e8537360ad95e1024d372694d84a108be164242ac04310a937163a888229b872944016820306b536fe78580831d7136eeaa580af0b91156e2ad83af1b7131160238c449b7304340a54db7ac6a2b3c88f95269b531d6c6d4437bad360dec96992d09b6b074c87c4db381823c2a04cc82303b2068c049809905d136b63af8efe9b5704c40fb8c7324924b426d4c44d0ebe427a6d3c75f1f1d36960b481c72d3605326d0cf5300263e8a6cec723236d364e6c9885e9b3713b42b389489b3307dc1a2879c9b2f365c6cc826904b641226cccd97207e097c82e4d9784ba09ac133904298df1c242f98c6e9b2b4df43df4d9384d658026c7c44f08a23d7a6c6cf371f2a3e6ca7c8f96813b1bec04e48139b1a204c8664d8d89ea13bc7784d8b8c86208a6c4c1b3101d361e27a887e88ef11dc0164d858e7a4eea6c1c47b0cf935fe2a69277137935f60fb865b0fc24eda395c6590e561c2231bc7990c6d0d060fb834092df) (ReplayFast.packedGroup 6 0x28844c840cd86521a4c33c8879126611dc07180e1019a4bd496641f38ace0ca40588131012e1a4c33c8879126621d443092d10f36095c21281a91a620d44070c05901ca038483987eb20d9038602a80e50baa41b2066c3290cf221d443083592282365c066801329563eb416d84f51f61007609292d10f3604c42c580c5003203bc04b81b52682038423e801c824b031400c80ef009205dc09285db00fd049604e80190092031404b80b10262095c07081f50c8611dc092842d037e1094528831b062e55340d14125826202c404b809d0d264bac06281f52d3600640fb83290ace0fe40d48d3101fe049443a80e325564bd4b5f878d0b22264c6d2886103e60d46a5582db05d749147d942db8062054c0098537188907ce042805501ca41bc7d69069030641c204ec0c5003203bc098875506120b5c16d837b0cde101c3c7882501c500663aa80c5013a31ac00c8097016204c40fb83290ace11640df855b25a2162c3cd8553259e11140ba81f3103a0bac33c887510f2218449986bd03f637942ae85b920e641b402d835085d720742c585671eca3d8c7b38f0505d612ec27a94d30982163c431850d2af11af67928f231e523c3c25d815f00261af46b141f39d563b9476f8ee103e619e425e815f0d7a50b22adc131003211640df8755018a027463580970162159cb4d81f50c86111434984770ab64b341af86070e0a33cc7d6455b82624bac0fb89af22124b3c3c7879b0ab5207606c80e51e451c162ae885f10e64dac3ac8fb28ce312f4135801288b31d54062809d18d6006404b81f7026226bc05883290ace06a4b4d81f903ea07ec38292d10b1649ec3c98de51aea0bac33c887510c211dc3388f171e463c9c27a84588ce321bc43d80d90ce23eb4836882d20d11c162b385db14e201fc698869308ee012c02680ff024a181c43a80d90ce216e4839825f208119e69b5812702be3eba338c08310ea2184052886f23ae534c29893391fc5027606281f7026226bc04e84250f1e1e6c18b92d103ea190c975855b8ab6038a1bdc27504f60d4a04ec25700fa0064062809703ee04c44d780b10652159c20381a9013a4b4493d87930f36154c33781f51aea07cc698869301fe049443a80e30c0e47042c785b883e707cc755409d818a06a41fc840704ae006404b81f7026226bc05883290ace5a6c0fa8643013a34c434980ff024a21d4430847708b201b42bd80e3255627d44c9860706f616e2303cf230eb23ca22dcc861006203642ae8fad02a631122aec75929a641d22adc9f52d7d11de77287591dbd0276337878f01391166a688b811e4507ce7518ee51dbe3af406f8ddc8033031407981b5026203840f996351bce02e41ad80190f3636aa0f9c0e1018a03cc0da8097026207e422c92d10b161e6c0f94459818a07d40fc80f3036a025c32185db003a1e3c18b809d862a02720f9c01d08fe11f4a8b9346803b01fca47801d0172494c9a340e1818a03cc0da8097026207dc03e8067084a1e3c3cd8da925a21644a938db7045619e43778d8b01c503163aa80970ce204c406281c1080e07cc0dc809308b2193c40e82570162159c07085b90d25038623b80e101d23b7a23bcecd01ca3fea22cc06703ee04c44d782750cde1e543cd831b148e29442c88d8308b21ccc16741f3826203140e08407037219c403c807500fa193c04b80b10652159c23b947f0aba5a6c2ad81f28abb043403c81310cde0c542ae4477826203140e084070ce2025c058969b030e11dc6af869288ef061c12b81f70652159c23b85b99bb6377a23bc18700fa09ec6ec4187830e11dc07280df1d4111de76980d91e39061e07080e901b63a92062c1870ce203140458de1080e01d432580e30c52530a148d057086a417a10fc5e50c0d061e0988671018a1c149a0808b1bc206bc03381f7030e087c1ac82710521061e2e48591022e11da062c6711bc2193c062840700f207dc09889af2d36192c071862d25a616e44fa40c5818a19c46f081af012e02c4098856704ae0ca469887270d2603fc6ef812510e2223ca9c8186818b19c403c81310cde0c6c18a80c50abb5a6c0a540c58ce201f40fb807500ce04c4337878f04de36a405c809704ea1e6c2c895271bc206bc330808104f60ca42b3969b290a03146df834f1b661d6478380c11e8103160628dcd01d2036c7908f2f14f23c4a062cde910d2363c02a812710ea228c6c680c51e3a1d6478f40c5818a037c2ae8a791fe514d629c85351619363e05e8d8e9bd321cc450936b1b19378603a8067026210946d48a44903b024c02483f9021a527ca3f81d10b6e2072622d073188a41a26efcffb1ffe3e646eec4bd0025364e02080311d763e8c7d08f9b29a605746c946d3a9a612f4021815704d6479a338c1310ce207041fc84070372193c04b80b10ace5a6c2ed85dd0da6012403f80d701e21a4c36a8ddb8652373240ec1a30aaa20742fa46d38bba176c36980f9291e524432580e30c3e18b40d146d38bb607dc19487550612035c325947f1abe1b4c6ecc64b0ace038c3148dc91b9a363c0208dd91f3e406c803901502a603f413584b326b137663ac8ed7203a405c27a84af06f1357e3aa8d5f0da71b4c97a80e29abf357c6dfcf4f0eb23d4a6afc34f03e2223444791d7239a357c6df8759089e3dba6c7c0311e363c747868f1f02ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8ec13c80970522207c3ce83cf08164b0c89686d085230a44590842d907e2c5a13bc62d0c3e2c34465801f026209dc97a83b484ef007c2c186290c5a187c3218277269a34c4aac80e084ef34c436a955902e630441fb85830b0a176c09881b701f211bc07083b5146e09dc1af95af0cfa51a4253858f085a3c547e985111fad038606886d501c250ac228806c88df05cc674807e81a311dc3ad8dac818b24d43ec82e10d45007e3aa80d1003e282c32181b9056e084200fc0d10eaa159c32686430c5218b42ee85db018a1edc8bb863902923724a8186ef0e5e4a442378019037246148dd80f52a4e007c0ba854104ae19a404e86af0b1e14d422c891f298914d657a85351b4111be8e282d7004a20943c696ac818b1d540688643003206e415b934101890d3e41c8b1881a318b434980d10c8618b4314807314161d548bb9621260a34c458686d5037259745c3934d19ba08dc05c83f70a82009401094a32aea588c3578669069e53142c780e3023e3f4407f846e9823232c58640d197c61edc8bb86430ace1d54314862d0bb63724a8181b9269a03425f1c62d0d2720fc41e8b5881a334c436a80d10eb61a4c248860681a31b5422880d097031a4c3ad8da696431d7c0364b0d96422c321bcc4f106f12c863af8b20968b1d5432d86592a520712590c75920e92c36837875b21c51af681b86bd1f192bd67cf8f4f200e3fcc1b48cf2838b504c0e2875b1c612b8621e844f20a91b5689486d491a319344684ad189ea3afa439c1d328e50a4680688730521025604a80d495770d5c66d835294f3588c16d929b0ab50e7e528835684430414b39411f83e2223c438888d10f603f409b811f08de0e7c11046af80861aba196c459065a5312516c4c72af9282e03e8a0a80e701dc03985de9443132c36c8a0b80f2177a4fac16d1b7105260b68148935f09f403549918aaa55349c196aa82931ffc0a492d30fba043a4b8d43513ea565248fc0db1e69218e2e488628d5b1ac43568ca085b74a4c16d409d869e0272253c4c3094d23469b9850291230e74608469b89fa07aa16dc7ff2b5e588c16d869a90e7112c21c90888907120c570841115e9218e3dd92b70059068ea48948f034520b63dd939e812b008c04a9414903b1d4493c47339f6a41e41b590448e4f426c8528f311b0e3bba104c57d0256082221fcfdf1e460224516906f1fbe41a47d6905720e205740c1403da13e10fc8394013807a3d740098fa48e0b163c85e46d38a2e5412197c02d0b92118a196c4b90966432a092c1251e8a3d241968f4a85630cbc1588f79066240aa35ec33121390ade0dc82b703750cbe158832f065a3d6a2fece390bfa34aa35dcbc717da2f8c4838bdc856340947b7833320f9081e9a482750562081c3ce455d80461572338c4cb12e119a633886690d67437425690d48d5f011c6e8409d813a3cdc0ab8f488aa716142be949a844f3bfc87184f721a903862a9815502c23eac3ae8fbc819b061c07080cd2036401c135822681c303847a743d3806200cc0178ea887070094ad0432787a61e72104d5af224e08241c183268cf3149c26185048b1f163c5a486ad168919a625786688ce31acc35d86af1a5107ce0f9826304d640f2326c783135d17562ea90891f960da482845d58baa3eec1b18fa88bab0d941b590468b732c8c57c8b2115a22aec35888d08b1f1ac49ca44318f0e10c22aec0270345156e37b891e8aa705540b08fba8a574b0ca8145058e9e1176295852709c2129222cc0e903e222444498853137219a2216cb25080f20ec59143f781ce1c9a06ec0dd0e4d0d3e0ad834e86a305e4a4a40dd81d60372175c27d04750b6e22e84a0844f404c0098f9e84434254132902283e7409c13290a482eb0134137807e824b141419783311fd9038e0718f7504ca3d52071c26304d63d72070c0e11ea219347818f371d4e3d243698f5281c3037c0748f02819b061c066936b10ea2184070867120123b3ca698f1a81c3407478f94d31dad03360c38d931e19031615b821108161d441378293083e0bba059cde504560c92058cfe914163cd2057c08328f102760ae815b02a63e6a04cc4b508e501ae0248d60803f523c05c401982620064201801f25a21e6c1ad8221013a10942c5806b259e05d404b92df013207ec6f281f5037e154c93d93ab03ee191496683f725ea026c6a7409d809210b42e4401f80d6025c00c92df080602c409881f70ace176c321809d2b9a1a4c05780cb0096007cb56879b259e4b341af8cf305d5027603586430bb607ec0fa8177012e006496f8403159e04c41bd809d147a5244a4781bf003e02ccac190eb01c502ce201813103ee442496781a30f364b04b56409d880604c405b82b3013901ae04b801925be100c09881c100d60262057c403159e04c4113842506f654043c7882301c5026605780b7080604c4968858b0aae15646e1848500d236ea035c019080604c40e080b3159e17742ed806b00fe20fc41e8aa480d704c400c840303762b3c0338227084a0dec03585c72a020d4c3c7827101c64f0c04c409d83ee0d6c1a9879b02f200762c88c7329fe01fa00cc0c5003203bc024809703ee04c44d780b10ace1d5404e812527564b442c5927b0f261e6c2ac855325d607e40fa8645003a35d4a33945f08ee07cc03f84ab08fe11f439980cd278a) (ReplayFast.packedGroup 6 0x192c00c801f00261d549c08a0b03450076aac84270441004e00f864b002606c40a4801f0c96004c00c8755003e4aac51081a5036607d400e91a91821007640788110efe2b9a00cc01f0c96004c08f85851b121a4a009c01f00264e046e94013803e192c068811f003e1ffc3aa8013016e006463591b525ea496c3a882cd14160f3cb5f401982ee004c00f92ab0ffe1d5400e8d1d038a00f400c83b526f61f741b9882326e6562201eca0b0bbe0e2c26387dd2b12208a00ec013023e03440bb81a7036a007c955875501ba0074253934d007900769558995030e233a009c0d1023e05dc0da80130d264644b2e8a0b0779004e08f80d10eaa00740098a0b01c20842009c755003e034400e808b255605dc0da81a72a4a0d4c2e68567232252642ed820900260ac441e86ba81174aac066401d81a203cc0bb81a7036a007c955875503062654a4b874f0cf21dfc3c7878d05be4794170808b2682203c08b81870a4a15042708a3b26ee2e04586821d17a60074244823b01f220fc41e857119fd061e4c981eb27f5060e08f80d1034e06d400f92ab0eaa129c9a6803d0522288201ec11f003e4aac40a8d31161a060c349843f22ee1d6c01e8704811b111c04640d181a2052600f811f26fe061c41140d1803e192c08f87550292282c06881a381c231aa068c755003e4aac0a48a21023e05dc2ef84c701a1060e3ac875f20ee185c79440d1961a2e04068869322ee163c07c84f70ae22c3a066d49705ae19e2009c177237203343ac82770a7214dc0d1825704ea004c0c141a3907a52020a4c149023e0a420c1c83f178905260bb811f003e4aac3aa864d003206a40f991b90bb626640d191770c721edc2048401162a1bbc0a487dd03d620a416b8993081a19e42c7820721c63cd47eb90e521ba3bfc7c78fe90106054c0c142078e4e081c298883f1122033a103cab9107e112406741f3803e06a4a4c8019023e4aac3aa81a322ee18e420484010da21bbc5868d31105210342c784a10bca41dc87241a38d26047e00f938081f3419c3af90d4819b14c413b40c5884233b4414878f261502c626983ec811b081c7fb401f811a007c058862d020e05cc09981ad2cc61a4a058c01f011a06b4174409b89ea13bc768408d8eaa0234316811f141603e4982408d803e18b4046809b035e14d2046c62d003e026c04681af016202e414880728163007c04d862d0c3e03340d78821103e190c31487ff023e282c5c380b1055e0ae40d182db018902c63ff8b450daa02c40fb81132ca6106c1c589fe8163337405841a3855e1cac51682b2823f007c04d862d035e0a42062c227018a232c2c7853121c50336316801f013606bca9d86928137007c0668643023e18b40e085030c3e068c40f83d1070656049f585810032026c954840a83470334316937f104a061e3bf92010d25047e31680f9a2ee1a4a071d2f504a9033600f87550aa6187c314862d0706528c2ae8be322ee038c066804924ca024c03985c90f6e5ab2071c4cb2a05033600f947f0eaa187c314862d0c86154c1c18be322ee0704b2e84090aba08d41e994a30d5e061cb1180cd141601ccad48cdd061219a404e8b0d0daa03445c0834f08ee163c08f8fd6819b0e0ca5186af030e59740e084090aba08d42b385dd0bb6121433480f923720274066866907a611dc2c781f101c607cc08f888f085a3b1ca49897881f3061c07c86d501a2068c12b8b81069e11449cb8fac8aa7190c0e0840117c5150626586d92a062884338806704e6082c4314327903e0c9a28ec5f12ad511261ce8c0b25b62fea058c4491fed007e00f862d016205cc28e85df098e140c0db8535a20e1a4a23bc459298a0cb435940dd8996288436c8279220502c6314862d08ee4d34321801f0eaa02dc28e8a0b0422374c06e87550d2645dcb1a872d260a337453c8d310daa02742c781f1111a475c06080b10ebe181a295c93525ea207228ed3eb0d25128655f8ad715fe2cec6938b3c88ef190c0dc446f8a061cb48bb850709b6121a1fbc7ab0db90bae17581ba879f1e2c34d42c58e620b12175c1b9016e102a06ec3f701b9007e00f82eb00e618b432181bb037a05cc1e7869285670accaf543cfacba2e1c6e7813286f30974827434f8eb21d7c833906b06f23ca2175c01f05d318b4148d1910d2509de41e883f1969082607a82ea840f11242218ff4812f2084384401f8eaa025c00f8a0b00e618b418480e1970e1a4a00fc097003e1ffc3aa85830b0a15f42ed8131041253d44cc91770fb2081c96180e0844f2c9441c8b228413007c0988585044e24d420f8208844f007c04b8131036e18a43168583044d08ee41e85fc844f0bc43499177159e10042c785b9085a14c411340e1a64a102a062c34f162d025e00f862d0c5205cc3aa809722ee031426593052a061b442ef807504e61a442508639004a1bdc06a82e8818b025c8bb801f0c5a55643218d31018a282cb10933b01c103163218d31012e007c31686390dde160c0e295592cba0314070c1b701c103163ff83b50fba154c41240978c5a18a400f81730eaa09dc26585df0b0616142be81b7012e525411d80c500ea09e406a9325004a102ca51852a818b1ffc36c86db126a1d2489380c505be0f3c28e872b081508ee3218755003e18b40b982770996177c2be85850b0627143ff80f91aaa)) (q (ReplayFast.packedGroup 6 0xbec55c8abf026a31c426189f3033a128c2eb85d903fa14b470041fd8006119417d850d0df21bc40fe852d94960c1c3b441fd800611949018e951b9613bcaf24135957e2ae4001846505f61be437881351c0237ec27787650033196c32c80191946066c65441358c9607f455f8ab90006119417d864f0df21e5c32c86f10cb619743c18765026a159c2eb96ad14ea14b421684ef036e3a544038e608a5b1be437887650006119490182fb0b9a1e2c32d872f025247040098c7f0a5a326c6548907192104d655f86f90de2193c3b28ab90006119417d8a7514963a5427781350e5e04a431280128a5b000c32c865b09de2a046518ca9121e066c474852d1d192afe547864e9573193c3acca8f1d363a4437c86590de2196c3b2853d0eb2351a547c6f90cb21bc432d922b1ab52a1e32c865b19092a062778544833b1bfc3cb865b0cba43cc0ce84a89497196432d853d149627243028601192d201e403853c94f3196c32c86d10f2215040018e971d3636c42b78a4a94c3196c32c86d114c23a6a533c04b009e291c1cd8a170a7e19645338a8113922a1a533c39b148e013c02586590cb6299c5418a8f033614fa530c8310a791cbe418872e9497196432d8c87149512462b784909497196432d8ce69057000c3cc86590cbe4cb40d889e31c2220ac6d848558ad621522dec5bd000504d66448135196116f62b585711b5d05362de814c942f000c32c8a17149611b45304a6d96be2dd45b24a579c120882523c06900ce4f4207cc0f917391086a018420946f1d0c4c94a2da62a264a510c8810b2514862908745059e1daa4e2cc37081e31ea3b0c76122dd26a62e4858c87ab2004899409790060f5404b451d8a3a2b2c1d28ada934759c48a449998fda1fbc84247ed8fda1fac83f4995abfe202a4c9c76d271a1daa4bdc76d0e821b5a071c0e305dd19363f183948b1719342c5491f9636207641a8b168e671f2c40e4369a7160f5a1b2c3650e663efc1b4904a91a71bdc90248cf8a2e4ce21bcc26b06f10d96399836506c63e9a431c53924a520763e38c2e8b8320744318bd0828f051c2e046918d22311a463c27122ad22468b08cfa90ff12ec2e94863874a2e82410c821086e1134830482d8aaa1632414d0c10b3a3f22412c1692751162e27e858a9043423421d905a903b0e741d58c168fa3085c38b82a88f73019c03283bd1aad1ece14187fb2b851cee253873a8ebf0cc475a475b8b2e168c7e2474f906a322a1ccc83f1a010dc61fd83711a450e4e1cc8393286628da3a4c7d30fae30ba0cfc41d033d00ee3eb803a8e772e8c254472f996220cc65a45078e46141a0cfc621033d1cae30687f901771cf405d47278f422fdc3d68d4a8e0b20fc64446e7906e348a36ec83518791b6e41f8b9c890b1f3c208848524251b6641f8bf6890b12144d146d59a2243a467046ad980e477a2fec31506b116e63568cb88a7b17f4ac9451b8826300205dc48f0ca6153488e851b0a7a24ec05d82810ef616e417746bb8e7a3502359c83b1a4519c624786708d5f20d467f46ad906a32d2355c83517351a6e41a8cd48d23335c65f812d18291a3e418883b19ad19f64638d108cf342ec85b859b1f8119c64c187eb0b4919a61288a148c73152416e461782f64c62309d68f2419181e2a687c90c1a123c88e8d7f12761dec3f589828023004420e8cf9085e29b229ec4d522ce26f214cc7ad0a7907b63589168833f067c0f68298890b152424245e9861e1e9c3fd86e68a831e2c2a045b984721a3a21fc43f0ed512163d984848b1f11347fe419983322414383820a8abb1bd437d87648aa74f6cb57451d87560e745784277a6d609dc4374115822a14722a0c7830f321e5c666446f88de0f9c1f88acc8a731b3c366807e8a6f28dca41453589923552292c31506ad087610e820a885310a45f844e1a3b24ce2214c4290ad615b47bb44b983ee4eda250cb270f722cda24dc7ab0f521eb45e644898936352a242c30f07c6234a16ec7fb05b911de1f183e516cd11be58483e315b911261f78b9e87a70f4c98e43838e8a0e0c926444798421a84630443f8e82106c3e8442d800613dc2778d66871f108c1c7442782f246e20c3c7232cf6061a210c7472cd61d9a20dc4cb0ed9102600184b9095a3a321e9c8d5118256ea1e8cd4b18fa1a8461c43cf89e221fa1c1c2cf0a510dce024804f0a4d0d3e2a585e8860f0c04181807e860b0c14183807e85d3440439d42e78dea1bec3b542e1881e308216fd23b059d0b6ea68934f12f50b6615b95b4859b1a7c35542b985b20b4435142b3859a0b6438442b1895e0e8a157c4af1af10a4622984ad092909de8eb897a8477136491d4235a282100c8a74229911a223c43d91cd26ae04e2113c103284505260a485028423036c0f840c58c5a0312104c7f92c35081e2ff8d5283e7359468240c381be030a0f5c16316f1071631495ac834709e46bb41878f36291a0c1c70714ad03260648d5505cd05268bb84c708de588208fc04f005a172422b8590819b03348708f0109e2436207ccb770d422daa00cc6ad00310386ab780e10c22183c66040e19992184c68340dd864a1b1c4c9408b811626a2068cee909ea13dc84740cd819a3bdc2778efc819b13d427b90d281371bbc6ea408b813635b201ec2291059007e675935a803332ac6524013803e) (ReplayFast.packedGroup 6 0x27f44dd8b490d9a1b3c1b081230a720c0c516436196462cdc4c1895d15e22cfc49b840f09aa17bc30b8b0682471b3c35289e30ca6444c30f862d0c52182c8fe87dd0f861dfc5eb85cd02ee4b4c1c585dd229227fc5098d071982306c6888cdf0c02048c1b0908a94272c8c59f873d281127fe7ce844f1f6d27f688989350c5a2d3a4f1c1f90c9d126e38c849b101127865148a5b14fe21dc54647538ada17421b5c10306d604da3a6c7530e9a454a4e4cfc315a23f1a4b8cb23025a2c7240acb4f025a2cb2087c10f22951df6314864a8dbb2ecc5d88bad14562ea231cc0fd0ae204820a7c10f029d01be1f187fb05060be40374413906e104c4cc881512e1104e36e965d082620d45de441388261df441a883713922e1c31c88d5276a2dea31cc7cf22ee322c31c8ca493930bb41cb44138822104c36e8401258a58945714999880259823becc930efa20d464a477dad862c420e4c1c90efa10dc21d8ff48efb0724801844d1ff1170eaa08d2c82531edc176880b0dea04a42e1898513c504a63db880b101e10049759251257a0bb42eb89992d8604a41cb877d106a34ca3bec9c9072e1e8c32887fb07f62fccaa88d1f1a1e0c3c1d589e10a9a1f243be412993fa27fc41f80cf07f6344c6918b9d0a9a18f438681290d4a575c4e249fd907e20dc69b49999332278e4fe89e293ff20fc1fd8c7a93fb20fc4f9c83716b5278ea6d839693930fec63b499980260e5c5a392f700262b640098b052c4e004c561497d8bea0ed24b8c3fb19651e063c087930b19002606f8511001114be2978b28921f132c2ae92e08eb7103c3ad4907891e0062448c1f71d0d220e159876a90d720ec5b948558e3e14e43b24833861a0fc41fb482b87ce0fc45dd451b8822146a414c3f312d503160c480c4904b0fe44ff48239076322a406c6292369201e0968aca8fdb0fd45ce47b58c56320a3d0c30d12f91e7657b8ae3025a2c5a3ccc83f19151e5e41a8c5e8f2320d41cb475b87ce57d233cc6790eb620a23c5cb0916b22cc40968af287ab31a43508c28800300041ea40978002025a3b0c0010ec11e0e0008824870b00041c24759800236621c1c001070512e600084b885670004159474980025292399c00127511cbe00089708e130004637434180020d02156c00105591c160008ad48dff000454c42a180020a8227ec00109f91bf60008cf88df300043da46f180024d8a15dc00105751b96000926c8da30004a7e4699800258f232fc00125f1197600095428cb70004a8f4659800253c2312c00113f9023e000808e859f000416741138002044a1a6c001069917d6000949a82e300040b845bd80024fca087c001021d169e00093728a8b00042d3454180021c2229fc0010f3914f641d89c48a5f2ba459f445388a61252296c7a10f563402294d5dd0a85131600087450dee1c1c26245218dee1bf43b24447888e348a262c5210a51128e4488396885b4ad44de432780021ffc19344098dca20d44188b58873720d4690432d8fda26648614323906a350a0fec32303f90b7e00080f105bd0c8e4188b5510662d6217dcd4b2b32340a0fecb5b1c3a2d720e4c45115c106763e28732826b1f3c3a441298f6235ca091c7ab152500fe2628698803318346bf400b84c6048a001c7af198900060008a47009e012401f878b0df21bfc3cb86590de2196c43580030c8604a42fa922306e604d4a028765039214f400c88830c0628ca001c00b000300fc3c586f90de200043218a8f104650143b28b60800300044358a75007e07d400187910de21e0c2a0819d05f60c8c2b585bd1ad206cc27b880d14ee07f2191c86b085a2a1a17dc6a50f22150401f81f910d61e6432c865b0cbe56e40d881b5149616f4b20932d13c646e4a208bcf179a1aa45e8419d8f221504000800305f63a642b583231ade13dc0ce886b19161e0c8a487048647000400182fb1d3215ac3c88541007e56e40ce84ef1d290bee3c88541000221ac53a803f03ea196432d87830da2452446541fd9cca2c641f38601187506764358c8b10763232000c001151e04a2000c86b007e000c3c885411d2e12dc0008e9b033a1d54b2082fb1ad607f40d28de3010a3a4427880e5295e473c2a242fb807e06d44158e68833b000474d8e970f22150401f886b0cb21bc432d878314f227240d9880d1cd229dc29e83e70fd63192000c0031d2e12dc01f86590cb61b443aa8e91033a35ac27880e50a8a243c48688e9239a00020cec65b0cb21b440018e97007e1be43cc86f10cbe06c40d38db11bc603fc8f7876b033a4cb44f19426825300fc3c586f90de2190c41194050eca298409441fd9d2e1e442a080031b6215bc54384f11d21000600094af1b6202140d28de2833b3a5c3f78e4c826b1be402786ff009214bc3cb878b2446291c0258dcb1b223a348f18e9c807f04d452386f90de21d9401f400b8006119417d8a47009e1024025800b009a00d43c8839b0a82285c585819d085a13bc5e18e8f1d0a21546e3419d809e012c52387910a820e6c50b853f009a196c50f8a1b150e173c711403fa80a04d4001846505f60674025800b148e013c026803f006a1d640fe8019085a13bc5e18dfb1b8e055419641fd8092013c6bd800308ca0bec5238e951b2213bc1918a12833b1e442a08a66826b5014327800308ca1be4378865b0cba))) (q (q (ReplayFast.packedGroup 6 0x313c2a587f92cba45dc5c38baf18a21e845b64921a4ba20ec62a48638bb6018a24fc13103ee187c9d585db13210916390969523f209f48bb969d093e508210ec245043921562088b069047152432987d312411ebe3d792550ae502ae055892a8e930c540fb95590e920e041ab480b9842028469147b985120bfc21180d321f50ffe0bd83fe8f331e643a7c74f104632343dc96c3161d1f1e0ca931a8f73104c647474f8e9e323c5eb8c888d33108c0fa9565030a1a623dacce30c47188c41a8ce48c475b0c59444c5883227a224fc623093e13123a5c47b0059060e2cf8e410c92069441640498092060a1b0c04906c11a6602487b48cfb012442a4679809226a231bc04910c514e60248538860f012418341878092061a182c0490609007e024801e873f01241cf432f80920cba065c049019518c60248b968bab012431b4479809211e21eec04907b9172602492488aa701244e343ad80920eb2271c04914d108b6024822c890b0124532428f80920a3a217c04914bd0f060248a5c877b012452843b38092293a164c04905910dce0248a4c831f01240c742e5809229220ccc0491771048e0248a40819f012451e407f809225b2034c0491475019e0248a3880cb01242e4402d809200b2031c04900fd013e41f8af0809b06b4416404b8e2a033a024c04b0092013441b883f155501361fd8a9c8093012cb618ce9009a0124500839710762a548bb965d170e2a0c4f293d91395013620f842f130e1a62024c40d0ffe018c026804900ce0b9421789870ea2150414483088097019402581990cf2013c02487072d5e25ba032c04b0332013c024812300ca013c024872107821f1c51f85530e8a291a032ca43085e5aba025c19900d2048c02583bd13f24bd4271404b8246012c2428747158210bc4c386e50eca273c50386a5241a235c3bd898306e5012e1af8065009a012c033872125fe0ecc2ea83c70c61121654893f109c50ef639092ff07821f1c3dc89f686e729bca7684e2824710bc4c386e506e6281c091840f156619f44df4373930e1d1c3b28747148d048e2088a0680d306641b9806927e2019c1de96bd0dae198441d8122877b0ef488994ed27e21214b6189bb135a26dc4da86030c0d121631689b2877b187c889419983320ef4b61883b13750ef60cc8373900a20c4525419986e61034032804d0096019c0cc84e305da1c8497f83bd0f8e2aac52980570e9646f44058a050efe1e1c242839514d6189c21547c7a5fe45dc41a91bd151a27c45c38a0f27b2275a271caa5106a2aca0ccd3f10e860f045528a9103321a9435487650e3e2a220ccd3f107822a445eb8a6f091e2a943e3806500ce260c4b1892709c617342938a7b0c3e392c2cf864b0f1e1f740ca81a503520eec1ab81988a4f18342a685a489c744844df43c1a2ee28ca1b9c527009e01241e0855316a65abc35284e313560dcc1769177146627821b9c9ab06e618a4525caab10762aca4d5c049009e1d144d58553148e20c441a8aa4948f013c026806700d245dc36b8c6d0d450f064b78a4322ee0f04519c06700d24fc436b8baa92df20ec51f4527809e01243058527147e1d2c41d8a428e970bb403280690c8a4524a0c85de8cfb58c44fc4679809a01243a382ee8c63013c02490870a223cb22fbc7412a5513fe4189240898b4c1c265918f04e61f7c3a595f30bb244c403f43d38d8a56ba1e3c3a5073a015a0ccc3c71466167c30f92ab09fe553431884a9098a19f41e98dc5255618c40098d3b0fa61e3c3ee83b5186227d4207819887a70f4c324459f8c3e46a21e9c445035219e21e3ca330c62187c4b784c51002392c889877f0f1e1e343e187dd081a17dc4be91dd1b6a05ec1e388d5119206645ee8a6f1a22307490383d3047208341058a72833305ec26291dd078e23544648ba5255613fcaa686310952291c2cf8bc71486304c90383d3025a08e41068cbd03322c92523d38116b1167e0bd84c523ba0f1c46a88c90ff6167c2478bed152230b490383d3025a08e41068cf503322d422cfd0991f72167c0c58b512b621e9c56e4a338c3e28cc63a8e4b0f1a17dc0c58b08946720fc63c482b8e7e2fe2262c4c508dd1cfe41583e318f919664158bf8898b0f8431081f52b92062cb4981bb0ac655dc32443b7938614fa02bc05715b503163fe8d9d0cb233c49fc84c480af015c5fa80c5176e1fec1e68be122ee2e1c5f38b630ca21c5c14196910c4e18ac3168bdb178a2fdc26a84110e7e0edc90940cf8a96134c94c4057900a015cb618ada818b033c8de8057018a2b6a02bc05717ed263e2ee898e94631edc8a483fa8b6f103c582410f821e16dc96940b18e3202c2516c10d25910d1633a83450eb2196c5e549ff820a052ca9189fe945336540904a1f897605944284a1b869609b250bc1732ab234bc082915521da16ac25c4a13a74e4ce21a1c3430a7d27fe2d5817089c3036c270821093db4c7ca6949699a5e0414aac838106ea27b42d5853e844709fc518418387fa0a344b4818313fe4fa4111841f1c9e2e1c5b049ff87fa0a344b4919f04ea02dc4ff80cb08fa140a4ffc3fd016e565c28185830c9d060e1fe8183255127f65d38bd501422fda414c1290f6e18a48e086491b1249ea30bc71b10510d863a383070ed5048e352874323fa2f5c889878f0fba182c314862d0c3e) (ReplayFast.packedGroup 6 0x604187801702761ec432887f90bc2000c37181ff0156323c2a58899170e32e4b0883eb1012266c4608264815707fc8cd8003050a0a1c37586e303020c3c00b829b02761ec433080ab14b22954109860307d60a744ce899b23ee23043368339066a119c0ae8241020203fc2f64241801e5122055c6510ff2152c23685ff09ca483c5088b0311321ebc4ac85990fca240c48d84f904320394055887e8007060433080030a961e64120899705450906001854b0f321c542698a5514b215442a78181061e04ec3d886610ca21fe488b91890426180c1f58a2510120f2c4cd817f1182286419c826b02ba048443788a91082215c34183630481000e0c0830f0f6219443fc81ff000622620ffc017030219844a8899703fe483c151c213053b180c1f5849a83ff323c0ff8201970e32e20ffc30f07d648a2001c181061e005c09d87b10bc2445c0018c8f170e32e41f587132c220f1440481ff13360d9c4608a1880071f0c09d86610ca21fe4269871523121a04100821308da17fc9078a111606000c4ac84bf0b32240c27c80e50eae144c29442138426340a100c7150ff2194426991890e6a06048cd830f02761a943d886610c060fac24d85ed14fa26744cd817d02fe47dc460920f0cda0ce419a8a5919ee119c0ae81210d3e21bc11c8201108107fe6078b8719721c4c58d86a526f232b4353927319661ee464041bf853a215a00bc13b03021ec433086510ff2005c153854b037e289c5118b7d18821c5c10b830f07d20a0c0ff82a324722a8c154826902360794052811d10be0ce44ee88ad118622f40be91f7222e226433693b508d2211442b836d05390a8e1f4830f042e152c3d888b511820b74132c3350fce32da08dc28307d20c3c10b87170a961ec4429884710be22a4103811b04ca0aa445a88b3129a230416e9117066a0f2c9da817f06ce0a74336885908d2210214ec687048109960f280a4840f0a0c1f4830f042e1c5c3d889dd150a05fc05241ff8d6e32da0f2c3e9010a135c3c841bf8cc2005c153854b030217fc0df821716062f6400141bf802e2ddc09d8661054e2e7435286a9025a2e549bc8b6a802f005c09d81bf19721004b308cb70d6232ca0dfcb7d03020fbc10b8c8f02761a943d8860125ba266c46091ad181e4de4b0a401782761a940c087b1002e2e141cc8d03042e0fd430192dd133623048d68c1926f2582200bc13b0302005c4e889d501622e7c2008cbb0ca2564427282071272245c24e832b0ee61f945ce40b18bfe11b438a84d30f620fc440480b1133a266c8fb9179122e483c27d94ef0432085404284bd01ca47a200bc1810f62005c10b870107de1394508895912b605ec04f891b118a12748d68119037e4c6c61c41bf880206fa09dc13b03fe20fc65b413b83fe06043d886510ff2134c132854b0e1e11b42ff81e510ee43bc171895112b2466c48d9591093a021408d813b0b9e165c2cc845511320c3c1888aa9111504ee132818103fe20fc2a588770bfe0b8c3d884d3027612ec87789591236086429885d31252238c30c426583fe19841098e2b1a0507fe0c081ff0f3209946818603041233f45608b8484cb07fc330821387322e1c15341ff83fe060410992411971084e65987212a6e46f45be863d188108269e692dc83ff17fc2a5887717b20b8a0c0c6610ca21fe45df89ef13d62f54269846d0bfe1c546a8854b0412182c0ff81e521de0b8c09d80e512a225642e684bb2336246cac8849d0432021407f95e310de21d4443891110c2469c05182570536084c11b82650a86144c0c082832311099614d82570eaa0bd43238c6b20424efc80f41ff977e1c542698bd50bfe11b414e84f911fe25342a581ff1232099214ecbd5177e07fc49d9591123212743308d510432578c43c893310ea2444438846d0a9617fc2b984bf13d627bc14e884f0d6a1ae42a189bd10fd0a765ea8bbf08da152c2ff81ff12321c54072931711fe2534132d3cf00ad07fe3528bd50e2a17fc23684d323ee45e490784f9262e099407284bd0546021c14e936103fd0a8e5ea846d0e2a45e498b84d30bfe13e407291f7241e08243308d5113d627bc3288aaf139a1cd42898bf30a86460c2f5890d17f2473410c8915122e466c4cd957110120a8ca2242198a9617fc236849d02be15ca104c71517aa17fc23684d313d627bc4b3887722362c0c49d893904ca12fc8bc891709f24c5c24e80e502be213c030889f129607fc4e6918304122a7c36141ff83fe0a7410c47cb931631ea3d0c283061e11b43808d7112ae254421996488f23152c141830f13ba0f2c46b88d923ee212c87f85710bd9053e0a792d31a5e49ea1ccc3990dba26643c88cfc873320dc1cc86dd8802248a2e5c7a50f4e1e8c5e64113aca6044c0dd43a1ad8624844c2965d25ea45dc5c387cb0f42258c1d082ed23220f842e5883f18c5172e36e85cb107e317236ec83f1769172e2e5883f1809172e2a687f90ca2276445e85cb156d0e86305917709da20fc4b7966113460f8440f86dd15f6173c4b683a1061a2c0494a846d12ae2dba4b7cc5d18964a54631496d98022ff488d8c0292c71f2c97a96bf0efe4aac5c3965d229220fc8bb832116e2318c5da90a115dd2486b618b0910761f2eb618b068f43248492e8c5718aa1e8462482ed107e314a3d0d25d25ea2ffc3e587a5130a)) (q (ReplayFast.packedGroup 6 0x1260248bf910762fda024c54b0cc2354402485730b9a193c0fc8747051d047600180150cc2279a058c003002a198472740499232245c8fb899b21fe01244d08b9e809302c402483f1089102c639f86588157085c38b80b12b7d00ee4bd86de802b005401d9173000500ee01d87ca802b00ec00a8dc118f90056001804901561c4c00a8101009604740bd818117322e0c0be84d5027605fa0c0c17b0c021c4c1fa92dd07da267437584d5116e48e417c8cd2823b040402580ab0302085c3308d510e2618041f88809133623044ce91f72636152c32887f9023a0e5c4e98c32823b4c6c3308d51235a04720c0d31b173205fc5ce417d89aa1fb41f6413ba636538c0bd83e107d902ae14980ab299a2d72055c04b187202846a540159006000c32f81010cc2012c6a8813b0302005441f8b9d1a9602ac0be41818a9619443fc817f173a352c61b821707ea1804186922904124f8435280ab260e344a0bfc54b0ca21fe4358817f13b2254441c9169173d05fe5b58c3902fb1804104413b8a9619443fc8b991a920e5c30092dd04121aa44cd8d3d13a60054619411d96d607b461b41018db22fca01dc03b0096000c080811d05f21b6a08ec003009600ec08086d90006012c01d81010db6000c025803b02021c3408dc437143904063308d5109da2fcc5cc955115362a5c38b80b12b7e0e5a058c63d05060f8c187854b0ca21fe417982f70162255c0d0846b08d2230c45e811b116e445c44c811d0fa248341e5820703ca05f442f88ad037e2112058c2f705e618f438b843307524ed408d88d708d6539201dc003009619846a8803b0e26040430083e71012265c88b919b1336245c05b873103ea54f409d8119037205ec05895a7061e2f2209dc6010a9615d42bc85cd08ca1924284860b099e43d2080c03b107a2d5a01dcb8716ba2e1c6a48bf9061e0efc4158003016e1cc4025854b0cc2354432887f92d2207d4a9e862719b23454080877b2762350c09d8c39073a00ec9f088d5117a4b5419b817b2c1904eeaa085af09b64fe42844101970e2fe4187804b0a9619846a886510ff2226c3e48d4a816356f41f6404b8cc2084c0258c4d0cc20a9c00192ef166602dc14482ff2652596411a91ab0846584a043c1890021012e1cc8c66802f1bf4501829326361d1c20b84df031a595c0164003802e000c0258c4d010e131459940878096005c0018c4d030204ec3cc8c19061a0e6468186030e2a134c3d883f1073a4f244ce899b22f2230419a940f041a13ecad9809f051a1c948ff404b83021ec402585ff0a9611b409d8017010e04042b987eb002e2e1c6a581810f62012c2ff813b002e021c0808a8b05362aa4058410187fa0a345c385ff08da1c54269854b05361a943d886510ff2246448a91f722f2493c8cd920f262e13e437787252b22083410a809f010a03940bd82bf01464a144b0885f06161e3c18e88f511320b4434f819d02021a9c3ea8c3282031c5426985ff08da13e425e8d43247e1b0a055c19b1a81021e00b8b870096000c14d813b0302282450680b118f9012e00180170276060462080870096199c3318b871972021c3d883f11012266c46091ad181e131458d40878c020802025c0031882152c00b813b03021ec40258915122e466c4cd80ab170e021c65c40ab8dc21c4c2f683ff1971012e3d88b8719721c4c025866d129a266c043c3f11011012e5c38cb90e26152c3d885790ae61944199832b1012266c05587728007005c09d81810f62178400186650096265c0438c8f170e32e4b0883eb1011021e0258997122a23f409d80030cce060410a866500660c3c00b829b0f621984269829d0426152c2ff9317093a08642b984f901ca0ccc25f8101109e4734a2280a3010e236a080cb871561012e09d80030cce060410786650066005c14d866123360404269804b14b207fc109860307d60a7414c91c9133a05f40bf854f050907fe0258a59030204ec00b80030202445c333820f0cca00cc187829b0f62198432887f903fe099444c854f0aa2179c2f1821309a60c3c1f5829d079626741438285a2f2211427c84fb10be0394051426594b2134c8cd87750426180c14e85ed133a05f40bf917909f213ec25e80e5050a51120ffc04b14b2060409d801700060404269919b0cce083c3328033061e0a6c3d886610ca21fe42a682131132180c14e85a10bda267444b817d02fe45e442284f909f6217c07294448097060409d801700060404269919b0cce083c3328033061e0a6c3d886610ca21fe42a585ff12ce564444c817d02fe07fc13285a10b32225c02585731232245c8bc899b262e0a7407294451562581a132c1ff030204ec00b80030202466cac8817f02fa0c3c3d886510ff2152c44c89670bfe134c333820f0cca00cc14d866104ca012c2b984bd1232245c8bc899b262e0a74072944515620a1642f88df108a225c2878685092d09960c0813b061e000c3328667002e04048cd89670f6219443fc854b113207fc2ff84d30cc21f9413284f922f2267414e8d4a84cb04ec25f818100060854019830f077e1ec43308265023a08640b2891d122e23144cd8337053a20aa132c5d31252238c30c85331552535a0ffcb87002d04065c387b10ca2323c2a586670cca178465c961107d620244cd89170ae60c3c3fc854b113202ae3f28cb68007) (q (ReplayFast.packedGroup 6 0x194c3288e35021e04443bf8787014a38641c8823f115621c447380910f7e375c72d85b510e5044672b805b007e1642087cd4d04ba09ac1318e191cda381c1c3838d076d016e0058df10ace003c32a8651021e017c23988e7111e016a087c5ab022255d40058df10ace00fc6d18031001e195432880bd08e6239c4778879012254d46eb800503a2213c06d8d80817b12d472f40598132002c6f88567007e368c1af86570caa194c328837d1c32035411f88ab115a21c44738869012254d42398dd7000e01640e880bd1b01035612f83511cd902662b3803f1b460d7c00786570caa194c32883290a4a0df470c812710de21d445488eb047e017c239400b8ace00fc6d1816d001e35340058525062a0a841be83810e92111472f8e190b4e071c6eb804500ba395c6c080ff096a037c9ac400b8ace353406a8e6d0aa638a400588ef00a2395c2c0857b0de20e1471a84331ca5002e06a8e6d0ace00fc6d18d4d0ca221e4453811d1bae11142d5810f1cae160404c86f11c0e002c71a410f821a070c2858e5b088a165432a865300a212b492540d581aa159c01f8da3021e395c02888e511de21e408e88f11bae02c4222411d801e4d7a087c35f1a9a195c32985810af61bc471a826b047e38641c3838d0a7d03562b3803f1b46003c6a68651115622c4438889f11ce23ec0288e570b0215ec3788e350016381c04c8e6d016211149af8dd68163195432985950b6a396c25984948133131c2a9950f1ab209e401582050b920b14a3d405d84b6097c71485531cd9014632a8651013100fe1af8d4d0cae19543298651007e01746f88e6700a2455405881b10ace160c70c8d5d1cae08fc27b88ab11ce11d2028c03f00ba37c41af8d4d0cae1954329865100a2386411f88ab11ce03542b385831cae026604c8e5e81ab07d450b405180a20d5401f805d1be22dfc73581051cce35341c68203097210bc09881b10b5615946ae823308be116c6c08e5b0da6395a01fc0511c6a05b46a6825704ce097413582631c5238647368e07070e0e34058834509961d6472f8e5700c601ac2d580f51b0200fc6ae83cf1cb502c61c3838d057501760288e3506be195c329805d115208fc70c80a58712028e21a8e5280bb003c446805b8d12397a028c16d001e35344b4837506fa0e040a282bb1c3219ec1d7834b026201140398e5714e2381ca59803504b207d472f84591be1003e6a686570ca6016c0078df102b6058c0b081551b46398c71a8dbd00a20d7c1ba837d07020aec70c935301a901460078df102aa36f40ad8da3020a058471a81631cc601740a88d4d0caa194c328822113fe4ffc2ca85670b06396ca5c8e56801f003c02880551b7a054c0d28da280ab070c5164051801e015402e86551bae014471a816502ba055c7318da31b7a2dfc69782211cd6071c2ca85b51b02396c029c517142501466eb80a31b46054c6de815f1cc6003c6a6805103ee07d408740519bae028c6d181531b7a057c73180ff00a6014402d81510cae19540528965115221040448d810162047470c40a5801e52dc736805d00b6194c32886bf027a48ca051c00f00aa014c02881510cae19540d88e671aba021405181431b7a040c420885b0149050e0d88d5d1a5e071c6c0927f154238a4703829f0581028e0d88d5d010a003c02a805b02a20d2c06a8e071142217c051829f2b0638a209ec27b1c89035632b86510279003e02a805b0cae194c1af800f1cc6057c0ac81651b4636f471a81a506fa375c70c823f1156473406a413d86520d2c0a140d58362399c6ae8085014b029427a8e5e801f03546de81531b460d7c02a805300a2195c32a81a50362399c6eb8d5d02060214420800f10b62204a45813d1cae165433d418d810a06060d88d5c82ff02240bec1a51bad050e10d8e0681ab07d41af805300a2016c32b86550ca603546c0814301f604340828dd71b4602240ae88431c6a22ac1be823f1c31050e1af805d00b605446a686570caa194c9f1850b21da16542d58e5b0972125447c88af047e050a06ac05d00b605446a686550ca603bc06a93e30a1643b42ca85ab1cb612e424a88f9115e04740a1ce1906fa0e1c71a82bb02ba368a06ac05d00b6054432b86550ca600a40108143020a03546d1850d02ba38d41be83811c3208f445888fb0926396c26182230a6d047632b96888163071c077827106fa4e8c51a8a7126564fbc46393d68097012c67740ab8c4a12e4215404990ba1a2200ad3370435004669b91771a95000e3308003002a1c8c00891b727f21c8c26c96af0e8a4864b46838305a60c042648789133d00460588003002a012c2f0811d0092198439185012b1202ac3e084db0e060b9c2ae827d09c600440be864f03f206c4a4a84291eda5a14a71957282fb1a9439186612b0e50841b085d90c82550496281f313fa55cc07c968513bd0046391840b036a06bc2ea864f0022151432040ab89b61c8cb3d9201220e17ac17387850f0e06d40db81af04fa4f04327958728420c1cad2816d022e00b2024c661002a000c02580b1023a02d423293f922a2012488381b50c9e561c39191bd013e02ac09d89fc8157441c1f087230cc202ac07c813b8e8e16bc8d991930dbd02ae3fe90ff12b622e43e882810e8e1502024c7230cc2354427680490c022fe45568ab1173e352c05586e518f9) (ReplayFast.packedGroup 6 0x21e42e880910b2a43e46eb4005800e00cc6978e5f000a38a4329865100b605a499592c9008a253c45180211cda09a425e875d0d7d008601080270052368c6a680a31c6a0e7c13381532a1e381a022c033000e016c9648021004e00a49958169008a375c6978da31a9a21d40238e6d014638d41cf950f0556381a051c55f0772171c1a687df2975011e4978033000e016c99585951a5e368c01880051c52397c075800f04d2011c73187eb10fd016e0028e2908a237c2022c007006634bc6d18031000a38a472f80eb001e0154944946521f237c471a8e630b2a099c25d801b126224bc45289451372469c0a981111cb601147038e6d1c32080ca274033800a38a4003805b00aa074c019405b800a38a402d8e6b0396077c019c0331be1016e6eb8e5f00b6398c25d80051c5203ac003800f1a9a028c72d84c108ae02bc0e38d810a2a030c485886910da13b44968913064a25242a187bb0ace1d742e88e6d0b2a129434a8782815f016c30586468147397c02d8e630c1612ec0028e2901d619542878597142636040e3864680b7001471480071a9a05b40588df10146375c02d8da30b0627fc05740a39cbe001c32a947f021a27d40e88e6b27fe16546c08e5b29524e94220405b816237c40028e2900b60224051405b81fe02c46f88031000a38a472f80eb001e195c32a868928c222342b3805b108102c672f80070cae195432980550396071c6eb8e6b1b020abc02080891cb6030c9ff886701f6041442180311b4502be2258e34814736040ed80338872394a00dc00f0ea6399a002c0b71c6a006c01980a30b2a37c472f8e63097603a4003800514ae191a002ce63001e368c73380310ada1d4c8f6892b125e001443891a7074e049a051c01b1be2397c0748007001e195c32a82211b4600c40518d81008202c407d810d1bae022405740b18146360402080070442368c018801b1be2397c0198e63097603a405b8e35001e474c0078d4d2a16214c736826304ba381c1568e188147006c6f880b71c6a0b5c05140af90825302019c01b1be202dc71a8e5f000e003c32b865502da131c0198e6d04fa26bc0cc8d8101ea01046ae802f010602bc0a5822101f6368c9f68240815f19542ca85b10b6a39ac72d80af274a52a2019c16d01d2001c00786570caa09ac25e80331c0e09d4031806b01ea36046ae8041005e4e640418047108203ec0a5403384d6001c019804713ea08846eb8da30586054a00dc0b71c6a001c32986510036398c2638553019e0354736837904ea386470380b10442368c19892a2816300cc32986510162011c05f88f8803703dc0b480b71c6a397c32b8653003605d40318e1904ae09f4736811126de259200dc4bb02d2001c32a8653099213047368e5b0222259447884952a36165400d8e6a816f001c4ba400ba2aa159c16a4007801e043c70c800702d602dc72b800b04ae097c12d8e6d1c52066407b80f101ea37c46c08b351ab9002e0058e63028612ec72f414386be195c329810f1c3208fc3288007028622c44a588af1b4600c405b8e5702d601140058e63001e214406b86311cda1fac3604143816e395c003838106ea043c70c835f1a9a195c3298651020a196c8aa93910652381c12c9354816f001c0878e190016398c1af86570caa194c32884b7028a368c082814304b2381c9c88567016e11ca0a2c00b1cc612dc0878e1906be195c329803f016f23b44578242800f043c70c800b1cc60d7c32b86531c6a097411f88ab11ce05146d180071cae02a625b803e800f38d40878e1904ba0d7c32b8653047e22ac44f81451b46054c70385250016398c458894b022239b443891cd001e13246ac86752a1e0a6c015848728f6159c27680b70242357400380a882a7195c3288331043505160058e631c6a0d7c32b8653021e386412e823f1162252c0888e6d115647346a681670286395c264814522aa15fc2c383851ca610d46f881a50362375c6ae802f02a609f413c8e2906ba381a0a9c35f0cae194c0878e1904ba08fc45780450016398c03180d7143e397a0a8c27d033105162648355068a09e433a94bc82870d7c32b8653021e386411f88ab11ce002c73186550ca212dc09ec473023b15ac73341118ca619443f8826b097e1b0201fc6550ca215bc239400b82da00fc088800b1c320df471a852504d6098c1338e6d1c0e38a42658d5505fa09b2005c1110016353412e825904be047471a8e071cda1f8c2d585b506ea132c37c411d84ba097c71a94b31cd90446005803f1b4600c40b6835f001e195c329810f1c32011411f88a9022237c408e813d1b02036c42384ab0bbd04f608e8111007e527c0dd411d86be195c329810f1c3208fc45888fb0caa0472088c35f0cae194c0878e19047e22c447d8655022204762ca85b10b6a39ac72d94a91cbd04461af86570ca6043c70c823f115621c4005803f1b4605b42228dd71cce04742b883c91cad043e1be83891c6a10dc72940518132014206ac26f019d011e2da8e5b008e003c05884b3298d029621a8e34813315c4733405b808e4ff472d405981d2397a005cd4d001637c402c85810af61bc41c280a31c6901660058df10ace00fc6d1835f0cae194c3288e570132016c1be80591c32035411f88ab10e2239ca9a87bf01f6142c72d405b9cae016c0058df10ace00fc6d1835f0cae))))) (q (q (q (ReplayFast.packedGroup 6 0x3c32b8655006200d42b38121048221e40408943007e16543218e6b0b46087c72d84ed064a02e406e803c807f00149ae8dbc806b001c72b801b1cc6399c26385c90042375c01f8643000e395c00d8e63098e397c0028dbd1cd625cc01a88851cb6237422b93f90c2a1434a5191530b5216cc3a686c704920b3201fc177000e395c26394be8043008400d8e63000e395c01f8e670ace00146de81a51b4603f40bb84c71cbe010c00786570ca603944f681211b0221bc07788a900c6095c11e93591c3212f429a8e6c807f001c72b801b1cc600146de803f0b2a190c73585a31cb64fe44a4929b0e52069cad1403f800a36f40038e57034a368c07e80311cbe010c32b865512e621f442180351cb64fe44a48729034e3574ad18083278a360201ac6550ca60ac2010c1a71ab9006e0108df11cbe006c6d180051b7a00d4081817c806b397c0108df10036368c01f8d81006a011c0d2818d1bad00d60028dbd0b3600d47354047800a36f402186570caa164c43e8047108500fe72f80211be2006c6d1803f0082011e01781808083037c0038e57000a36f4021800f0cae1954421804110fa143428881391cb6165494d403f803605fc6d1401b800e395c0028dbd008600c407e803f1cd6006c2ca859d006a396c6c0929b01be14340208083011235740d38dd68083195c32a898c803700146de84bb12e62214499801a807f00146de80fd0976001c72b86550ca6166ca188973171e0e8c2b388811cb6252448884ed24c636043f787eb1c6a367c73640219cbe03a40108da3007e15b4733403f800a52846de4035800e395c0028dbd0b2a1674a2f8e5a8043397c0f785cd0c8e03a425d80071cae00146de80350ace0b542ca859d1cb6517c94d8d810a1a00848eb888d105d008699c94a7004100d607484bb000e395c0028dbd001e07c444688f1006a396c4a484ed112a143494d85951a1208a4010c0211bad00d632a86530b3a125200ace3502a6381a003ce5f0ca2195400380bd08e213bc7334007817a001a005c0051b7a195c3298173075a355471a8d451c31001e0038df100b201046d1803511de002c73180051b7a010c007806104ae0054714826704c238d4703834b19b900560028dbd0086003c477803500c2095c0058e630082368c0b988e71cbe00546c0806b099639b444e803e802b002c73180411b4605cc474885f11ca23c401a80451cb6005407a851f1ab9011632a86530a22124a020c8ef10f200146de800f0c72399a01fc2d31c3100ce6a6826704b609a41308e351c3239b470394b70406270ca598697067a019429f400b800e37c44778879000a36f40058da301fa15bca9a402183563572005c03511ca23bc0038df10016375c474894111ce24ac007811d0356399c6ae84f70c1220ec8f5400b90f600146de8043001e195c32a8227020607ac2ca859d026e21047358e5b06be02240428d811aba148c9a681e11ca60dac70c82d3225e38a473680e704d20182003c8e5006a002c0108e630ade001c6d14021817a23a442f88ef11ca00d40028dbd0086003c32b86551cbe008406b80f701de03cc0308e291b02357402e826704c2029c0418e191c6a381c14d8841143603f46d140219cbe05dc05e88e511e200d40028dbd002a396ca4e86431cd5005647788ed000a36f4021800f0ca619442618a7104ae018406f80eb1b0238a44d78175076609d47368e191c6a02fc703400b91de21e40028dbd00164dac6d1400b91ca00d4003c0051b7a010c32b8655036206946ae8dd7010a040c4204005801e19543288007000a395c0108da3020a08842ca800b1cb64ffc73184b727ee00846d18105000e002c72d93ff1cc6001408e8e568017002c00380211b4634bc0e38d810442165400a8e6b00aa375c0028e570caa12b402980d903010086003800b00aa375c0028e57006a195c32a80ff0042071c6c080410112210447280508043001c00580551bae03fc0028e57001e194c9958595004223cc1488e5b0b6a398c2b79385015100860028e5711ce014200ac00b02d2001472b80070ca6072c0a68d2f2656212472d8da30b2a398c25884530c7600fa005c021000e00546eb81d303aa394c73580451b46088400585950066396a022c021002a375c0e88d81000a395c0228e63096e37c4007803f11ce223c1084015800a395c0228e63096e37c400a8da30ade00fc9be8090802b001472b80451cc612dc01080070caa194c32882210b2a00546c081db1ca6002c72d845311e6239c09e400b9be2016400382210b2a001472b80451cc612dc6f88d4d001607dc2de833f0149005600382210b2a011c73580051cae011473184b71be200d40078d4d0cae1954328804101b6002c19481f700a6396c2df85bb0b7a1d6419f8e071c6a098c00a4047800a395c0228e63004237c400381dd1b02124452b8da2808b05b400380451b72375c6f882211b46052c07d8021000a395c00780471cb649ac28684e101a63602023c00f0ca202645144045804237c40028e570ca616542d885b51cd6396c256845311be21a44a380331bae01146c081db1ca6011c40d8618808f396c2878e5e808b036c4674033800a395c256865308a6237c0108df103a2360428b94e8804337c40038d2f0042398ca3281ba8043001c6978da3000a395c00784b70ade00fc47388ef1256) (ReplayFast.packedGroup 6 0x1fec3d0828317922f7c39b911917de43dc5d340ed973231dc3d08bf281d7203cb3b8810800303a45c3965d222245dc02680012cc22d343e5847701d900060748b872cba44448bb804d054e0f84075846d035213b40768b7718f62eec41f80a1042e31dc60487210e8e029cb2395571fe210bc2288001050235c2076d177054e2b243d08ade81d745dc5a640e9a2ee2d345c3965d222245dc02682a701d22efc883872d09ba26540d789e70201013609491910f6e013438840e98ace03a458d911122ee441c39684dd132a06bc4f3850908ca43fc4ad88c516b6085c41f95bb18ed03a65c38ac881cb0f3407283db18c245dc68d8b872cba2e345f280e91a3e1c3417c811a81d303941ed8c6122ee346cb2e8be5170e2e3431e86a507ca0bb48a48747054e202c69180e723661e843548c9881cb0f6c07240e78f0e07d48cc864e81cb597407280e7106a45dc1e68411170e015c1cb8d190e1a2e2a073c0e522ee0bb441a83cd0f6a2e1cb308b8b00ae34641f0863d0f421a9471d8c9c81cb0f343cb4051ac8e122ca8a805080d701ac17680411a2d01ae68c806b106a01a497a8d1a81b7557406d40df81c220ec41a8cca81bb09fc1c540db99fe20d468140bd808202f206cc7d3120d035e9d89459198d01be3c696c4808320fc020873901ae201406c883716b62e1cb2e83cd173a015c00886e709aa000c0379191080231ea06cd6c30082035c4c28b3f09aa1ce4b2e917700ae2d245c38ac500de1b7458340418082036431686291645036602080db0c5627ca020c041106e5a445ad404181b2035c95596c3169e2cfc59186530ff2073c2028041166e15348e087c3170e59748bb8ac500ae20a45a4803d0edd036606b898501b6187406c40db906e335a06cc0d724c21a2c4c040d78eaa2d845f186930eaa4e045b040d580ca1214097812b0f7600b4032847b0b124f9c43140c3a0fa144483d40bf906a352205ec3971076128a05bcc37106230d2058c3f9034a0c5c97d40af83ee0d0a054c1f7067614fa053d3c1230a1d9a04cc10702e101ae84b862280d32bac0358c2300d230a449f8c250efe20ec8a48c2680d720fc6124069906a309202ec3df035e0f5a017c22b005e018a005c64f001604c402e400b8016234c8a293e500d254c420c840880d30c5c1ab800b0eda32bc1c5405d8016106c18b876d03ee200c02e8357195e029a02ec1730bbe1514325400ba5d2064418b864f100607dc325854501524ba4083805d0056002c2be82e50ac9002e054864f062e200c0fb864b0a8a4ba402e802b05260da48a282d702e614fc19380690262002c1b996af0c8101a60b9855d026252c202ec31705260da48a2880303ee1514083802d00ba139c0918069064e190202ec31701320a4c1b4914505ae200c0fb85450cf605cc3b0965b0606018c538806b246a176cb57804f0f1a1904b1c805d0e4a028a054c31706ae026432780a7a9c60e2a052c5f50715028e1188890813309ec3e64097860a557a049c61f0305024648281830bba176c37a836081131cb426e96612c3e06bc4ca403bad4200ea042cd1f000634ca023c0470d663492041c35306b60c541c540818d5e1222035d589051d018627f85b880bf12a4266405d832a19048fe809708c20c9a02dc725058d0166182950880ab20ec02b40538d4654fc34f4051a77e1db2027c56108c5012630f88ca808f20c41cd4045877e1ab2021c31b030d00be3dd802e801716cc00540418c7e013a01fc28b043900f62e58bea806b1e042c540339a72000c692403180062d32017c47f0a72596a010c3231a7d006e2a98644802b190c64f400f89960eca004c4af0011002e261801518e1001e13c867529e64db2002c0071cae00146de8e5f0036398c263800b1be203a40078031005e368c6ae81730b0606ac6eb94bf1a1100563ef85de801f00546ae8e5f001637c407480071cae006c73184c7000a36f40078e6709ea1a2411481c10b2a05cc2c185de802b397c0058df10042001c72b80350036398c0d58da3000a36f407e809301d2003c3449461111a223c449856710f6227c4889423287a16540198e5b08ae4a6c4a4850d09da2254afd805f1cda4db4a598014806b00846c080351b4600146de80fd001637c46c08e5f01d2001c72b801b1cc6131c007868928c22234449856711e221ec48894230b2a00f472d929b12924fe4286913f09da447c29d86290c561d540fe403d895e011201ac00b1be2397c00781ab1aba399c02494d28043397c0028dbd1bae040c0108d8101120102010c00b1be200146de8dd71cbe03a40038e57004202040428d5d1a1251a42ca80331cb6517c32540339cbe002c6f8800f06be03a40038e570036398c26380051b7a010c4668257006603b4714817905ae0b4c1b24021800a36f408180430cae1954421888f001637c472f800f0d11002e0038e570036398c2638e5f000a36f4021800f0cae19540bb80211bae040c01a8d5d005e03940428843108221bc42d803d1b0203bc03182570016213c6d184af29564d7c6cd8e5a807b00146de81030081002e32a8657000a36f40108dd7020600d46ae802f0086021442188ab1cbe03940038e570036398c263800f00ea095c427800b097a39b201ac0350362368a01ac0071cae006c7318e67098e172407980051b7a00846eb81030086)) (q (ReplayFast.packedGroup 6 0x24043918501001e136c3a391b32a7e1b7c180855b2cf6140c16580052d86008432781b5265606c49668923073e00d453684290b8241fc83d859d1f6900863a386df06061c8c28080052d8608ec6ce8901001e0c04271855b2cf646cc28182cb2b0e0b241c583610bba05cc01082d1103e2854a10841f0002140426d953f0f1600042e685010e061a942ad807303ee19cc2058a6d000620ec02b8125089e030c79540738002182c38481130cfe0bac1a0854700063614033c321102a2bb2010c74723fa24d4ab6877f0d2e19fca1040058002367448087230a02003c3a386df0602138c30584db2366140c04f855b2cf60b2c320808703ea193cac3838b06c217740b9816d000a00840dd82eb077a01c40338831180d019e03883e105e2019a038c00101f21a44b4083d10c2e111a035c001106a31e2033c00106b20834418869b2426269445b82a50d5500860eb96c8800b0004180838b010e48dc26d84cf0d4a1c8c11c806b02f606140d78067073e093c1018a6d026a508433f80050f3e011c2a685ef127624e43bd897f03e61a344188020801f1d1c36f830109c60c0c8d9872325ea19040fa864f2b0e003c1b0813f071e0934035818500cd005e043801680db00045b0406980021a6a02cc5b715dd01460b687328097146c1708c60807b1d0403186cb00b100c69378d3480374d6c37a876a800300044c28b8700360bb401887b5007a012c5c5812d25ea2da2025c04b007b00044c2801b05da00c43da91490efe46bc30591c10e4246f44d18bd722ee59745c38c5f18b62ec46218b6f189e0eac3e48717042e15242e787f3048e1a94190807105a247ea018c01b22921dfc000874300621c848de8bd705da45dcb2e803d00a22bec5808afd159a2c1c51585cf0e2e085c1d587c915ee46cc35287f280a300f4025c01b0002268c20680312cc20f848bb965d05da4bd428e804b276a0c3c46a88c103422d24034812d1655012e02b880715a500f60008b87003600c41768721237a4bd45628ab7157a04b455a401b803600c400080412cba45dc1cb8b8725ea2bbc2db8ac3160a2b64b3a8b4680635b0c000401b8dba0002001caf912e22b92000c0312cba00042f09177010a2e1c01880032cba00042f09177007a193c325804b2c4201443138a0b08263374045801b0ffa1c8406b959b0e8e023a028c003106a597402b8031009610041f08b8722ee2c1c5978ac516921e8448f404b807a192c3278401170e00c4001965d000245dc900804b029206bc0db8051016a01b450585b10c96193c50585ad00f201f442a87870efe1784039807f085604ec00d407f83920e4c1da407380ae4614213826f0c9a10ac6868b07158a21345a4406d806200f43278149016a06bc0db80510e5a192c5c380010bc245dc0368309018a561c3de836080db00f4018864f2cba00042f0917700e5014690087870f0a1dfc396864b0c9e2e1c018965d000217848bb87fd0c4e18ac505823719ba01b4028807381ae006a028ca0b00e60c24ac38e3b0dae01acad28a1505660142036c627141601cc0ef816d0392177cac3830880d70b4416981e280a3045c0f18067059d00f6018965d000217848bb81b5007a279c00d403d836a07d40188003000245dc01e86452c420144066860f0c2220d41fd8b37048a2c8a028c1f5162e012e41a8002807b07d4001881d0c8606cc0da81a903f22e1c01880032cba00048bb806b0e42014441a8057007a012c03f94950ed9012e068844d060e01b201ec07d286608dc07440319462000eb2e80010bc245dc07580e500025974075800322ee012c69b80a100d22fa42f0803d0ff231a4187803103ea193c32585cd0c16189c3158d0b199e208c696801b01ce4522075c12905da193c0fa804116ad03962008085acc2006a035c5e100370fec02080848003000400d84012cc20dc200dc00101ca2d0c3cb917701ca00045c3965d01d659841f082ed0f6a01ac07680571716006c7b8863c81db03940008835168503ae1fd8b4281af1c8421f40a78e8e220a00dcc9d00ae2e2c68c87a118bd000606b8721000258ec008c64b05ce006c2ae400181ae00440004089a012114482c40118c360044209872105da02245c3965d22ee1ff4053864f2c42282c0398cdd0e8e1c14045c08b089e0342053d66105da1c84b2e81f9035206cc0da8643132a1becac282e7014e46e4074c0d101d21af407584f11f0e0cc481940eb8ebe3b6a074c0e909de13d475783311db103a607484f7205e0cc47c140e99d963bec7588ef30fde50e206bc3fb000103460688eed21250226b2e804d906a015a008c08907f50006072800101d60f84930860b27be576c07484ed2cba45dc5c39111009a0a9c6a888050ffa035c4ca86fb09ce561407680a701de31a45f48ccf1a1600443fd830f07aa173c41185c281df182c0778b6716ee2e0c5c480f9173a1fec18785cf104655045ca40ef88da182c27680ef241e256448d80f301e231ec3d0805681e731643d08bde81e315242e790310aee01cc32181190e0a06e2077c21717922f7c02b89fd0a92173c123954117dd03b65a6804101d9035e00080eb07c2498430580e92cba45dc5c39111009a0a9c6a886f50e4217ec2a38b4d01da2b2432893df2bb60be40778bbb188e31643808d7101ae2544374832127c243dc60440ef8ca2) (ReplayFast.packedGroup 6 0x1fec03e8cd1241a03a411680da80fb183426888d711aa236448488c910960dbc4de823907a6041cae3848f09e61462011c283004501ee203812680cf062c31085f90df61c1cae48563078212648c081f513b60934aab842323560bbc9c882d880ab0154b61806680ef1204281898f016a18da033c83b10622e7202ac83b1589002e418800b00ce0fcc41d80e51739002e03383e129c6019c03b80552a9202c4005806c80ef0394033c06707ce010e41d883118f500d6098804306b61094391874524d258ac8db9347016a11f410280630bba00d2033c3e700ce0e84045406790d620f41f093291a8d01561f8805480bf009491e4023882a1ddc40b4009818a002200ac62927961df432280110029002668988310235000e979809d25ea002405e800902665b0c3a88935104e4a9c3ff809b00ee01ec04a867d00064d348e282df13ce00943b1805e8007026c03e92f50ea20254099807b2d8601dc41387ff1582002402092f3013a496c30f8935254e008c0338707051e000a033c07700f619f403e82ef04aa00ac03389e709d61d8402f4067817213f401040038a5e019c250800302ae050c04287190e55026e099809b0602040a011c751126a008c14a80e28207032c32740098012025404d8108812b5b0c97a8751126a4a9c03b807d012a14aa004d6c3014a04cc97992f524b649ec3c6877f0b12209c95389350e765b0c3ff814f013a1e3c30f8ac1027611f49c484c90c9e06cc9678145065a002416983651856307c60681030c062a9a004c13325ea4bcc3bf8827254e24d439d96c30ffe053c04e811715e20024583413b825e0c1a099d2f5126a042409984210276176c066413ba5ea24d4b61882724b61734979809d0c3e4a9c29780670942000c0ab80d910761804597413382124bcc04e92f524b6187c3a896c3126a209c95387ff0266106c2ed958705be1c2c29780670942000c0a1872a82675b0c953934d24b6190c04d92672d060c1a04dc751126a1dac51b876d04e6026a084d6c3014902be0dc81bd015e04ca072c93d01a3107c04e401380261912067c0cf132502960208397107603fa04ed2a70f1a1e3c98c91b5013a499439780a4813b1f748da861f0fb65b0c3c7931921f249d40d79629035206b404e40cd8bba0c1a04ec3b50a3a0274796843d1e35027604e80cd1d9e40247cd8f4905b604ec13b40cd966a10f477340a5a78a2f040e4400b87f2002a051c193003d022e61e883b01c9016e23f812f00c5009e35980ee803b3f545178fce802706c40d981a500b2190c00e80270cf605bc09885df27f6282c26580a303ea004c3ff81f70a06190c02d91af22261e343ee80a5010a034422180cd139204242d1808a8213204c85a40a383ee4e8494083172a9254c437b86770145016e97a80bc80b307d400640278366069433d864302de01640fa8027026616142be81490212016c0d293248213200c1da897d063a0f6202dc50300c2110c06840278cf6009c09581091416177c26592b1028a0a24006801321d65afc3bf822f00b60e5c41d815a80b307d402c92f5001901660d2867b0c8601640fa816106e6167c2154161876a140c28e80d11fce420484185e5162501660fa83b50082003428e93232226016483c415f899605e403140a9a41a0a0c3fb88d68013103c1f3800880ff0d1cb3f40319002587403f8349015217c40dc40099e663efc85590a7001242a2000c001006102f600080bc808f000402340bf800202fa05bc001016d0206000808081bf000406f4061800201820aec00123a100ce000803282b70004251415980022e920abc0010f15054e0008726829b000417d414b80020f42022c00100890526000846e828b000453641438002232a09ec001136104ee00089c082730004b4241378002301a09ac001198504b60008d388253000459c412780022c92092c00115e5048e0008d34824300045cd411d8002335208dc0011a21045e0008b58822b0004690411380022d02088c0011a05043e0008c38821b0004584410780022d42082c0011a7d040e0008c34820300046a540ff80022d5207ec0011a2903ee0008c7c81f300046a140f380023362078c001173d03be0008d2481db000420540eb80022fe2074c00115b9039e0008b1881cb000461f40db80022b1a06bc001169500262ce8008807f0c7c01f40c5ad862cda061c001016e00341f380010c6a57d403086012b6e011a050c7430dbe09f4b5e409f8002102404cc7dd1c95022e97a91b50941012600080490082351c5aa404997ae1d0c36f808b009220ec5838b37165e2c5c302875b25ea2bc2045c04900024bd43c5404980021d0c36f8bd701162d645988b391632203459291b50c16187c0248b410c0e2a7c5a8962f1695022e41d8b2f236a2f5c59b897715e21f5c3d587430dbe2c5c305861f167e478441983e12ab6015a042c79d0e9d01fe0de81c1022a0262006c00108110026004800d144101ce0008c0707a101760fb813100ca1642010c0010e8e1b7c18084e3000a189c5eb8408801f000406d4005800201743a386df0602138c30587230a0224041658d9d001e001401080872d861b544188070804300146ce89010e461404007805d0e8e1b7c18084e30ab6140c320802109410176281872312be561c2ee836080431d1c39185d5083e0172002c0011b3a))) (q (q (ReplayFast.packedGroup 6 0x17e074807b036e0b6409080952a22017c03e86410de6108c37881e2819b010406694b5004104d609a80f301fa183401341478c1604ca030c12700c1050e0ec864a81cb0394005814300e60fbc0264143801603ac1f780f081cb03940a241418c9651fc327413d8c3604ca01dc5dd007504ee0998621000904ce325812f83ea0012094c66f195e01ea062c041018901ce03980f080df01bc0144127ad860012092c2d700f504860dc82b72b3501fe1c591b900fe4dc425c837f041502c602080c2811f200404785dd0bb64d6c37d8041012d023e2f98041016100f60478113007901ce41a8120800b010400240658cf20194095874b0b1100b60ac83c7106201cc014400d805a0032015c02b001900ee01d800c80ef01dc0064005800a003200ac015001900be017800c806b00d4006401b8036003200bc0170019047e2fb800c807b00f400640218042003208dd6990019025e04b800c822f14840064113839a0032087c99300190436a0d800c821319f40064107994e0032036c06d0019040e283800c81ff234c00640f785960032074c55d0019039e173800c81c743ec00640dd860e003206dc3050019035e20d800c81ab092c00640d1ac860032067d65b00190336501800c81935ac400640c792020032062c62f0019030e560800c817f38ec00640bd851e003205dd6a7001902e6ac3800c816f585c00640b18cba0032057d1b30019029ea38800c814b4c5400640a1a432003204fc6c500190276367800c81371b3400640998d92003204ac7470019024e3a2800c81231d04006408f8e4a0032045c7230019022638f800c810f0bfc00640858ed6003203ec765001901ee3b6800c80e75b0c28e400d9a8e0032036c745121d01a6b08815c805b58b4016406784fe057a027c4e7009d003600696c301fd00463e287cf0011003605f839680070044001800c805302dc41d810e802301cc001806d00224c6c01640118006010c208802910760042014c00300d201b4033800300d201cc0fa95c10c9e010c20880fd008e01a4036869901be01440fa81010ff610ec21b843d0b9a00a418a807b001e46643d280f9094e208c24783c31fb101ee0fb8747026217742ed8dc9007616bc7fa83af132500a62e680430ff601b4075830f0052040407587a700da003c01988232c3203e2039c0030312010c2088011000606240348043082207d40c5804710761a64028864b09aa05ec30581d50c4e03f43e4854d0bde24ec49c85e90ef620640758315262619c407c40698086104429e807280a31a3c03480f2805b0624ab0879b0f1e1e1c20e8297010e4a842b48293032e200c0fa802d0c9e07d43a3805103c64d040dc86ff025e176c01d80c90ed901ae09680f1042e03aa016c1f50c4e01ac0f4967d268200b405785d71746051a037c835016d01ae0a081e6803b01ac00e405980b205dcac1806f03ea029202cd2f500b101be06e876c80d725e427b84ef1d85010e021806b01f501763f0869c8093067c5ad403bad460c1a017c74700421b7c8d9803b01ee07e40a840298e8e17742ed83072abe1db4076835101190046080800b00820e5c0fa802f1a0212648828d2319ae00ec65b801111122e440044011820200bc68084991a4601041cb81f5007632dc301800b077e00448828049138a1dc461b8cd70f3e1ea40a98001254a00a402a94d50c261b1435d40498202348c3018cd7001601041cb87470fea2624211800901be47843d480bb000258646a0403b8e8e008436f864f08fa0332017c101001601041cb83bf0f5600bc69196c70012012401d89c4809300bc69181010f56002c02083970012030c01dc69919ae037c30b8889173a0b2c65b402f80820e5c1df81010c66019c00489c5018500a6116813100ee1c7c3a38225045600ac01783030ed2068c014805c805f121406a8793011e1b440dc402b83f207ec0174029818e37aa008c1010e321c4c65b80771a6d001600680050e862554001800b10760024206802b00522cfc04f8e4b0c3e004457880d10fb22c5c583863506022cbc04985db019e192a014c00d000a20ec3a189550012002c01d87230e3e2c5c0148b48807700ac006800510761d0c4aa80090016000c3b282d704fa00ec5a4871300522c5c0e2807b0c1a25ac59780490fb21b24037929b057101be45f8503142a03d40ba85dd12bd0126a1088f70c9e22ec281403b801a1d0c3b286a5000600ac16b80051076255400486cd262a2d3c01d807b085a180c3008b1700ee2cba01dc6290a0900ae006800510761d0c36f8b1700922554004800b05ce1dac38f8b4900522cfc30f890480531ea432887f5111215349e4807b133647040e787c301a22bc44bf8313160d005617391a10075004e2c78088802301bc9e140058006001420f810c800b2f5c3a183bf25ea055c0028629238200543be877f00220094014802b0026047c6534005877e0014073807d00f500160018bd70e861ffc39180a10dbe46cc16b84e3038a207c97a8005014e0b440ab8a1511ed01f60868117008203fc03e92f502ae2f5c09492f5024a103c06b87a30ca22b0406d93d9223203a42a6849f022501f602080ff00fa026430f809102ad01f608b8bd702521f24001840d021a044c97a8157024a1eec1d28ac101b604f438e8283241a01f446b873d116e1fa4083407d8626) (ReplayFast.packedGroup 6 0xc2ee8021009a0522010c17302f220942ee802903f217642ee817302f2209401083e10806192c305804300de046c004800500de1f5c0218313056a01f4023807100a20fdc011807280530464040402182e605e40fc8079011a27ec1ab80830632070423c81ba802f0dec0658a62800f001c010400d80820c54b4d8131003604a42ee85db00c600a405a870301d2140c46887e111ed000e020803d0082000c0168017012a02bc03080330f8e0114093800d00f500ce0208017012a02bc0308003065203b4097803314c603a4327800d02e6049cad5810a801b010401d864e800701040028033010e003419480ed028a00b4211800321590116ae794e2807f010403f80e28067010400b807a805b01040198041007e0ca401683b5002e0254064814501da41e4840814b008a0ad4025860300b500fe0208017019200fc19480e4807f010400b812500820ca41da802d0266017c01f8033009100fe7f38f2b000a07d40ef803f2001017e0ec800480b702bc03040498082005c19480c901d900fe06081551f6900f600b80c88053010405a8102802f010400b813b0052030c0394029808200a400b8019106a027c08280a700a20454308805d0086104417485c48053005c352805f016201cc31e805d0085005e0538051008200f441d800110621a9400b806101ee00bc06780cd0c7a010a00bc03d1076000400b883100161eb43528889004e0124021863d007d005e020803d107620c405386a50002002409e81010162033c31e82092422010c3018029002e018201ec041014e1a9404d809d013e0144065803d007f02c402a403d906220ec07e87ad007a00244c1895d126e00fc09d8026807f010400588892c0a018403b8118807b20ec418813d020200f4007968b0c2d00f62eb864e803f07d40a181c88037193c05086448033010400c80330259006607a809301e6006c06b854d00ba03c405e80d3061e1fec3e487a7003203bc32988e1124e029c075860d091e169400285cd0175006602080bd01a61e9c04980f30f92006c06b854d00ba03c418787fb003203e404880d504a603443528099013e045c328889912a245a406f80cb021a00f42ee864e8037006c06280ea8037010402e80f1017a034c1878093003203e428680f5007e03bc048801b26b605ec12980d1023e026404f929b022e031c4c780610e2a025c091806b2a0e028a00dc04100b61f8406a80910dea13a426e85f3142a094400f81130256032c090801a80b71f842178669120900fe02080bd01a600fc08b809301e619ac4ae89532506030c06f403f803203e42aa80bd01a6024c079805d01e21eec94f8061016e037c04780650b1a1624946803f00b502de02084d10f761cf4329830f0ff60a0c1f4871d0f6650dc37688b302f645b49ad89830df61a9405b40bd8276010405380eb012603cc05e80ef091e1cf4329801d0b9a006407c80f50f92017407880d7026a153429382470162249408b80df261201dc03040bd803203e409880a703ee024c00e85db1b9216ba05dc1f50c9d029e03e80048147034c07880df02464afa049c01901f22624002405d808200ce0068004803304ec00c80f32d8e001200ec12f0c9d006602085670b2a017400e85cd01ae152c02780eb026a006405c80bb0bbe03ec09f817300d21a946c280ef013e1f840194069808202fa00cc5950ace0174027813501ea1f2407585cd01ae0184034911b0032045a02ec0410b2a035c2b380f5028e024c02e864f017602860fa80fa80bb16542b38139028e03d43e480d700c201a488d805d022d024e02080930c9e07e40fd8109022e4a5403084d9017901760208089003203ac05080a70c9e09f404d80ca8033010406c801901de1234048809f00b900ce051803280cb023c0324127808e17fc007408f811e04ca022c137008a03c202fc12700bd00c60938030826b049c09a4073824e01ca037c12700dd0126093804880d7049c0354029824e00a2021c1270085009e093802680e3049c038404b824e012a000c1270001052e0938482808f049c0234081824e0202007c127001d0146093805080d3049c0344033824e00ca055c1270155052609389fc8283049c2964139824e0532096c12702950116093804481c3049c0704123824e04e208dc1270d410466093955c822f049c0964111824e335a080c1271a4503f60938d4081f7049c32040f9824e044207ac127020103ce09380fc81e3049c07d40ef824e03e2075c12701e5037e09380f081af049c07740d3824e03aa067c127173902960938d008147149418a85fd046a0e5203fc377023501963dd882d00ca04ac051407d83ea4412027c5cd024e0314023804f00c201f402f8147223501f602080a7014a132c0028041012618ac069845c80bf048c41a812c809f010405d862b000900c606f8046803b01040bc801d01ae177a00ec04102f20164a5985cd04f6045c074805f020601842ef84270776049c32584c7065207dc1af800f0c16033c018804709a6446c2ff80010f4a0d3c08c81b902822e4c00e403182f2177c263842727f609ec02c8801056a013c018878d00fe063c2fd405f808209ec0bc80f500c602e42638a7100b252cc21383bb024e192c0fb807d035e04ec02f407d84f603d403181f7019e54641dd8315022e0d6c0d58005012a030c2119341163d)) (q (ReplayFast.packedGroup 4 0x1e6c21881f503f6190c01580b30156522408380311041002e020808b2cf600541ee40058082000400485db026204ec00380db002e0dec01a8077001a0eec55d40018082002401780410012176c003800101ba01ea000c0410012176c00380dd0082000404a80848003010400480e70806176c09886ef011200043cd878d0af6155c2ac8129021e0014003806301960024098969b03ee01f46e4805322820d641dd8779015a0cba000c04101120fe4004804300c2100c2ed813103ee5ab4012800503ea01f4028800100ce007c15e40018082022437986ef0276011c03a810f1afa01bcaca811b002600043018651003202a4039400982760014b638009023201040048831004e20ec005801100c2001c01c860b01c200140fa886500da177a004c01100c2003c00480468023010400380a7003602e42ef40098012013c00e4009826a259c42589a700ba006441a8043023a006420880112d0d001e4f185d902f217740b980090032004409d800700c2000c412800f008e20d40218127009e04742088036800f02c402089e302f200840b980030bfa01a42ee8006801304ec418800300420ec420180550e36278c00585dd0bb20504013883b001202943008809000a265c8cd96050d320442010c1f90042193a001c00300ae013441d80188043) (q (ReplayFast.packedGroup 1 0x10400481310bb60004002800b000e016405881c1148a4d04aca80ff007d001e02080090276176c0008005001604c4b4d8007259e02341a987950f1e) (ReplayFast.packedGroup 0 0x3003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31804 : (runProg 6 (evenMask 217) (s31804,get4 s31804 0) p31804).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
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
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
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
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6503 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h87 h96 h104 h110 h112 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31804 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u121 (R u117 Z3148 117) 121),Z7434,(R u1 Z4 1)⟩,⟨Z833,Z4408,Z833,Z833⟩,⟨(R u78 Z1536 78),Z5423,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2354,Z6342,Z2354,Z2354⟩⟩,⟨⟨Z175,Z3427,(R Z7693 u110 110),Z175⟩,⟨Z1023,Z4676,Z1023,Z1023⟩,⟨Z1755,Z5662,Z1755,Z1755⟩,⟨Z2618,Z6618,Z2618,Z2618⟩⟩,⟨⟨(R u1 Z396 1),Z3675,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u87 Z1215 87),(R Z4973 u15 15),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z5787 u124 124),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u117 Z2748 117),(R Z6878 u110 110),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3839,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1377,Z5143,Z1377,Z1377⟩,⟨Z2176,Z6061,Z2176,Z2176⟩,⟨(R u121 Z2931 121),Z7145,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3257,Z7510,(R u65 Z28 65)⟩,⟨Z895,Z4506,Z895,Z895⟩,⟨Z1595,Z5487,Z1595,Z1595⟩,⟨(R u112 Z2431 112),(R Z6426 u104 104),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z244,Z3491,(R Z7723 u110 110),Z244⟩,⟨Z1090,(R Z4722 u124 124),Z1090,Z1090⟩,⟨Z1813,Z5693,Z1813,Z1813⟩,⟨Z2662,Z6716,Z2662,Z2662⟩⟩,⟨⟨(R Z462 u14 14),Z3718,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u121 Z1277 121),(R Z5006 u15 15),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2018,(R Z5835 u124 124),Z2018,Z2018⟩,⟨(R u117 Z2781 117),(R Z6965 u104 104),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z644,Z3881,Z644,Z644⟩,⟨Z1398,Z5317,Z1398,Z1398⟩,⟨Z2206,Z6126,Z2206,Z2206⟩,⟨(R u57 Z2947 57),(R Z7198 u110 110),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3317,(R Z7572 u104 104),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z942 u23 23),Z4546,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u32 Z1618 32),Z5531,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2453,Z6503,Z2453,Z2453⟩⟩,⟨⟨(R Z304 u23 23),Z3566,Z7760,(R Z304 u23 23)⟩,⟨Z1124,(R Z4915 u15 15),Z1124,Z1124⟩,⟨(R u68 Z1848 68),(R Z5722 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2690,Z6756,Z2690,Z2690⟩⟩,⟨⟨Z526,Z3745,Z526,Z526⟩,⟨Z1319,(R Z5034 u15 15),Z1319,Z1319⟩,⟨(R Z2054 u48 48),(R Z5867 u124 124),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u117 Z2833 117),(R Z7062 u104 104),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4118 u15 15),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1450,Z5367,Z1450,Z1450⟩,⟨Z2236,Z6198,Z2236,Z2236⟩,⟨(R Z2998 u124 124),Z7250,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3376,Z7657,(R u4 Z158 4)⟩,⟨(R u4 Z982 4),Z4600,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u65 Z1703 65),Z5565,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,(R Z6546 u104 104),Z2560,Z2560⟩⟩,⟨⟨(R u4 Z345 4),Z3621,(R (R Z7837 u104 104) u110 110),(R u4 Z345 4)⟩,⟨(R u87 Z1172 87),(R Z4952 u15 15),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R u117 Z1909 117),Z5759,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2724 53),Z6824,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3789,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1344,Z5077,Z1344,Z1344⟩,⟨(R u121 Z2126 121),Z5994,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2892,Z7111,Z2892,Z2892⟩⟩,⟨⟨Z751,Z4276,Z751,Z751⟩,⟨Z1500,(R Z5394 u124 124),Z1500,Z1500⟩,⟨Z2295,Z6274,Z2295,Z2295⟩,⟨(R u121 Z3040 121),Z7338,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3183,(R Z7440 u110 110),(R u1 Z14 1)⟩,⟨(R u65 Z851 65),Z4417,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u78 Z1546 78),Z5430,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R (R Z2374 u14 14) u48 48),Z6362,(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩⟩,⟨⟨(R u1 Z186 1),Z3445,(R Z7699 u104 104),(R u1 Z186 1)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z4688,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1763,Z5668,Z1763,Z1763⟩,⟨Z2623,(R Z6638 u110 110),Z2623,Z2623⟩⟩,⟨⟨(R u65 Z421 65),Z3684,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1234 u96 96),(R Z4977 u15 15),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z1975 u110 110),Z5794,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2752 117),(R Z6897 u110 110),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z628 78),Z3858,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1384,Z5164,Z1384,Z1384⟩,⟨(R Z2183 u110 110),(R Z6078 u104 104),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u121 Z2935 121),Z7149,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3261 u128 128),Z7523,(R u65 Z32 65)⟩,⟨Z903,Z4512,Z903,Z903⟩,⟨(R u87 Z1599 87),Z5498,(R u87 Z1599 87),(R u87 Z1599 87)⟩,⟨(R u112 Z2435 112),Z6453,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R Z253 u14 14),Z3498,(R Z7735 u104 104),(R Z253 u14 14)⟩,⟨Z1101,(R Z4727 u124 124),Z1101,Z1101⟩,⟨Z1817,Z5698,Z1817,Z1817⟩,⟨Z2668,Z6734,Z2668,Z2668⟩⟩,⟨⟨(R u78 Z472 78),Z3725,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1288,(R Z5013 u15 15),Z1288,Z1288⟩,⟨(R Z2026 u104 104),(R Z5854 u124 124),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u117 Z2785 117),Z6980,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4062 u15 15),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u32 Z1406 32),Z5328,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2217,Z6138,Z2217,Z2217⟩,⟨(R u57 Z2951 57),(R Z7221 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3331,Z7586,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u87 Z950 87),Z4554,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u64 (R u32 Z1622 32) 64),Z5542,(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨(R (R u112 (R Z2503 u110 110) 112) u128 128),Z6514,(R (R u112 (R Z2503 u110 110) 112) u128 128),(R (R u112 (R Z2503 u110 110) 112) u128 128)⟩⟩,⟨⟨(R u87 Z315 87),Z3575,Z7769,(R u87 Z315 87)⟩,⟨Z1128,(R Z4920 u15 15),Z1128,Z1128⟩,⟨(R u68 Z1860 68),(R Z5729 u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2698,Z6767,Z2698,Z2698⟩⟩,⟨⟨Z541,Z3754,Z541,Z541⟩,⟨Z1326,(R (R Z5044 u15 15) u124 124),Z1326,Z1326⟩,⟨(R u57 Z2086 57),Z5871,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2843 117),Z7071,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z737,Z4154,Z737,Z737⟩,⟨Z1471,Z5372,Z1471,Z1471⟩,⟨Z2240,(R Z6218 u110 110),Z2240,Z2240⟩,⟨(R u57 Z3002 57),Z7254,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3385,(R Z7667 u104 104),(R u68 Z163 68)⟩,⟨(R u4 Z989 4),(R Z4610 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1720,Z5576,Z1720,Z1720⟩,⟨Z2581,(R Z6554 u110 110),Z2581,Z2581⟩⟩,⟨⟨(R u4 Z352 4),Z3635,(R Z7849 u110 110),(R u4 Z352 4)⟩,⟨(R u87 Z1178 87),(R Z4958 u15 15),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u117 Z1917 117),Z5775,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2734 53),Z6831,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3797,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1349,Z5094,Z1349,Z1349⟩,⟨Z2143,Z6010,Z2143,Z2143⟩,⟨(R Z2908 u104 104),Z7115,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z755,(R Z4304 u124 124),Z755,Z755⟩,⟨Z1505,Z5407,Z1505,Z1505⟩,⟨Z2316,Z6298,Z2316,Z2316⟩,⟨(R u64 Z3063 64),(R Z7386 u104 104),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3208 u110 110) u128 128),(R Z7464 u110 110),(R u65 Z20 65)⟩,⟨Z875,Z4470,Z875,Z875⟩,⟨(R u32 Z1557 32),(R Z5461 u124 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2415,(R Z6386 u110 110),Z2415,Z2415⟩⟩,⟨⟨(R u65 Z208 65),Z3471,Z7707,(R u65 Z208 65)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z4704,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1787,Z5676,Z1787,Z1787⟩,⟨Z2645,(R (R Z6658 u104 104) u110 110),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z428 65),Z3692,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1244 57),(R Z4993 u15 15),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z1984,(R Z5814 u124 124),Z1984,Z1984⟩,⟨(R u53 Z2757 53),Z6910,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u78 Z633 78),Z3862,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1389,Z5182,Z1389,Z1389⟩,⟨(R Z2187 u110 110),Z6094,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u121 Z2939 121),(R Z7167 u110 110),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u64 (R u32 Z3268 32) 64),Z7541,(R u4 (R u1 Z37 1) 4)⟩,⟨Z913,Z4522,Z913,Z913⟩,⟨(R u32 Z1609 32),Z5504,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2439,(R Z6470 u104 104),Z2439,Z2439⟩⟩,⟨⟨(R u78 Z263 78),Z3506,(R Z7744 u110 110),(R u78 Z263 78)⟩,⟨Z1113,Z4731,Z1113,Z1113⟩,⟨(R u4 Z1827 4),Z5703,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2677,(R Z6742 u104 104),Z2677,Z2677⟩⟩,⟨⟨(R u78 Z485 78),Z3730,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1302,(R Z5019 u15 15),Z1302,Z1302⟩,⟨Z2033,Z5858,Z2033,Z2033⟩,⟨(R u117 Z2789 117),Z6990,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4082 u15 15),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1423,Z5332,Z1423,Z1423⟩,⟨Z2222,(R Z6154 u110 110),Z2222,Z2222⟩,⟨(R u57 Z2955 57),(R Z7234 u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3352,(R Z7599 u104 104),(R u4 Z145 4)⟩,⟨Z958,(R Z4578 u124 124),Z958,Z958⟩,⟨(R u64 (R u32 Z1626 32) 64),Z5553,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6526,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u87 Z323 87),Z3589,(R Z7803 u104 104),(R u87 Z323 87)⟩,⟨(R u87 Z1160 87),(R Z4941 u15 15),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R u53 Z1874 53),Z5745,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2713 u124 124),Z6785,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨Z546,Z3775,Z546,Z546⟩,⟨Z1331,(R Z5049 u15 15),Z1331,Z1331⟩,⟨(R u57 Z2102 57),Z5958,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z7078 u110 110),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨Z742,Z4185,Z742,Z742⟩,⟨Z1476,(R Z5379 u124 124),Z1476,Z1476⟩,⟨(R Z2264 u48 48),Z6242,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u57 Z3012 57),Z7270,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3413,(R Z7675 u104 104),(R u68 Z167 68)⟩,⟨(R u68 Z1004 68),Z4618,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1735,Z5580,Z1735,Z1735⟩,⟨Z2599,Z6570,Z2599,Z2599⟩⟩,⟨⟨(R u68 Z366 68),Z3642,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1182,(R (R Z4963 u15 15) u124 124),Z1182,Z1182⟩,⟨Z1937,Z5779,Z1937,Z1937⟩,⟨(R u117 Z2738 117),Z6856,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z586 68),Z3803,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1364,Z5111,Z1364,Z1364⟩,⟨Z2154,Z6030,Z2154,Z2154⟩,⟨(R u57 Z2916 57),Z7123,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),Z4312,(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R u32 Z1513 32),(R Z5412 u124 124),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2334,Z6309,Z2334,Z2334⟩,⟨Z3072,Z7403,Z3072,Z3072⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 Z3220 64),(R (R Z7475 u104 104) u110 110),(R u65 Z24 65)⟩,⟨Z885,Z4482,Z885,Z885⟩,⟨Z1591,Z5472,Z1591,Z1591⟩,⟨(R (R Z2426 u15 15) u48 48),Z6409,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩⟩,⟨⟨(R u65 Z218 65),Z3481,Z7715,(R u65 Z218 65)⟩,⟨(R u117 Z1069 117),Z4718,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1796,Z5682,Z1796,Z1796⟩,⟨Z2649,Z6682,Z2649,Z2649⟩⟩,⟨⟨Z440,Z3712,Z440,Z440⟩,⟨(R u121 Z1270 121),(R Z5000 u15 15),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1998,(R Z5825 u124 124),Z1998,Z1998⟩,⟨(R u53 Z2761 53),Z6934,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z638,Z3875,Z638,Z638⟩,⟨Z1393,Z5189,Z1393,Z1393⟩,⟨Z2195,Z6114,Z2195,Z2195⟩,⟨(R u121 Z2943 121),Z7190,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u64 Z3275 64),(R Z7555 u104 104),(R u68 (R u65 Z63 65) 68)⟩,⟨Z917,Z4536,Z917,Z917⟩,⟨(R u32 Z1614 32),Z5508,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2443,Z6495,Z2443,Z2443⟩⟩,⟨⟨Z277,Z3534,(R Z7750 u110 110),Z277⟩,⟨Z1118,(R Z4909 u15 15),Z1118,Z1118⟩,⟨(R u4 Z1834 4),Z5707,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2681,Z6746,Z2681,Z2681⟩⟩,⟨⟨(R Z515 u15 15),Z3737,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1313,(R Z5027 u15 15),Z1313,Z1313⟩,⟨Z2046,Z5862,Z2046,Z2046⟩,⟨(R u53 Z2809 53),Z7041,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z4110 u15 15) u124 124),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R Z1444 u124 124),Z5338,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2228,Z6186,Z2228,Z2228⟩,⟨(R u121 Z2979 121),Z7241,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3359,(R Z7639 u110 110),(R u4 Z154 4)⟩,⟨(R u4 Z973 4),Z4587,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u65 Z1692 65),Z5558,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6538,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u4 Z335 4),Z3595,(R Z7812 u110 110),(R u4 Z335 4)⟩,⟨(R u87 Z1164 87),(R Z4948 u15 15),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R u117 Z1900 117),Z5752,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2717 u124 124),Z6798,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u4 Z555 4),Z3782,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1338,(R (R Z5054 u15 15) u124 124),Z1338,Z1338⟩,⟨(R u121 Z2119 121),Z5982,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 Z2876 64),Z7087,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨Z747,Z4254,Z747,Z747⟩,⟨Z1496,Z5386,Z1496,Z1496⟩,⟨(R u112 Z2275 112),Z6254,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u121 Z3036 121),Z7300,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3420,Z7688,(R u68 Z171 68)⟩,⟨(R u68 Z1012 68),Z4642,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1744,(R Z5584 u124 124),Z1744,Z1744⟩,⟨Z2608,Z6602,Z2608,Z2608⟩⟩,⟨⟨(R Z384 u104 104),Z3649,(R Z384 u104 104),(R Z384 u104 104)⟩,⟨(R u32 Z1197 32),(R Z4968 u15 15),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1945,(R Z5783 u124 124),Z1945,Z1945⟩,⟨(R u117 Z2742 117),(R Z6865 u110 110),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z592 68),Z3830,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1373,Z5128,Z1373,Z1373⟩,⟨Z2161,Z6046,Z2161,Z2161⟩,⟨(R u57 Z2927 57),(R Z7131 u104 104),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),Z4364,(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨(R u78 Z1532 78),Z5417,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R Z2345 u110 110),Z6322,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7425,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u121 (R u117 Z3149 117) 121),Z7435,(R u1 Z6 1)⟩,⟨(R u65 Z840 65),(R Z4410 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u78 Z1543 78),Z5425,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2356,Z6350,Z2356,Z2356⟩⟩,⟨⟨(R u1 Z176 1),Z3428,Z7694,(R u1 Z176 1)⟩,⟨(R u53 Z1032 53),Z4680,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1760,Z5663,Z1760,Z1760⟩,⟨Z2620,Z6622,Z2620,Z2620⟩⟩,⟨⟨(R u1 Z398 1),Z3677,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u87 Z1218 87),(R Z4974 u15 15),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨(R (R Z1972 u104 104) u110 110),Z5788,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u117 Z2749 117),Z6886,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3840,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1378,Z5147,Z1378,Z1378⟩,⟨Z2177,Z6062,Z2177,Z2177⟩,⟨(R u121 Z2932 121),(R Z7146 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3258 u128 128),Z7514,(R u65 Z29 65)⟩,⟨Z897,Z4509,Z897,Z897⟩,⟨(R u87 Z1596 87),Z5495,(R u87 Z1596 87),(R u87 Z1596 87)⟩,⟨(R u112 Z2432 112),Z6430,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R Z249 u14 14),Z3493,(R Z7727 u110 110),(R Z249 u14 14)⟩,⟨Z1093,(R Z4723 u124 124),Z1093,Z1093⟩,⟨Z1814,Z5694,Z1814,Z1814⟩,⟨Z2665,Z6719,Z2665,Z2665⟩⟩,⟨⟨Z464,Z3719,Z464,Z464⟩,⟨(R u121 Z1279 121),(R (R Z5009 u15 15) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2021,(R Z5836 u124 124),Z2021,Z2021⟩,⟨(R u117 Z2782 117),(R Z6976 u104 104),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z651,Z3882,Z651,Z651⟩,⟨(R u32 Z1400 32),(R Z5324 u124 124),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2207,Z6129,Z2207,Z2207⟩,⟨(R u57 Z2948 57),Z7200,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3319,Z7576,(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z943 u23 23),Z4548,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u64 (R u32 Z1619 32) 64),Z5534,(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨(R u112 Z2487 112),Z6506,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z3568,Z7761,(R (R Z306 u15 15) u23 23)⟩,⟨Z1125,(R Z4917 u15 15),Z1125,Z1125⟩,⟨(R u68 Z1853 68),Z5723,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2691,(R Z6758 u104 104),Z2691,Z2691⟩⟩,⟨⟨Z535,Z3749,Z535,Z535⟩,⟨Z1320,(R Z5035 u15 15),Z1320,Z1320⟩,⟨(R Z2055 u48 48),Z5868,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u117 Z2834 117),Z7066,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z732,(R Z4120 u15 15),Z732,Z732⟩,⟨Z1459,Z5368,Z1459,Z1459⟩,⟨Z2237,Z6202,Z2237,Z2237⟩,⟨Z2999,(R Z7251 u104 104),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3380,(R Z7661 u104 104),(R u68 Z160 68)⟩,⟨(R u4 Z984 4),Z4602,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1706,Z5573,Z1706,Z1706⟩,⟨Z2572,Z6549,Z2572,Z2572⟩⟩,⟨⟨(R u4 Z346 4),Z3629,(R (R Z7838 u104 104) u110 110),(R u4 Z346 4)⟩,⟨(R u87 Z1174 87),(R Z4954 u15 15),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨(R u117 Z1911 117),(R Z5765 u124 124),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2725 53),(R Z6825 u110 110),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3791,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1346,(R Z5085 u124 124),Z1346,Z1346⟩,⟨(R u121 Z2128 121),Z5998,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2898,(R Z7112 u104 104),Z2898,Z2898⟩⟩,⟨⟨Z752,Z4290,Z752,Z752⟩,⟨(R u32 Z1501 32),Z5395,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2296,(R Z6278 u110 110),Z2296,Z2296⟩,⟨(R u121 Z3041 121),(R Z7339 u110 110),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3205 u110 110) u128 128),Z7442,(R u1 Z15 1)⟩,⟨Z859,Z4418,Z859,Z859⟩,⟨(R Z1548 u96 96),Z5448,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2401,Z6370,Z2401,Z2401⟩⟩,⟨⟨(R u65 Z202 65),Z3446,(R Z7701 u110 110),(R u65 Z202 65)⟩,⟨(R u117 Z1056 117),Z4690,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1764,(R Z5669 u124 124),Z1764,Z1764⟩,⟨Z2634,Z6642,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z422 65),Z3689,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1235,(R Z4978 u15 15),Z1235,Z1235⟩,⟨(R (R Z1976 u104 104) u110 110),Z5806,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z2753,Z6899,Z2753,Z2753⟩⟩,⟨⟨(R u78 Z629 78),Z3859,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1386,(R Z5169 u124 124),Z1386,Z1386⟩,⟨(R Z2184 u110 110),Z6082,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u121 Z2936 121),Z7156,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3263,(R Z7525 u104 104),(R u65 Z33 65)⟩,⟨Z905,Z4514,Z905,Z905⟩,⟨(R Z1602 u96 96),(R Z5500 u124 124),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u112 Z2436 112),Z6454,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R Z254 u14 14),Z3500,Z7736,(R Z254 u14 14)⟩,⟨Z1102,(R Z4728 u124 124),Z1102,Z1102⟩,⟨Z1818,(R Z5699 u124 124),Z1818,Z1818⟩,⟨Z2669,Z6736,Z2669,Z2669⟩⟩,⟨⟨(R u78 Z473 78),Z3726,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1296,(R Z5015 u15 15),Z1296,Z1296⟩,⟨(R Z2027 u104 104),Z5855,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u117 Z2786 117),Z6982,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4066 u15 15),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u32 Z1407 32),Z5329,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2219,Z6142,Z2219,Z2219⟩,⟨(R u57 Z2952 57),Z7227,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3337,Z7588,(R u68 (R u65 Z116 65) 68)⟩,⟨Z952,Z4556,Z952,Z952⟩,⟨(R u32 Z1623 32),Z5547,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R (R u112 (R (R Z2504 u104 104) u110 110) 112) u128 128),(R Z6517 u110 110),(R (R u112 (R (R Z2504 u104 104) u110 110) 112) u128 128),(R (R u112 (R (R Z2504 u104 104) u110 110) 112) u128 128)⟩⟩,⟨⟨(R u87 Z317 87),Z3581,(R Z7797 u104 104),(R u87 Z317 87)⟩,⟨(R u87 Z1156 87),(R Z4937 u15 15),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R u68 Z1864 68),Z5730,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2699,(R Z6773 u104 104),Z2699,Z2699⟩⟩,⟨⟨Z543,Z3756,Z543,Z543⟩,⟨Z1328,(R Z5045 u15 15),Z1328,Z1328⟩,⟨(R u57 Z2089 57),(R Z5872 u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2844 117),Z7072,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z738,Z4176,Z738,Z738⟩,⟨Z1472,Z5374,Z1472,Z1472⟩,⟨Z2241,Z6226,Z2241,Z2241⟩,⟨(R u57 Z3003 57),(R Z7259 u104 104),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3386,Z7671,(R u68 Z164 68)⟩,⟨(R u4 Z990 4),(R Z4612 u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1726,Z5577,Z1726,Z1726⟩,⟨Z2582,Z6557,Z2582,Z2582⟩⟩,⟨⟨(R u4 Z353 4),Z3637,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u87 Z1179 87),(R Z4960 u15 15),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1919,(R Z5776 u124 124),Z1919,Z1919⟩,⟨(R u53 Z2735 53),(R Z6833 u104 104),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3799,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1358,Z5101,Z1358,Z1358⟩,⟨Z2147,(R Z6014 u110 110),Z2147,Z2147⟩,⟨(R (R Z2909 u104 104) u128 128),Z7116,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨Z756,Z4309,Z756,Z756⟩,⟨Z1507,(R Z5409 u124 124),Z1507,Z1507⟩,⟨Z2319,Z6302,Z2319,Z2319⟩,⟨(R u64 Z3069 64),Z7400,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3209 u110 110),Z7466,(R u65 Z21 65)⟩,⟨Z877,Z4472,Z877,Z877⟩,⟨(R u32 Z1560 32),Z5462,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2418,Z6394,Z2418,Z2418⟩⟩,⟨⟨(R u65 Z212 65),Z3472,(R Z7708 u110 110),(R u65 Z212 65)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z4706,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1788,(R Z5677 u124 124),Z1788,Z1788⟩,⟨Z2646,(R Z6662 u104 104),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z430 65),Z3696,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1248 57),(R Z4994 u15 15),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1985,(R Z5815 u124 124),Z1985,Z1985⟩,⟨(R u53 Z2758 53),(R Z6911 u104 104),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u78 Z634 78),Z3866,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1390,Z5183,Z1390,Z1390⟩,⟨(R Z2188 u110 110),Z6102,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u121 Z2940 121),Z7176,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u64 Z3269 64),(R Z7542 u110 110),(R u4 (R u1 Z38 1) 4)⟩,⟨Z914,Z4524,Z914,Z914⟩,⟨(R u32 Z1611 32),Z5505,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2440,Z6486,Z2440,Z2440⟩⟩,⟨⟨(R u78 Z268 78),Z3527,Z7745,(R u78 Z268 78)⟩,⟨Z1114,Z4732,Z1114,Z1114⟩,⟨(R u4 Z1828 4),Z5704,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2678,Z6743,Z2678,Z2678⟩⟩,⟨⟨Z490,Z3732,Z490,Z490⟩,⟨Z1305,(R Z5020 u15 15),Z1305,Z1305⟩,⟨Z2034,Z5859,Z2034,Z2034⟩,⟨Z2805,Z6992,Z2805,Z2805⟩⟩,⟨⟨(R u78 Z690 78),(R Z4088 u15 15),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R Z1441 u96 96),Z5334,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2223,Z6170,Z2223,Z2223⟩,⟨(R u57 Z2956 57),Z7236,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3353,Z7633,(R u4 Z149 4)⟩,⟨(R u87 Z961 87),(R Z4580 u124 124),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u1 Z1663 1),Z5555,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6533,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u87 Z327 87),Z3591,(R Z7805 u104 104),(R u87 Z327 87)⟩,⟨(R u87 Z1161 87),(R Z4942 u15 15),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R u53 Z1879 53),Z5749,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2714 u124 124),(R Z6787 u104 104),(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u4 Z548 4),Z3776,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1335,(R (R Z5051 u15 15) u124 124),Z1335,Z1335⟩,⟨(R u121 Z2112 121),Z5962,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u117 (R u87 Z2848 87) 117),Z7080,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨Z743,Z4186,Z743,Z743⟩,⟨Z1485,Z5380,Z1485,Z1485⟩,⟨(R Z2267 u48 48),Z6246,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u57 Z3013 57),Z7276,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3415,(R Z7676 u104 104),(R u68 Z168 68)⟩,⟨(R u68 Z1006 68),Z4626,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1736,(R Z5581 u124 124),Z1736,Z1736⟩,⟨Z2601,(R Z6578 u104 104),Z2601,Z2601⟩⟩,⟨⟨(R u68 Z371 68),Z3644,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u32 Z1193 32),(R Z4964 u15 15),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z1938,(R Z5780 u124 124),Z1938,Z1938⟩,⟨(R u117 Z2739 117),(R Z6857 u104 104),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z587 68),Z3805,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1368,(R Z5112 u124 124),Z1368,Z1368⟩,⟨Z2157,Z6034,Z2157,Z2157⟩,⟨(R u57 Z2920 57),(R Z7124 u110 110),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z786 78),Z4324,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u32 Z1515 32),Z5414,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2336,Z6310,Z2336,Z2336⟩,⟨Z3076,(R Z7417 u104 104),Z3076,Z3076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 Z3221 64),(R Z7477 u104 104),(R u65 Z25 65)⟩,⟨Z888,Z4496,Z888,Z888⟩,⟨Z1592,(R Z5478 u124 124),Z1592,Z1592⟩,⟨(R u112 Z2428 112),Z6410,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R u65 Z219 65),Z3483,Z7716,(R u65 Z219 65)⟩,⟨Z1076,Z4719,Z1076,Z1076⟩,⟨Z1799,Z5683,Z1799,Z1799⟩,⟨Z2658,(R Z6694 u110 110),Z2658,Z2658⟩⟩,⟨⟨Z450,Z3713,Z450,Z450⟩,⟨(R u121 Z1271 121),(R Z5001 u15 15),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2003,Z5827,Z2003,Z2003⟩,⟨(R u53 Z2762 53),Z6935,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z639,Z3876,Z639,Z639⟩,⟨Z1394,(R Z5190 u124 124),Z1394,Z1394⟩,⟨Z2196,Z6118,Z2196,Z2196⟩,⟨(R u121 Z2944 121),Z7191,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u64 (R u32 Z3277 32) 64),(R Z7561 u110 110),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z938 u23 23),Z4538,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u64 (R u32 Z1615 32) 64),Z5524,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨Z2444,Z6497,Z2444,Z2444⟩⟩,⟨⟨Z281,Z3550,Z7751,Z281⟩,⟨Z1119,(R Z4910 u15 15),Z1119,Z1119⟩,⟨(R u4 Z1836 4),Z5712,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2683,Z6749,Z2683,Z2683⟩⟩,⟨⟨Z517,Z3738,Z517,Z517⟩,⟨Z1315,(R Z5030 u15 15),Z1315,Z1315⟩,⟨(R Z2051 u48 48),Z5864,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u53 Z2817 53),Z7042,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R Z4112 u15 15) u124 124),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R (R Z1445 u96 96) u124 124),Z5339,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2230,Z6190,Z2230,Z2230⟩,⟨(R u121 Z2980 121),(R Z7242 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3372,Z7640,(R u4 Z155 4)⟩,⟨(R u4 Z976 4),Z4588,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u65 Z1694 65),Z5560,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6541,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u4 Z339 4),Z3596,(R (R Z7819 u104 104) u110 110),(R u4 Z339 4)⟩,⟨(R u87 Z1165 87),(R (R Z4949 u15 15) u124 124),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R u117 Z1903 117),Z5755,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2718 u124 124),(R Z6802 u110 110),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u4 Z557 4),Z3783,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1339,(R (R Z5055 u15 15) u124 124),Z1339,Z1339⟩,⟨(R u121 Z2121 121),Z5986,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 Z2877 64),(R Z7089 u104 104),(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z748,Z4256,Z748,Z748⟩,⟨Z1497,(R Z5387 u124 124),Z1497,Z1497⟩,⟨(R u112 Z2279 112),Z6262,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u121 Z3037 121),Z7320,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3422,Z7690,(R u68 Z172 68)⟩,⟨(R u68 Z1013 68),Z4644,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1746,(R Z5585 u124 124),Z1746,Z1746⟩,⟨Z2609,(R Z6606 u104 104),Z2609,Z2609⟩⟩,⟨⟨Z387,Z3651,Z387,Z387⟩,⟨(R Z1205 u23 23),(R Z4969 u15 15),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z1949,Z5784,Z1949,Z1949⟩,⟨(R u117 Z2744 117),(R Z6869 u104 104),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z599,Z3833,Z599,Z599⟩,⟨Z1374,(R Z5135 u124 124),Z1374,Z1374⟩,⟨Z2164,Z6050,Z2164,Z2164⟩,⟨(R u57 Z2928 57),Z7132,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),Z4366,(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1533,Z5419,Z1533,Z1533⟩,⟨(R Z2346 u110 110),(R Z6326 u104 104),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7428 u104 104),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3158,Z7437,(R u1 Z9 1)⟩,⟨(R u65 Z843 65),(R Z4412 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1544,Z5427,Z1544,Z1544⟩,⟨Z2365,Z6358,Z2365,Z2365⟩⟩,⟨⟨(R u1 Z180 1),Z3430,Z7695,(R u1 Z180 1)⟩,⟨(R u53 Z1041 53),(R Z4682 u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1761,Z5666,Z1761,Z1761⟩,⟨Z2621,(R Z6630 u104 104),Z2621,Z2621⟩⟩,⟨⟨(R u65 Z415 65),Z3682,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1221,(R Z4975 u15 15),Z1221,Z1221⟩,⟨(R Z1973 u104 104),Z5790,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 Z2750 117),Z6889,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z626 78),Z3841,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1379,Z5156,Z1379,Z1379⟩,⟨Z2178,Z6070,Z2178,Z2178⟩,⟨(R u121 Z2933 121),Z7147,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3259 u128 128),(R Z7516 u104 104),(R u65 Z30 65)⟩,⟨Z899,Z4510,Z899,Z899⟩,⟨(R u87 Z1597 87),(R Z5496 u124 124),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R u112 Z2433 112),Z6442,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R Z250 u14 14),Z3495,(R Z7728 u110 110),(R Z250 u14 14)⟩,⟨Z1097,(R Z4724 u124 124),Z1097,Z1097⟩,⟨Z1815,(R Z5695 u124 124),Z1815,Z1815⟩,⟨Z2666,(R Z6725 u104 104),Z2666,Z2666⟩⟩,⟨⟨(R Z465 u14 14),Z3721,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R u121 Z1280 121),(R Z5010 u15 15),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2024 u104 104),Z5837,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u117 Z2783 117),Z6977,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u78 Z679 78),Z3884,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 Z1401 32),Z5325,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2210,Z6130,Z2210,Z2210⟩,⟨(R u57 Z2949 57),Z7213,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3321,Z7578,(R u4 (R u1 Z91 1) 4)⟩,⟨Z945,Z4550,Z945,Z945⟩,⟨(R u32 Z1620 32),Z5536,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R (R u112 (R (R Z2501 u104 104) u110 110) 112) u128 128),(R Z6509 u104 104),(R (R u112 (R (R Z2501 u104 104) u110 110) 112) u128 128),(R (R u112 (R (R Z2501 u104 104) u110 110) 112) u128 128)⟩⟩,⟨⟨(R (R Z307 u15 15) u23 23),Z3570,(R Z7763 u110 110),(R (R Z307 u15 15) u23 23)⟩,⟨Z1126,(R (R Z4918 u15 15) u124 124),Z1126,Z1126⟩,⟨(R u68 Z1854 68),Z5726,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2693,(R Z6760 u110 110),Z2693,Z2693⟩⟩,⟨⟨Z538,Z3750,Z538,Z538⟩,⟨Z1322,(R Z5042 u15 15),Z1322,Z1322⟩,⟨(R Z2056 u48 48),(R Z5869 u124 124),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u117 Z2835 117),Z7068,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z733,Z4134,Z733,Z733⟩,⟨Z1469,(R Z5370 u124 124),Z1469,Z1469⟩,⟨Z2238,Z6206,Z2238,Z2238⟩,⟨(R u57 Z3000 57),Z7252,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3382,(R Z7663 u110 110),(R u68 Z161 68)⟩,⟨(R u4 Z986 4),Z4606,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1712,(R Z5574 u124 124),Z1712,Z1712⟩,⟨Z2573,Z6550,Z2573,Z2573⟩⟩,⟨⟨(R u4 Z347 4),Z3632,(R Z7840 u104 104),(R u4 Z347 4)⟩,⟨(R u87 Z1176 87),(R Z4955 u15 15),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u117 Z1913 117),Z5767,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2731 53),Z6827,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3793,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1347,Z5086,Z1347,Z1347⟩,⟨Z2131,Z6002,Z2131,Z2131⟩,⟨(R (R Z2906 u104 104) u128 128),Z7113,(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨Z753,Z4300,Z753,Z753⟩,⟨(R u32 Z1502 32),Z5396,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2299,Z6286,Z2299,Z2299⟩,⟨Z3060,Z7341,Z3060,Z3060⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3206 u128 128),(R Z7455 u104 104),(R u1 Z16 1)⟩,⟨Z864,Z4419,Z864,Z864⟩,⟨Z1553,(R Z5451 u124 124),Z1553,Z1553⟩,⟨Z2412,Z6374,Z2412,Z2412⟩⟩,⟨⟨(R u65 Z206 65),Z3469,Z7702,(R u65 Z206 65)⟩,⟨(R u117 Z1058 117),Z4692,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1765,Z5670,Z1765,Z1765⟩,⟨Z2635,Z6646,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z424 65),Z3690,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),(R Z4991 u15 15),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1977,Z5812,Z1977,Z1977⟩,⟨(R u53 Z2754 53),Z6902,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z631 78),Z3860,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1387,Z5171,Z1387,Z1387⟩,⟨(R Z2185 u110 110),(R Z6086 u110 110),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u121 Z2937 121),(R (R Z7159 u104 104) u110 110),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 Z3265 64),(R Z7527 u110 110),(R u65 Z34 65)⟩,⟨Z908,Z4518,Z908,Z908⟩,⟨(R u32 Z1607 32),Z5501,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u112 Z2437 112),Z6462,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R u78 Z256 78),Z3501,(R Z7737 u110 110),(R u78 Z256 78)⟩,⟨Z1103,Z4729,Z1103,Z1103⟩,⟨(R u4 Z1822 4),Z5701,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2671,Z6738,Z2671,Z2671⟩⟩,⟨⟨(R u78 Z478 78),Z3727,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1299,(R Z5016 u15 15),Z1299,Z1299⟩,⟨(R Z2028 u104 104),Z5856,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u117 Z2787 117),Z6983,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4076 u15 15),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1418,Z5330,Z1418,Z1418⟩,⟨Z2220,(R Z6146 u104 104),Z2220,Z2220⟩,⟨(R u57 Z2953 57),(R Z7232 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3341,(R Z7593 u110 110),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u87 Z954 87),Z4558,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u64 (R u32 Z1624 32) 64),Z5550,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨(R (R u112 (R Z2505 u104 104) 112) u128 128),(R Z6518 u110 110),(R (R u112 (R Z2505 u104 104) 112) u128 128),(R (R u112 (R Z2505 u104 104) 112) u128 128)⟩⟩,⟨⟨(R u87 Z321 87),Z3585,(R Z7799 u110 110),(R u87 Z321 87)⟩,⟨(R u87 Z1157 87),(R Z4938 u15 15),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R Z1865 u104 104),Z5741,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2704,Z6781,Z2704,Z2704⟩⟩,⟨⟨Z544,Z3757,Z544,Z544⟩,⟨Z1329,(R Z5046 u15 15),Z1329,Z1329⟩,⟨(R u57 Z2095 57),Z5914,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 (R u87 Z2845 87) 117),Z7073,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨Z739,(R Z4178 u124 124),Z739,Z739⟩,⟨Z1473,Z5376,Z1473,Z1473⟩,⟨Z2242,Z6234,Z2242,Z2242⟩,⟨(R u57 Z3010 57),(R Z7266 u104 104),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3390,(R Z7673 u104 104),(R u68 Z165 68)⟩,⟨(R u68 Z999 68),Z4614,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1729,(R Z5578 u124 124),Z1729,Z1729⟩,⟨Z2585,Z6561,Z2585,Z2585⟩⟩,⟨⟨(R u68 Z361 68),Z3639,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u87 Z1180 87),(R Z4961 u15 15),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1924,Z5777,Z1924,Z1924⟩,⟨(R u53 Z2736 53),(R Z6835 u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3800,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1359,Z5106,Z1359,Z1359⟩,⟨Z2149,Z6018,Z2149,Z2149⟩,⟨(R (R Z2910 u104 104) u128 128),Z7120,(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨Z757,Z4310,Z757,Z757⟩,⟨Z1509,Z5410,Z1509,Z1509⟩,⟨Z2320,Z6305,Z2320,Z2320⟩,⟨(R u64 Z3070 64),Z7401,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3211,(R Z7468 u104 104),(R u65 Z22 65)⟩,⟨Z879,Z4478,Z879,Z879⟩,⟨Z1566,Z5463,Z1566,Z1566⟩,⟨(R (R Z2423 u15 15) u48 48),Z6402,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩⟩,⟨⟨(R u65 Z213 65),Z3475,Z7710,(R u65 Z213 65)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z4716,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1789,Z5679,Z1789,Z1789⟩,⟨Z2647,(R Z6666 u104 104),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z431 65),Z3707,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1265 121),(R Z4996 u15 15),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1986,Z5816,Z1986,Z1986⟩,⟨(R u53 Z2759 53),Z6915,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z635 78),Z3868,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1391,Z5186,Z1391,Z1391⟩,⟨Z2189,Z6106,Z2189,Z2189⟩,⟨(R u121 Z2941 121),Z7188,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u64 (R u32 Z3271 32) 64),Z7543,(R u4 (R u1 Z39 1) 4)⟩,⟨Z915,Z4530,Z915,Z915⟩,⟨(R u32 Z1612 32),(R Z5506 u124 124),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2441,Z6493,Z2441,Z2441⟩⟩,⟨⟨(R u78 Z269 78),Z3530,(R Z7748 u104 104),(R u78 Z269 78)⟩,⟨Z1115,(R Z4906 u15 15),Z1115,Z1115⟩,⟨(R u4 Z1831 4),(R Z5705 u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2679,(R Z6744 u110 110),Z2679,Z2679⟩⟩,⟨⟨Z493,Z3733,Z493,Z493⟩,⟨Z1310,(R Z5023 u15 15),Z1310,Z1310⟩,⟨Z2040,(R Z5860 u124 124),Z2040,Z2040⟩,⟨Z2806,(R Z7025 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u78 Z692 78),(R Z4092 u15 15),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R Z1442 u96 96) u124 124),Z5336,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2224,Z6174,Z2224,Z2224⟩,⟨(R u121 Z2977 121),Z7238,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3355,Z7634,(R u4 Z152 4)⟩,⟨Z967,Z4585,Z967,Z967⟩,⟨Z1680,(R Z5556 u124 124),Z1680,Z1680⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6534,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z329,Z3593,(R Z7806 u104 104),Z329⟩,⟨(R u87 Z1162 87),(R Z4943 u15 15),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨(R u53 Z1885 53),(R Z5750 u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2715,(R Z6789 u110 110),Z2715,Z2715⟩⟩,⟨⟨(R u4 Z551 4),Z3778,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1336,(R Z5052 u15 15),Z1336,Z1336⟩,⟨(R u121 Z2115 121),Z5966,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2859,Z7084,Z2859,Z2859⟩⟩,⟨⟨Z744,Z4187,Z744,Z744⟩,⟨Z1487,Z5381,Z1487,Z1487⟩,⟨(R Z2268 u48 48),Z6250,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R u57 Z3014 57),(R (R Z7279 u104 104) u110 110),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3417,(R Z7683 u110 110),(R u68 Z169 68)⟩,⟨(R u68 Z1008 68),Z4634,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1737,Z5582,Z1737,Z1737⟩,⟨Z2602,Z6582,Z2602,Z2602⟩⟩,⟨⟨(R u68 Z372 68),Z3645,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1195,(R Z4965 u15 15),Z1195,Z1195⟩,⟨Z1939,Z5781,Z1939,Z1939⟩,⟨(R u117 Z2740 117),Z6858,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z589 68),Z3806,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1370,Z5113,Z1370,Z1370⟩,⟨Z2159,Z6038,Z2159,Z2159⟩,⟨(R u57 Z2921 57),Z7126,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u112 (R u78 Z788 78) 112),(R Z4358 u124 124),(R u112 (R u78 Z788 78) 112),(R u112 (R u78 Z788 78) 112)⟩,⟨Z1518,(R Z5415 u124 124),Z1518,Z1518⟩,⟨(R Z2342 u110 110),Z6314,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7423,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3237,(R Z7484 u110 110),(R u65 Z26 65)⟩,⟨Z891,(R Z4502 u124 124),Z891,Z891⟩,⟨(R u87 Z1593 87),Z5479,(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨(R u112 Z2429 112),Z6414,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z225,Z3488,(R (R Z7719 u104 104) u110 110),Z225⟩,⟨Z1082,Z4720,Z1082,Z1082⟩,⟨Z1802,(R Z5684 u124 124),Z1802,Z1802⟩,⟨Z2660,Z6702,Z2660,Z2660⟩⟩,⟨⟨Z456,Z3715,Z456,Z456⟩,⟨(R u121 Z1274 121),(R Z5002 u15 15),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2014,Z5833,Z2014,Z2014⟩,⟨(R u53 Z2763 53),(R Z6940 u104 104),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z640,Z3877,Z640,Z640⟩,⟨(R u32 Z1395 32),(R Z5191 u124 124),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2198,Z6122,Z2198,Z2198⟩,⟨(R u121 Z2945 121),Z7193,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u64 (R u32 Z3279 32) 64),(R Z7562 u110 110),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z940 u23 23),(R Z4542 u124 124),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u64 (R u32 Z1616 32) 64),(R Z5529 u124 124),(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨Z2445,Z6498,Z2445,Z2445⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z3563,(R Z7757 u104 104),(R (R Z302 u15 15) u23 23)⟩,⟨Z1122,(R Z4911 u15 15),Z1122,Z1122⟩,⟨(R u4 Z1837 4),Z5715,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2684,Z6752,Z2684,Z2684⟩⟩,⟨⟨(R Z519 u15 15),Z3739,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1316,(R Z5031 u15 15),Z1316,Z1316⟩,⟨(R Z2052 u48 48),Z5865,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u53 Z2818 53),Z7045,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4114 u15 15),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5360 u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2233,Z6193,Z2233,Z2233⟩,⟨(R u121 Z2981 121),Z7246,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3373,Z7641,(R u4 Z156 4)⟩,⟨(R u4 Z978 4),Z4590,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u65 Z1698 65),Z5562,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6542,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u4 Z340 4),Z3613,(R Z7821 u104 104),(R u4 Z340 4)⟩,⟨(R u87 Z1167 87),(R Z4950 u15 15),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R u117 Z1905 117),Z5756,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2722 53),Z6821,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3786,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1340,(R Z5056 u15 15),Z1340,Z1340⟩,⟨(R u121 Z2123 121),Z5989,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2878,Z7093,Z2878,Z2878⟩⟩,⟨⟨Z749,Z4272,Z749,Z749⟩,⟨Z1498,Z5388,Z1498,Z1498⟩,⟨(R u112 Z2281 112),Z6266,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u121 Z3038 121),Z7332,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3424,(R Z7691 u104 104),(R u68 Z173 68)⟩,⟨(R u68 Z1015 68),Z4646,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1749,Z5586,Z1749,Z1749⟩,⟨Z2610,Z6610,Z2610,Z2610⟩⟩,⟨⟨(R u1 Z389 1),Z3671,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u87 Z1211 87),(R Z4970 u15 15),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z1957,Z5785,Z1957,Z1957⟩,⟨(R u117 Z2745 117),(R Z6871 u104 104),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z618,Z3835,Z618,Z618⟩,⟨Z1375,Z5137,Z1375,Z1375⟩,⟨Z2166,Z6054,Z2166,Z2166⟩,⟨(R u57 Z2929 57),(R Z7133 u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4382,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u78 Z1534 78),Z5421,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2347,Z6330,Z2347,Z2347⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7430 u110 110),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u64 Z3174 64),(R Z7438 u104 104),(R u1 Z12 1)⟩,⟨(R u65 Z845 65),Z4416,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u78 Z1545 78),Z5429,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R (R Z2370 u14 14) u48 48),Z6361,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩⟩,⟨⟨(R u1 Z181 1),Z3441,Z7698,(R u1 Z181 1)⟩,⟨(R u53 Z1043 53),(R Z4684 u124 124),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1762,Z5667,Z1762,Z1762⟩,⟨Z2622,Z6634,Z2622,Z2622⟩⟩,⟨⟨(R u65 Z418 65),Z3683,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1224,(R (R Z4976 u15 15) u124 124),Z1224,Z1224⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z5793 u124 124),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u117 Z2751 117),(R Z6895 u104 104),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z627 78),Z3854,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1381,Z5157,Z1381,Z1381⟩,⟨Z2182,Z6074,Z2182,Z2182⟩,⟨(R u121 Z2934 121),(R Z7148 u110 110),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3260 u128 128),(R Z7518 u110 110),(R u65 Z31 65)⟩,⟨Z901,Z4511,Z901,Z901⟩,⟨Z1598,Z5497,Z1598,Z1598⟩,⟨(R u112 Z2434 112),Z6450,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z251,Z3496,Z7734,Z251⟩,⟨Z1098,(R Z4726 u124 124),Z1098,Z1098⟩,⟨Z1816,Z5697,Z1816,Z1816⟩,⟨Z2667,Z6733,Z2667,Z2667⟩⟩,⟨⟨(R Z466 u14 14),Z3722,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1282,(R Z5012 u15 15),Z1282,Z1282⟩,⟨(R Z2025 u104 104),Z5853,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u117 Z2784 117),(R Z6978 u110 110),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u78 Z680 78),Z3885,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1405 32),Z5326,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2216,Z6134,Z2216,Z2216⟩,⟨(R u57 Z2950 57),Z7217,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3323,(R Z7582 u104 104),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u87 Z948 87),Z4552,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u64 (R u32 Z1621 32) 64),Z5541,(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨(R u112 (R (R Z2502 u104 104) u110 110) 112),(R Z6510 u104 104),(R u112 (R (R Z2502 u104 104) u110 110) 112),(R u112 (R (R Z2502 u104 104) u110 110) 112)⟩⟩,⟨⟨(R u87 Z310 87),Z3574,(R Z7764 u110 110),(R u87 Z310 87)⟩,⟨Z1127,(R Z4919 u15 15),Z1127,Z1127⟩,⟨(R u68 Z1859 68),Z5727,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2696,Z6762,Z2696,Z2696⟩⟩,⟨⟨Z540,Z3753,Z540,Z540⟩,⟨Z1325,(R Z5043 u15 15),Z1325,Z1325⟩,⟨Z2083,(R Z5870 u124 124),Z2083,Z2083⟩,⟨(R u117 (R u87 Z2836 87) 117),Z7070,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨Z736,Z4150,Z736,Z736⟩,⟨Z1470,Z5371,Z1470,Z1470⟩,⟨Z2239,(R Z6210 u104 104),Z2239,Z2239⟩,⟨(R u57 Z3001 57),(R Z7253 u110 110),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3384,Z7665,(R u68 Z162 68)⟩,⟨(R u4 Z987 4),Z4608,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1718,Z5575,Z1718,Z1718⟩,⟨Z2576,(R Z6553 u110 110),Z2576,Z2576⟩⟩,⟨⟨(R u4 Z351 4),Z3633,(R Z7844 u110 110),(R u4 Z351 4)⟩,⟨(R u87 Z1177 87),(R Z4957 u15 15),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u117 Z1914 117),Z5774,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2732 53),Z6830,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3795,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1348,Z5087,Z1348,Z1348⟩,⟨Z2136,(R Z6006 u104 104),Z2136,Z2136⟩,⟨(R Z2907 u128 128),(R Z7114 u110 110),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z754,(R Z4302 u124 124),Z754,Z754⟩,⟨(R u32 Z1504 32),(R Z5405 u124 124),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2308,Z6294,Z2308,Z2308⟩,⟨Z3061,Z7343,Z3061,Z3061⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3207 u110 110) u128 128),(R Z7462 u104 104),(R u1 Z18 1)⟩,⟨Z873,Z4420,Z873,Z873⟩,⟨(R u32 Z1554 32),Z5453,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2413,(R Z6378 u104 104),Z2413,Z2413⟩⟩,⟨⟨(R u65 Z207 65),Z3470,(R Z7706 u104 104),(R u65 Z207 65)⟩,⟨(R u117 Z1059 117),Z4696,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1782,Z5671,Z1782,Z1782⟩,⟨Z2639,(R Z6654 u104 104),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z427 65),Z3691,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),(R Z4992 u15 15),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1982,Z5813,Z1982,Z1982⟩,⟨(R u53 Z2756 53),Z6905,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z632 78),Z3861,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1388,Z5179,Z1388,Z1388⟩,⟨Z2186,Z6090,Z2186,Z2186⟩,⟨(R u121 Z2938 121),(R Z7161 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u64 Z3266 64),(R Z7540 u104 104),(R u4 (R u1 Z36 1) 4)⟩,⟨Z911,Z4520,Z911,Z911⟩,⟨(R u32 Z1608 32),Z5502,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2438,Z6466,Z2438,Z2438⟩⟩,⟨⟨(R u78 Z262 78),Z3505,Z7743,(R u78 Z262 78)⟩,⟨Z1105,Z4730,Z1105,Z1105⟩,⟨(R u4 Z1825 4),(R Z5702 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2672,Z6740,Z2672,Z2672⟩⟩,⟨⟨(R u78 Z479 78),Z3729,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1300,(R (R Z5018 u15 15) u124 124),Z1300,Z1300⟩,⟨Z2029,(R Z5857 u124 124),Z2029,Z2029⟩,⟨(R u117 Z2788 117),(R Z6986 u104 104),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4080 u15 15),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1422,Z5331,Z1422,Z1422⟩,⟨Z2221,Z6150,Z2221,Z2221⟩,⟨(R u57 Z2954 57),Z7233,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3351,Z7595,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u87 Z956 87),Z4566,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u64 (R u32 Z1625 32) 64),Z5551,(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨(R (R u112 (R (R Z2506 u104 104) u110 110) 112) u128 128),(R Z6519 u110 110),(R (R u112 (R (R Z2506 u104 104) u110 110) 112) u128 128),(R (R u112 (R (R Z2506 u104 104) u110 110) 112) u128 128)⟩⟩,⟨⟨Z322,Z3586,Z7801,Z322⟩,⟨(R u87 Z1158 87),(R Z4940 u15 15),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z1871,Z5742,Z1871,Z1871⟩,⟨Z2705,Z6782,Z2705,Z2705⟩⟩,⟨⟨Z545,Z3763,Z545,Z545⟩,⟨Z1330,(R (R Z5048 u15 15) u124 124),Z1330,Z1330⟩,⟨(R u57 Z2100 57),Z5954,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2846 117),(R Z7076 u104 104),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z740,Z4184,Z740,Z740⟩,⟨Z1474,Z5377,Z1474,Z1474⟩,⟨Z2245,Z6238,Z2245,Z2245⟩,⟨(R u57 Z3011 57),(R Z7268 u110 110),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3412,(R (R Z7674 u104 104) u110 110),(R u68 Z166 68)⟩,⟨(R u68 Z1002 68),Z4616,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1734,Z5579,Z1734,Z1734⟩,⟨Z2598,Z6562,Z2598,Z2598⟩⟩,⟨⟨(R u68 Z365 68),Z3641,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u87 Z1181 87),(R Z4962 u15 15),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1935,Z5778,Z1935,Z1935⟩,⟨(R u117 Z2737 117),Z6837,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z583 68),Z3801,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1363,Z5107,Z1363,Z1363⟩,⟨Z2151,Z6022,Z2151,Z2151⟩,⟨(R (R Z2911 u104 104) u128 128),(R Z7122 u104 104),(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨Z758,Z4311,Z758,Z758⟩,⟨(R u32 Z1511 32),Z5411,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2321,Z6306,Z2321,Z2321⟩,⟨(R u64 Z3071 64),Z7402,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 Z3219 64),Z7472,(R u65 Z23 65)⟩,⟨Z882,Z4480,Z882,Z882⟩,⟨(R u87 Z1590 87),(R Z5470 u124 124),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R (R Z2425 u15 15) u48 48),Z6406,(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩⟩,⟨⟨(R u65 Z214 65),Z3477,Z7713,(R u65 Z214 65)⟩,⟨(R u117 Z1067 117),Z4717,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1790,Z5681,Z1790,Z1790⟩,⟨Z2648,(R Z6674 u110 110),Z2648,Z2648⟩⟩,⟨⟨Z436,Z3710,Z436,Z436⟩,⟨(R u121 Z1268 121),(R (R Z4999 u15 15) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1995,Z5824,Z1995,Z1995⟩,⟨(R u53 Z2760 53),Z6920,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z637,Z3873,Z637,Z637⟩,⟨Z1392,(R Z5187 u124 124),Z1392,Z1392⟩,⟨Z2194,Z6110,Z2194,Z2194⟩,⟨(R u121 Z2942 121),Z7189,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u64 (R u32 Z3273 32) 64),(R (R Z7553 u104 104) u110 110),(R u68 (R u65 Z62 65) 68)⟩,⟨Z916,Z4534,Z916,Z916⟩,⟨(R u64 (R u32 Z1613 32) 64),(R Z5507 u124 124),(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨Z2442,Z6494,Z2442,Z2442⟩⟩,⟨⟨(R u78 Z274 78),Z3531,Z7749,(R u78 Z274 78)⟩,⟨Z1116,(R Z4907 u15 15),Z1116,Z1116⟩,⟨(R u4 Z1833 4),(R Z5706 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2680,Z6745,Z2680,Z2680⟩⟩,⟨⟨(R Z514 u15 15),Z3735,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1311,(R (R Z5026 u15 15) u124 124),Z1311,Z1311⟩,⟨Z2042,(R Z5861 u124 124),Z2042,Z2042⟩,⟨(R u53 Z2807 53),Z7038,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4104 u15 15),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5337 u124 124),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2225,Z6178,Z2225,Z2225⟩,⟨(R u121 Z2978 121),Z7239,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3357,(R Z7637 u104 104),(R u4 Z153 4)⟩,⟨Z970,Z4586,Z970,Z970⟩,⟨(R u65 Z1689 65),Z5557,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6537,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z334,Z3594,Z7810,Z334⟩,⟨(R u87 Z1163 87),(R Z4944 u15 15),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R u53 Z1891 53),(R Z5751 u124 124),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R Z2716 u124 124),Z6791,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u4 Z554 4),Z3780,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1337,(R Z5053 u15 15),Z1337,Z1337⟩,⟨(R u121 Z2117 121),Z5970,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2865,Z7085,Z2865,Z2865⟩⟩,⟨⟨Z746,Z4188,Z746,Z746⟩,⟨Z1495,Z5382,Z1495,Z1495⟩,⟨(R u112 Z2269 112),Z6253,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u57 Z3015 57),(R Z7281 u104 104),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3418,Z7685,(R u68 Z170 68)⟩,⟨(R u68 Z1010 68),(R Z4638 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1743,Z5583,Z1743,Z1743⟩,⟨Z2607,Z6594,Z2607,Z2607⟩⟩,⟨⟨(R u68 Z377 68),Z3647,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u32 Z1196 32),(R Z4967 u15 15),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z1942,Z5782,Z1942,Z1942⟩,⟨(R u117 Z2741 117),Z6860,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3823,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1372,Z5114,Z1372,Z1372⟩,⟨Z2160,Z6042,Z2160,Z2160⟩,⟨(R u57 Z2926 57),Z7129,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u112 Z791 112),(R Z4360 u124 124),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1531,(R Z5416 u124 124),Z1531,Z1531⟩,⟨(R Z2344 u110 110),Z6318,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7424,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3256,Z7504,(R u65 Z27 65)⟩,⟨Z892,(R Z4504 u124 124),Z892,Z892⟩,⟨(R u87 Z1594 87),(R Z5485 u124 124),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u112 Z2430 112),Z6418,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z228,Z3489,(R Z7721 u104 104),Z228⟩,⟨Z1088,(R Z4721 u124 124),Z1088,Z1088⟩,⟨Z1808,Z5686,Z1808,Z1808⟩,⟨Z2661,Z6713,Z2661,Z2661⟩⟩,⟨⟨(R Z461 u14 14),Z3716,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u121 Z1276 121),(R Z5004 u15 15),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2016,Z5834,Z2016,Z2016⟩,⟨(R u117 Z2780 117),Z6944,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z641,Z3878,Z641,Z641⟩,⟨Z1396,Z5192,Z1396,Z1396⟩,⟨Z2202,Z6125,Z2202,Z2202⟩,⟨Z2946,(R Z7196 u104 104),Z2946,Z2946⟩⟩⟩,⟨⟨⟨Z88,(R u64 (R u32 Z3282 32) 64),Z7567,Z88⟩,⟨Z941,(R Z4544 u124 124),Z941,Z941⟩,⟨(R u32 Z1617 32),Z5530,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2447,Z6502,Z2447,Z2447⟩⟩,⟨⟨(R Z303 u15 15),Z3564,(R Z7759 u110 110),(R Z303 u15 15)⟩,⟨Z1123,(R Z4913 u15 15),Z1123,Z1123⟩,⟨(R u4 Z1838 4),Z5716,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2689,Z6754,Z2689,Z2689⟩⟩,⟨⟨Z525,Z3741,Z525,Z525⟩,⟨Z1317,(R (R Z5033 u15 15) u124 124),Z1317,Z1317⟩,⟨Z2053,(R Z5866 u124 124),Z2053,Z2053⟩,⟨(R u53 Z2820 53),Z7056,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4116 u15 15),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1447,Z5362,Z1447,Z1447⟩,⟨Z2235,Z6194,Z2235,Z2235⟩,⟨(R u121 Z2982 121),Z7248,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3375,(R Z7654 u104 104),(R u4 Z157 4)⟩,⟨(R u4 Z980 4),Z4598,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u65 Z1700 65),(R Z5563 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6545 u104 104),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u4 Z341 4),Z3620,(R Z7828 u110 110),(R u4 Z341 4)⟩,⟨(R u87 Z1169 87),(R Z4951 u15 15),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨(R u117 Z1907 117),(R Z5758 u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2723 53),(R Z6823 u104 104),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3787,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1341,Z5074,Z1341,Z1341⟩,⟨(R u121 Z2125 121),Z5990,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 Z2879 64),Z7107,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z750,Z4274,Z750,Z750⟩,⟨Z1499,Z5389,Z1499,Z1499⟩,⟨(R Z2292 u124 124),(R Z6270 u104 104),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R u121 Z3039 121),(R Z7337 u104 104),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3425,Z7692,(R u68 Z174 68)⟩,⟨(R u68 Z1016 68),Z4648,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1752,Z5659,Z1752,Z1752⟩,⟨Z2611,(R Z6614 u110 110),Z2611,Z2611⟩⟩,⟨⟨(R u1 Z392 1),Z3674,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u87 Z1212 87),(R Z4971 u15 15),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z1969,(R Z5786 u124 124),Z1969,Z1969⟩,⟨(R u117 Z2747 117),(R Z6872 u104 104),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z619,Z3837,Z619,Z619⟩,⟨Z1376,Z5142,Z1376,Z1376⟩,⟨Z2171,Z6058,Z2171,Z2171⟩,⟨(R u121 Z2930 121),Z7135,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z817 1),Z4386,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1535,Z5422,Z1535,Z1535⟩,⟨Z2353,(R Z6334 u110 110),Z2353,Z2353⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7432,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31804 ok31804)
