import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1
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
private def s25943 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1135006071070359604) (lf 90117) (lf 90117)) (node (lf 15637749927) (lf 1080962874132250676) (lf 15637749927) (lf 15637749927)) (node (lf 5302231115) (lf 6789149494732342476814) (lf 5302231115) (lf 5302231115)) (node (lf 8523800679) (lf 1153035866164822072) (lf 8523800679) (lf 8523800679))) (node (node (lf 13624254603) (lf 138547525828732) (lf 13624254603) (lf 13624254603)) (node (lf 1071953480082866342) (lf 1135019264605536332) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14832836805) (lf 8560117993903508357140) (lf 14832836805) (lf 14832836805)) (lf 3260685)) (node (node (lf 12147957909) (lf 126450683084828) (lf 12147957909) (lf 12147957909)) (node (lf 16577257623) (lf 1135043453861691488) (lf 16577257623) (lf 16577257623)) (node (lf 128108608413863) (lf 1153024869035114522) (lf 128108608413863) (lf 128108608413863)) (lf 3227973)) (node (node (lf 10805797015) (lf 6862999539014284247086) (lf 10805797015) (lf 10805797015)) (node (lf 12685090977) (lf 6936696424625011425292) (lf 12685090977) (lf 12685090977)) (node (lf 1957999) (lf 8560081973902582349860) (lf 1957999) (lf 1957999)) (lf 3408255))) (node (node (node (lf 1597603) (lf 1080976069681348684) (lf 1597603) (lf 1597603)) (node (lf 12550774955) (lf 1035926878798266420) (lf 12550774955) (lf 12550774955)) (node (lf 59929625468941) (lf 140747018321934) (lf 59929625468941) (lf 59929625468941)) (node (lf 141303956054201) (lf 1153035866433257532) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 112711552868493) (lf 95662746484764) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702673) (lf 9298239989218691383372) (lf 11879702673) (lf 11879702673)) (node (lf 66526963769431) (lf 1153049057888632852) (lf 66526963769431) (lf 66526963769431)) (lf 3227927)) (node (node (lf 3825475609) (lf 6862972516317008347180) (lf 3825475609) (lf 3825475609)) (node (lf 12416622745) (lf 936845486160740400) (lf 12416622745) (lf 12416622745)) (node (lf 16712016103) (lf 7969732118148251156512) (lf 16712016103) (lf 16712016103)) (lf 3424599)) (node (node (lf 10625756950164750401552) (lf 918829987267182638) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 4765294659) (lf 828739301411323916) (lf 4765294659) (lf 4765294659)) (node (lf 62129454063665) (lf 6789194543922755797030) (lf 62129454063665) (lf 62129454063665)) (lf 5771591685))) (node (node (node (lf 1368199) (lf 9060728910) (lf 1368199) (lf 1368199)) (node (lf 103915460059301) (lf 102261024473146) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707854109071898132676) (lf 6789095454835348815892) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 141304224653533) (lf 8560226106682844512324) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 5435957263) (lf 1135006070465789980) (lf 5435957263) (lf 5435957263)) (node (lf 12550840499) (lf 1080990361923141710) (lf 12550840499) (lf 12550840499)) (node (lf 68725987057741) (lf 8560136009401529499670) (lf 68725987057741) (lf 68725987057741)) (lf 3162407)) (node (node (lf 1270046982634954770) (lf 8486340038001930223660) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 94905178124557991190806554) (lf 5534689831825006821388) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 893003) (lf 846764695037116448) (lf 893003) (lf 893003)) (lf 3342697)) (node (node (lf 10773132750418941878276) (lf 1135002771931185198) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 56630687899719) (lf 8117504218126684389388) (lf 56630687899719) (lf 56630687899719)) (node (lf 141303419347121) (lf 8117396151526836600880) (lf 141303419347121) (lf 141303419347121)) (lf 9060728860))) (node (node (node (lf 1646725) (lf 8456503303) (lf 1646725) (lf 1646725)) (node (lf 1433647) (lf 102263037886522) (lf 1433647) (lf 1433647)) (node (lf 62128917192783) (lf 8117288049742616723476) (lf 62128917192783) (lf 62128917192783)) (lf 3162371)) (node (node (lf 14027202705) (lf 1117004865827602460) (lf 14027202705) (lf 14027202705)) (node (lf 93091568025198314593222676) (lf 1117019159478976598) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 843875) (lf 8117288053041151606810) (lf 843875) (lf 843875)) (lf 3178809)) (node (node (lf 51129237069845) (lf 94564443144236) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723570745373) (lf 6936651388628737638412) (lf 68723570745373) (lf 68723570745373)) (node (lf 8389533805) (lf 7674737335355692335136) (lf 8389533805) (lf 8389533805)) (lf 3408249)) (node (node (lf 15503515811) (lf 837768493180338228) (lf 15503515811) (lf 15503515811)) (node (lf 7047028805) (lf 7305586271203111387150) (lf 7047028805) (lf 7047028805)) (node (lf 974947) (lf 7969930285327948841008) (lf 974947) (lf 974947)) (lf 95666572099630)))) (node (node (node (node (lf 155659) (lf 98964502642695) (lf 155659) (lf 155659)) (node (lf 12416589993) (lf 98962489655348) (lf 12416589993) (lf 12416589993)) (node (lf 13758980291) (lf 1153012773601722382) (lf 13758980291) (lf 13758980291)) (node (lf 2040055) (lf 1153042463234687032) (lf 2040055) (lf 2040055))) (node (node (lf 13624369291) (lf 918828887084204060) (lf 13624369291) (lf 13624369291)) (node (lf 1450033) (lf 1117004865827684428) (lf 1450033) (lf 1450033)) (node (lf 14765719748) (lf 8117414150532183326740) (lf 14765719748) (lf 14765719748)) (lf 3211535)) (node (node (lf 10256777027746147745798) (lf 8456503324) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 135252279607446) (lf 1080990362862747750) (lf 135252279607446) (lf 135252279607446)) (node (lf 1071984270166769830) (lf 7969930273233320935450) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3342663)) (node (node (lf 1319055) (lf 810743596881182766) (lf 1319055) (lf 1319055)) (node (lf 17248526497) (lf 8117288045344570212364) (lf 17248526497) (lf 17248526497)) (node (lf 7584210991) (lf 7969822192339821985828) (lf 7584210991) (lf 7584210991)) (lf 3539327))) (node (node (node (lf 303109) (lf 1135019265209892940) (lf 303109) (lf 303109)) (node (lf 12550758563) (lf 9298276004821570879540) (lf 12550758563) (lf 12550758563)) (node (lf 100344827939109294114947084) (lf 8117459183229922230286) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1153058410315055288) (lf 1153049060572987452) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 918828891648401540) (lf 1080959575597105180) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879686289) (lf 1135019264740130892) (lf 11879686289) (lf 11879686289)) (node (lf 12691792317210438467608) (lf 720658407912374294) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3162395)) (node (node (lf 14563877015) (lf 9150368781461153497132) (lf 14563877015) (lf 14563877015)) (node (lf 2039993) (lf 17180680254) (lf 2039993) (lf 2039993)) (node (lf 132506789404873) (lf 1153012774809681952) (lf 132506789404873) (lf 132506789404873)) (lf 3318163)) (node (node (lf 2617548835) (lf 918829989951537198) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 1153022669072302092) (lf 1613893) (lf 1613893)) (node (lf 13577312605488242360368) (lf 7674674288259443916838) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 6442680327))) (node (node (node (lf 335889) (lf 126450683002887) (lf 335889) (lf 335889)) (node (lf 97318390243469) (lf 1135009369000886330) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854107422429315212) (lf 7969687075554907602964) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140754468831420) (lf 8117540278809540624454) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 3288604689) (lf 102260353220636) (lf 3288604689) (lf 3288604689)) (node (lf 1466531) (lf 1117024657037197390) (lf 1466531) (lf 1466531)) (node (lf 1810637) (lf 8117504223624242528278) (lf 1810637) (lf 1810637)) (lf 3506477)) (node (node (lf 1269907) (lf 837764097147093036) (lf 1269907) (lf 1269907)) (node (lf 846779546229620890) (lf 6493920523659648335884) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 909355) (lf 8117414157129253093408) (lf 909355) (lf 909355)) (lf 3506539)) (node (node (lf 12148056227) (lf 1116988373153349678) (lf 12148056227) (lf 12148056227)) (node (lf 98531217821732469624815622) (lf 1153042460281896972) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789224625) (lf 7674692308155511570480) (lf 132506789224625) (lf 132506789224625)) (lf 94566926254124))) (node (node (node (lf 1384601) (lf 1135033558995271782) (lf 1384601) (lf 1384601)) (node (lf 34637904994319) (lf 1035930177333149754) (lf 34637904994319) (lf 34637904994319)) (node (lf 53331750395921) (lf 738671706910261268) (lf 53331750395921) (lf 53331750395921)) (lf 3482023)) (node (node (lf 1812111379) (lf 6443089948) (lf 1812111379) (lf 1812111379)) (node (lf 101716973625493) (lf 1135039055815114838) (lf 101716973625493) (lf 101716973625493)) (node (lf 15839592644) (lf 6789194537325686030362) (lf 15839592644) (lf 15839592644)) (lf 3309881)) (node (node (lf 18143888187405) (lf 1080958476085887020) (lf 18143888187405) (lf 18143888187405)) (node (lf 139100906021037) (lf 6493947545257412608012) (lf 139100906021037) (lf 139100906021037)) (node (lf 8389500973) (lf 8560226086891635212320) (lf 8389500973) (lf 8389500973)) (lf 3506553)) (node (node (lf 2751782949) (lf 9297996781644673400884) (lf 2751782949) (lf 2751782949)) (node (lf 13490512069) (lf 6125012664882062114830) (lf 13490512069) (lf 13490512069)) (node (lf 811059) (lf 8117540266714912718896) (lf 811059) (lf 811059)) (lf 1135002772535476270)))) (node (node (node (node (lf 548899) (lf 1035930175722176517) (lf 548899) (lf 548899)) (node (lf 1400875) (lf 98964502921268) (lf 1400875) (lf 1400875)) (node (lf 1663115) (lf 6936804512115580141582) (lf 1663115) (lf 1663115)) (node (lf 13872496543863466164312) (lf 1044938474622795836) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 42333143965709) (lf 1035922479140667420) (lf 42333143965709) (lf 42333143965709)) (node (lf 62125695672337) (lf 1080976068271931468) (lf 62125695672337) (lf 62125695672337)) (node (lf 14765555860) (lf 972858889278570516) (lf 14765555860) (lf 14765555860)) (lf 3326223)) (node (node (lf 1253401) (lf 126452293746716) (lf 1253401) (lf 1253401)) (node (lf 66524279119897) (lf 1117024657439916144) (lf 66524279119897) (lf 66524279119897)) (node (lf 66528037642343) (lf 1153040262198132762) (lf 66528037642343) (lf 66528037642343)) (lf 3457357)) (node (node (lf 1237135) (lf 7527109347266800336942) (lf 1237135) (lf 1237135)) (node (lf 17248428193) (lf 747674508118507532) (lf 17248428193) (lf 17248428193)) (node (lf 8523735119) (lf 7674692301558441803812) (lf 8523735119) (lf 8523735119)) (lf 95666571690012))) (node (node (node (lf 1351813) (lf 126452897726542) (lf 1351813) (lf 1351813)) (node (lf 26941055131661) (lf 918836584336949306) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713566560397) (lf 8117540248023215046670) (lf 112713566560397) (lf 112713566560397)) (node (lf 1040507) (lf 972891874627551294) (lf 1040507) (lf 1040507))) (node (node (lf 9961593105863866925062) (lf 837768490630152220) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 16174686353) (lf 136347495612494) (lf 16174686353) (lf 16174686353)) (node (lf 16711884953) (lf 1153009475603660822) (lf 16711884953) (lf 16711884953)) (lf 3178785)) (node (node (lf 12416458905) (lf 810742496698466348) (lf 12416458905) (lf 12416458905)) (node (lf 16711622825) (lf 5903597691702104670220) (lf 16711622825) (lf 16711622825)) (node (lf 16175145161) (lf 7969786161343779700768) (lf 16175145161) (lf 16175145161)) (lf 3490145)) (node (node (lf 11476983971) (lf 1080959575597367342) (lf 11476983971) (lf 11476983971)) (node (lf 1614019) (lf 936825693676224524) (lf 1614019) (lf 1614019)) (node (lf 132507192074417) (lf 1153024869840420902) (lf 132507192074417) (lf 132507192074417)) (lf 136347495137285))) (node (node (node (lf 79791760605869320014184452) (lf 138546787303431) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130304812884133) (lf 1080966172667199546) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535523106831) (lf 6125039689778361270292) (lf 44535523106831) (lf 44535523106831)) (node (lf 14093884496544902529086) (lf 1153040265822011472) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805715087) (lf 1116994970222805020) (lf 10805715087) (lf 10805715087)) (node (lf 1482805) (lf 136347898544206) (lf 1482805) (lf 1482805)) (node (lf 53332555800657) (lf 1153049058022850582) (lf 53332555800657) (lf 53332555800657)) (lf 3178801)) (node (node (lf 12550627475) (lf 9150503889449974857772) (lf 12550627475) (lf 12550627475)) (node (lf 33539064504349) (lf 7231790286609372577804) (lf 33539064504349) (lf 33539064504349)) (node (lf 1958125) (lf 936836688792502304) (lf 1958125) (lf 1958125)) (lf 3441009)) (node (node (lf 6641602578041397330052) (lf 9298239972726016966702) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 126457193447558) (lf 6124985643284297842702) (lf 126457193447558) (lf 126457193447558)) (node (lf 8892402629997261095088) (lf 7305793455477668479024) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 1135001673023848492))) (node (node (node (lf 1138699) (lf 131950456062064) (lf 1138699) (lf 1138699)) (node (lf 91277957880799342247591950) (lf 9298276008120105762874) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 132505178579089) (lf 7674638249566820237332) (lf 132505178579089) (lf 132505178579089)) (lf 3211529)) (node (node (lf 12013707411) (lf 138546787237916) (lf 12013707411) (lf 12013707411)) (node (lf 828761849185206420) (lf 138546921832534) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1892455) (lf 1153018271965249562) (lf 1892455) (lf 1892455)) (lf 3473723)) (node (node (lf 51129505521677) (lf 8855473077860397006892) (lf 51129505521677) (lf 51129505521677)) (node (lf 139100905971885) (lf 7674539165976971395084) (lf 139100905971885) (lf 139100905971885)) (node (lf 16175177933) (lf 1153040262600785952) (lf 16175177933) (lf 16175177933)) (lf 3391869)) (node (node (lf 3288670245) (lf 918833286473154612) (lf 3288670245) (lf 3288670245)) (node (lf 14027399365) (lf 6493974567954688507918) (lf 14027399365) (lf 14027399365)) (node (lf 2015410) (lf 846777889176649784) (lf 2015410) (lf 2015410)) (lf 98961281417221)))) (node (node (node (node (lf 1204363) (lf 1135009369739460666) (lf 1204363) (lf 1204363)) (node (lf 3959775267) (lf 98964503003188) (lf 3959775267) (lf 3959775267)) (node (lf 51132727140421) (lf 8117396132835138928654) (lf 51132727140421) (lf 51132727140421)) (node (lf 141303956299993) (lf 8117459208518689669180) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 81000834017446539126980612) (lf 94566456066076) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11216124826914660876304) (lf 8855473095452583051340) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12618104419557713788950) (lf 8117459186528457113620) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3277077)) (node (node (lf 5972893719) (lf 1135043453861691420) (lf 5972893719) (lf 5972893719)) (node (lf 1405189058262794264) (lf 936831192509579286) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 66528037642281) (lf 6789140497428692369440) (lf 66528037642281) (lf 66528037642281)) (lf 3440975)) (node (node (lf 53328528777233) (lf 9150422825756193669166) (lf 53328528777233) (lf 53328528777233)) (node (lf 140750106263712) (lf 7969786150348663422988) (lf 140750106263712) (lf 140750106263712)) (node (lf 16175194287) (lf 7674728330355460833316) (lf 16175194287) (lf 16175194287)) (lf 112159246352412))) (node (node (node (lf 319495) (lf 138547525812302) (lf 319495) (lf 319495)) (node (lf 33538124849165) (lf 9150503897146556252218) (lf 33538124849165) (lf 33538124849165)) (node (lf 121510062301325) (lf 1153003977911222292) (lf 121510062301325) (lf 121510062301325)) (node (lf 14020088513050675347516) (lf 140752253059134) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1187857) (lf 98962489376796) (lf 1187857) (lf 1187857)) (node (lf 3557187619) (lf 131948912312398) (lf 3557187619) (lf 3557187619)) (node (lf 14832722075) (lf 8117396137233185439766) (lf 14832722075) (lf 14832722075)) (lf 3195173)) (node (node (lf 32437539397651) (lf 9297969755648862617644) (lf 32437539397651) (lf 32437539397651)) (node (lf 94905178124558541550665770) (lf 7674485122781442850828) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 136905372803273) (lf 7674674284960909033504) (lf 136905372803273) (lf 136905372803273)) (lf 3424615)) (node (node (lf 29140078338083) (lf 95663954772014) (lf 29140078338083) (lf 29140078338083)) (node (lf 1679557) (lf 1153029266142167052) (lf 1679557) (lf 1679557)) (node (lf 141303419347177) (lf 7231952435987167510576) (lf 141303419347177) (lf 141303419347177)) (lf 138546786828295))) (node (node (node (lf 1646727) (lf 131950455947360) (lf 1646727) (lf 1646727)) (node (lf 8707655931444491223180) (lf 1035930175722487866) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1712209) (lf 720657308400746516) (lf 1712209) (lf 1712209)) (node (lf 17249050873) (lf 1153042465382170712) (lf 17249050873) (lf 17249050873))) (node (node (lf 11879456909) (lf 112155958018076) (lf 11879456909) (lf 11879456909)) (node (lf 33538661720085) (lf 136347495694422) (lf 33538661720085) (lf 33538661720085)) (node (lf 1585320401323098192) (lf 6936696432321592819738) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3375413)) (node (node (lf 33537319477275) (lf 1080958476085739564) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723570860061) (lf 8117234002149041668108) (lf 68723570860061) (lf 68723570860061)) (node (lf 1958059) (lf 140748226281504) (lf 1958059) (lf 1958059)) (lf 3539313)) (node (node (lf 11745435815) (lf 1135002772065714222) (lf 11745435815) (lf 11745435815)) (node (lf 5973286983) (lf 8117234003248553295886) (lf 5973286983) (lf 5973286983)) (node (lf 974965) (lf 7674737344151785357360) (lf 974965) (lf 974965)) (lf 918829990421299246))) (node (node (node (lf 1812062219) (lf 136348502573176) (lf 1812062219) (lf 1812062219)) (node (lf 131403519221927) (lf 112156629123148) (lf 131403519221927) (lf 131403519221927)) (node (lf 131955422724240) (lf 828743699457835028) (lf 131955422724240) (lf 131955422724240)) (lf 3326217)) (node (node (lf 10182728842672787832836) (lf 131948912230428) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12416508055) (lf 126452293746784) (lf 12416508055) (lf 12416508055)) (node (lf 108203214782563847118798886) (lf 8117396139432208695322) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3277119)) (node (node (lf 51131384569877) (lf 1080958477025542188) (lf 51131384569877) (lf 51131384569877)) (node (lf 174830805049402) (lf 1153006176397639692) (lf 174830805049402) (lf 174830805049402)) (node (lf 1941677) (lf 8560036937906308562980) (lf 1941677) (lf 1941677)) (lf 3506557)) (node (node (lf 7046832169) (lf 918833288486420532) (lf 7046832169) (lf 7046832169)) (node (lf 15638077641) (lf 7969714093854136991758) (lf 15638077641) (lf 15638077641)) (node (lf 2023543) (lf 990893079265787960) (lf 2023543) (lf 2023543)) (lf 98964972765236))))) (node (node (node (node (node (lf 155653) (lf 1135006071204577332) (lf 155653) (lf 155653)) (node (lf 11879653541) (lf 1116991671688085556) (lf 11879653541) (lf 11879653541)) (node (lf 5167996995) (lf 7305658328797149446158) (lf 5167996995) (lf 5167996995)) (node (lf 8523800663) (lf 8117540271112959230008) (lf 8523800663) (lf 8523800663))) (node (node (lf 11476787339) (lf 783720896249823260) (lf 11476787339) (lf 11476787339)) (node (lf 1071953480082866318) (lf 112158642389068) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 14832836757) (lf 1153022669609173012) (lf 14832836757) (lf 14832836757)) (lf 3293453)) (node (node (lf 810731505810817156) (lf 131948912312348) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101167016493206) (lf 136347898544224) (lf 101167016493206) (lf 101167016493206)) (node (lf 135805726941351) (lf 936833390257618970) (lf 135805726941351) (lf 135805726941351)) (lf 3260741)) (node (node (lf 10805797007) (lf 7527082325669036064814) (lf 10805797007) (lf 10805797007)) (node (lf 17248526521) (lf 720652910354235404) (lf 17248526521) (lf 17248526521)) (node (lf 7584211047) (lf 1153018272636338212) (lf 7584211047) (lf 7584211047)) (lf 3441023))) (node (node (node (lf 7158066364012550996100) (lf 1117004865827602437) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 9150666023434607001652) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947140) (lf 7305793436785970806798) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835801273) (lf 8117540273311982485564) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 774698310208405636) (lf 95663283355676) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16174686383) (lf 1080976069211586636) (lf 16174686383) (lf 16174686383)) (node (lf 53332287348761) (lf 8117261029244364079126) (lf 53332287348761) (lf 53332287348761)) (lf 3277079)) (node (node (lf 5972959257) (lf 7527055302971760164908) (lf 5972959257) (lf 5972959257)) (node (lf 16711622837) (lf 936849884207251512) (lf 16711622837) (lf 16711622837)) (node (lf 15638257865) (lf 6789149504627947126816) (lf 15638257865) (lf 15638257865)) (lf 3178841)) (node (node (lf 1319065) (lf 918829987938271278) (lf 1319065) (lf 1319065)) (node (lf 13356277955) (lf 7674674273965792755724) (lf 13356277955) (lf 13356277955)) (node (lf 13577312605488510992464) (lf 8560081975002093977638) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 5771591687))) (node (node (node (lf 1630343) (lf 8926265430) (lf 1630343) (lf 1630343)) (node (lf 95119232770189) (lf 1035930175722340410) (lf 95119232770189) (lf 95119232770189)) (node (lf 8117504253868195217548) (lf 6936669407425293664276) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 141304224653501) (lf 1153035866970128452) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 2214731789) (lf 98964502642716) (lf 2214731789) (lf 2214731789)) (node (lf 12148170915) (lf 1117019159478976590) (lf 12148170915) (lf 12148170915)) (node (lf 53332555702301) (lf 1153024868766679062) (lf 53332555702301) (lf 53332555702301)) (lf 3227943)) (node (node (lf 1270046982634954762) (lf 8855274919476792344620) (lf 1270046982634954762) (lf 1270046982634954762)) (node (lf 103366643826858) (lf 5682263784414951669772) (lf 103366643826858) (lf 103366643826858)) (node (lf 892971) (lf 7305757417884556427296) (lf 892971) (lf 892971)) (lf 3359083)) (node (node (lf 99517145063587) (lf 95665968037934) (lf 99517145063587) (lf 99517145063587)) (node (lf 56630687948871) (lf 1153035863212032012) (lf 56630687948871) (lf 56630687948871)) (node (lf 132507057660081) (lf 8560118009296671146032) (lf 132507057660081) (lf 132507057660081)) (lf 810742499852582956))) (node (node (node (lf 1253521) (lf 9060728928) (lf 1253521) (lf 1253521)) (node (lf 26941189349391) (lf 8855473085556978401338) (lf 26941189349391) (lf 26941189349391)) (node (lf 53331750412305) (lf 8560009907512451268628) (lf 53331750412305) (lf 53331750412305)) (lf 3195139)) (node (node (lf 7674638256168252850316) (lf 1135019264605519900) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 103915996995733) (lf 1135033558256894038) (lf 103915996995733) (lf 103915996995733)) (node (lf 811075) (lf 8560009910810986151962) (lf 811075) (lf 811075)) (lf 3211577)) (node (node (lf 33537051025421) (lf 1116987273641639980) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685107381) (lf 8117243009348296425484) (lf 12685107381) (lf 12685107381)) (node (lf 7584194637) (lf 7969885240535582031904) (lf 7584194637) (lf 7584194637)) (lf 3424633)) (node (node (lf 15503581351) (lf 8486340042399976734772) (lf 15503581351) (lf 15503581351)) (node (lf 5973352521) (lf 8559964868217642598414) (lf 5973352521) (lf 5973352521)) (node (lf 974931) (lf 8117504237917893689392) (lf 974931) (lf 974931)) (lf 1035923580867362862)))) (node (node (node (node (lf 286731) (lf 98965107228724) (lf 286731) (lf 286731)) (node (lf 15637815465) (lf 1080962874132316212) (lf 15637815465) (lf 15637815465)) (node (lf 1679563) (lf 6789194530728616263694) (lf 1679563) (lf 1679563)) (node (lf 2023655) (lf 891816085010497596) (lf 2023655) (lf 2023655))) (node (node (lf 7453250302387237781643) (lf 94563234840604) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189365801) (lf 1135019264605601868) (lf 26941189365801) (lf 26941189365801)) (node (lf 120960776175764) (lf 8560136008302017871892) (lf 120960776175764) (lf 120960776175764)) (lf 3244303)) (node (node (lf 1252047977019793414) (lf 1080990361923141660) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 135251876954262) (lf 1117019159881777254) (lf 135251876954262) (lf 135251876954262)) (node (lf 1108013067185733798) (lf 8117504225823265783834) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3244363)) (node (node (lf 10403111055) (lf 9150395804158429397038) (lf 10403111055) (lf 10403111055)) (node (lf 12416589985) (lf 8560009903114404757516) (lf 12416589985) (lf 12416589985)) (node (lf 8523735143) (lf 8117396144929766834212) (lf 8523735143) (lf 8523735143)) (lf 94560953008133))) (node (node (node (lf 565253) (lf 112159112544332) (lf 565253) (lf 565253)) (node (lf 12550758539) (lf 1116991672091082804) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939107644646129676) (lf 8560181040999756775438) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1121531562716496056) (lf 990900775847247934) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1171471) (lf 1116988373152940060) (lf 1171471) (lf 1171471)) (node (lf 16174686381) (lf 6443155534) (lf 16174686381) (lf 16174686381)) (node (lf 12691900403601495359512) (lf 7305631311597431685142) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3195163)) (node (node (lf 10805780629) (lf 6862999537914772619308) (lf 10805780629) (lf 10805780629)) (node (lf 16711622825) (lf 990906273875329104) (lf 16711622825) (lf 16711622825)) (node (lf 132506789404841) (lf 6789194540624220913696) (lf 132506789404841) (lf 132506789404841)) (lf 3375457)) (node (node (lf 11208532131) (lf 95663283617838) (lf 11208532131) (lf 11208532131)) (node (lf 11953832472922519257092) (lf 7674692288364302270476) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 13577312604388730732592) (lf 8560118003799113007142) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 9060483100))) (node (node (node (lf 598033) (lf 131950321729622) (lf 598033) (lf 598033)) (node (lf 103915728511117) (lf 102263037739066) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854109071898083468) (lf 8117261028144852451348) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1153060608667254972) (lf 8560262136579375169606) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 5436088337) (lf 102261024309276) (lf 5436088337) (lf 5436088337)) (node (lf 1466515) (lf 1135039055815114830) (lf 1466515) (lf 1466515)) (node (lf 2072797) (lf 1153035863883120662) (lf 2072797) (lf 2072797)) (lf 3522861)) (node (node (lf 12550627467) (lf 918828887755554860) (lf 12550627467) (lf 12550627467)) (node (lf 102816283967642) (lf 6789068428839538032652) (lf 102816283967642) (lf 102816283967642)) (node (lf 811051) (lf 1153024869437767712) (lf 811051) (lf 811051)) (lf 3285391)) (node (node (lf 11611218085) (lf 1135002771931267118) (lf 11611218085) (lf 11611218085)) (node (lf 109964519030918) (lf 1153049057351761932) (lf 109964519030918) (lf 109964519030918)) (node (lf 141303419117745) (lf 8560136023695180660784) (lf 141303419117745) (lf 141303419117745)) (lf 1035922481221517356))) (node (node (node (lf 1646745) (lf 1135039056419192944) (lf 1646745) (lf 1646745)) (node (lf 34637770743823) (lf 9150666026733141884986) (lf 34637770743823) (lf 34637770743823)) (node (lf 62127843418129) (lf 7231862348601457147924) (lf 62127843418129) (lf 62127843418129)) (lf 3514795)) (node (node (lf 1812127763) (lf 126450682937372) (lf 1812127763) (lf 1812127763)) (node (lf 103915996881045) (lf 131949851967574) (lf 103915996881045) (lf 103915996881045)) (node (lf 15839592612) (lf 7674638252865355120666) (lf 15839592612) (lf 15839592612)) (lf 3359035)) (node (node (lf 33537319477269) (lf 1116987273641721900) (lf 33537319477269) (lf 33537319477269)) (node (lf 12685058221) (lf 6789095450437302304780) (lf 12685058221) (lf 12685058221)) (node (lf 7315497005) (lf 1153035864554209312) (lf 7315497005) (lf 7315497005)) (lf 3187075)) (node (node (lf 3288670247) (lf 837768495193604148) (lf 3288670247) (lf 3288670247)) (node (lf 14027399367) (lf 693632412101591054) (lf 14027399367) (lf 14027399367)) (node (lf 679987) (lf 1153040263674527792) (lf 679987) (lf 679987)) (lf 1135002772669693998)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035930175722176519) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154485291) (lf 1080962874132398132) (lf 3154485291) (lf 3154485291)) (node (lf 1679437) (lf 828740400922951694) (lf 1679437) (lf 1679437)) (node (lf 13872496543863466164280) (lf 140750105329724) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 42334217805837) (lf 1080958476085461020) (lf 42334217805837) (lf 42334217805837)) (node (lf 11215841098488869093392) (lf 1117004865827766348) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106587207) (lf 990873288056487956) (lf 48934106587207) (lf 48934106587207)) (lf 3178773)) (node (node (lf 1677910037) (lf 1117024657037197340) (lf 1677910037) (lf 1677910037)) (node (lf 1405154423310975000) (lf 1135039055949430896) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 62129454243913) (lf 1153042461221421082) (lf 62129454243913) (lf 62129454243913)) (lf 3490125)) (node (node (lf 87971266216078) (lf 837765193437495342) (lf 87971266216078) (lf 87971266216078)) (node (lf 103366442483872) (lf 6789194529629104635916) (lf 103366442483872) (lf 103366442483872)) (node (lf 8523735087) (lf 8560136017098110894116) (lf 8523735087) (lf 8523735087)) (lf 98964972404764))) (node (node (node (lf 1613957) (lf 131948912164869) (lf 1613957) (lf 1613957)) (node (lf 24741897609229) (lf 918836585008037946) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793849485) (lf 5903633724897170210836) (lf 121509793849485) (lf 121509793849485)) (node (lf 1007675) (lf 990906273405468734) (lf 1007675) (lf 1007675))) (node (node (lf 11745239183) (lf 918833285130780700) (lf 11745239183) (lf 11745239183)) (node (lf 8855234388183685070992) (lf 138546787303502) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 136354006106264) (lf 7305658333195195957270) (lf 136354006106264) (lf 136354006106264)) (lf 3211553)) (node (node (lf 14563942553) (lf 810742497369554988) (lf 14563942553) (lf 14563942553)) (node (lf 16711622809) (lf 6124958620587021942796) (lf 16711622809) (lf 16711622809)) (node (lf 16175145129) (lf 8117360113933724549152) (lf 16175145129) (lf 16175145129)) (lf 3514795)) (node (node (lf 12013854883) (lf 1116988373153202222) (lf 12013854883) (lf 12013854883)) (node (lf 13758963909) (lf 972854491232059404) (lf 13758963909) (lf 13758963909)) (node (lf 141303419363537) (lf 140748628934694) (lf 141303419363537) (lf 141303419363537)) (lf 136347495137287))) (node (node (node (lf 1187975) (lf 138547525812310) (lf 1187975) (lf 1187975)) (node (lf 130304812884109) (lf 1116994970223034426) (lf 130304812884109) (lf 130304812884109)) (node (lf 12322920481182758551622) (lf 6493974571253223391252) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1720444884832141374) (lf 8560280156475442823248) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 11879456911) (lf 1135009369000722460) (lf 11879456911) (lf 11879456911)) (node (lf 33538930286629) (lf 138546921832526) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332555800609) (lf 6125039693076896153626) (lf 53332555800609) (lf 53332555800609)) (lf 3244337)) (node (node (lf 12550627467) (lf 9298077842039919706156) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860085) (lf 7305577262904345001996) (lf 68723570860085) (lf 68723570860085)) (node (lf 1941707) (lf 972865486348337184) (lf 1941707) (lf 1941707)) (lf 3457393)) (node (node (lf 1368103) (lf 1080959576537169966) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 6789068429939049660430) (lf 1646665) (lf 1646665)) (node (lf 9445818464107209818288) (lf 7969876242132420296752) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 94566926499884))) (node (node (node (lf 1006739467) (lf 136347898544133) (lf 1006739467) (lf 1006739467)) (node (lf 97318524510375) (lf 1116994970625966138) (lf 97318524510375) (lf 97318524510375)) (node (lf 131955422757064) (lf 7969786154746709934100) (lf 131955422757064) (lf 131955422757064)) (lf 3227913)) (node (node (lf 801725406134829203) (lf 8456355868) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 846777897163456660) (lf 1080990361923141728) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 61029942616135) (lf 828746997992718362) (lf 61029942616135) (lf 61029942616135)) (lf 3522875)) (node (node (lf 51131384602653) (lf 9298194935630231552044) (lf 51131384602653) (lf 51131384602653)) (node (lf 1135011022429913260) (lf 7969687071156861091852) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 16175177901) (lf 8560280130087163756576) (lf 16175177901) (lf 16175177901)) (lf 3416479)) (node (node (lf 3825541157) (lf 8855355988668131672116) (lf 3825541157) (lf 3825541157)) (node (lf 14564270277) (lf 6789122473134578204686) (lf 14564270277) (lf 14564270277)) (node (lf 8389599349) (lf 7674692312553558081592) (lf 8389599349) (lf 8389599349)) (lf 98961281417223)))) (node (node (node (node (lf 1335435) (lf 102263642112058) (lf 1335435) (lf 1335435)) (node (lf 3959775243) (lf 8855473082258443518004) (lf 3959775243) (lf 3959775243)) (node (lf 44535388872717) (lf 846754799432466446) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905775456473) (lf 1153030368875036732) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 81000834017453136398098436) (lf 810743593928343580) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11879702701) (lf 9150621000632472748108) (lf 11879702701) (lf 11879702701)) (node (lf 12618104419557713690646) (lf 8117504222524730900500) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 3293461)) (node (node (lf 2214797333) (lf 136347898544156) (lf 2214797333) (lf 2214797333)) (node (lf 11511308765289616048152) (lf 936833391532834842) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 13282160193960348811304) (lf 738678303980027936) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3457359)) (node (node (lf 1297054836503805968) (lf 9297996778346138517550) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 140749837828256) (lf 8117360102938608271372) (lf 140749837828256) (lf 140749837828256)) (node (lf 16040911023) (lf 7969876235535350530084) (lf 16040911023) (lf 16040911023)) (lf 5234720773))) (node (node (node (lf 581639) (lf 8456355845) (lf 581639) (lf 581639)) (node (lf 90673421238059478307651620) (lf 9298077849736501100602) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306155323533) (lf 5903651739295679725588) (lf 130306155323533) (lf 130306155323533)) (node (lf 14020088513050675216444) (lf 7674737355146901635140) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1140973581) (lf 1035926877187244060) (lf 1140973581) (lf 1140973581)) (node (lf 3959840803) (lf 136347495694414) (lf 3959840803) (lf 3959840803)) (node (lf 1663131) (lf 1153022669743390742) (lf 1663131) (lf 1663131)) (lf 3227941)) (node (node (lf 32437539397643) (lf 810742499382820908) (lf 32437539397643) (lf 32437539397643)) (node (lf 94905178124558541550665754) (lf 7969633027961332547596) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136905372803241) (lf 7969822190140798730272) (lf 136905372803241) (lf 136905372803241)) (lf 3457383)) (node (node (lf 88253503491431971867082756) (lf 1035923578652639278) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 7674737324360576057356) (lf 1630279) (lf 1630279)) (node (lf 132507057856721) (lf 7305739412282139934768) (lf 132507057856721) (lf 132507057856721)) (lf 138547525812252))) (node (node (node (lf 1187973) (lf 138547391594592) (lf 1187973) (lf 1187973)) (node (lf 8707709976289488486540) (lf 1080966172667281466) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535523156041) (lf 7305631310497920057364) (lf 44535523156041) (lf 44535523156041)) (node (lf 17249050865) (lf 1153049062720471132) (lf 17249050865) (lf 17249050865))) (node (node (lf 14026940557) (lf 112156629106716) (lf 14026940557) (lf 14026940557)) (node (lf 93091568025198314593337380) (lf 138546787385430) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1585320401323098144) (lf 720660606935629850) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3424565)) (node (node (lf 51129505521691) (lf 1116987273641574444) (lf 51129505521691) (lf 51129505521691)) (node (lf 33538661785629) (lf 8559955859918876213260) (lf 33538661785629) (lf 33538661785629)) (node (lf 1663147) (lf 7674728328156437577760) (lf 1663147) (lf 1663147)) (lf 3424627)) (node (node (lf 15503532199) (lf 7527109350565335220276) (lf 15503532199) (lf 15503532199)) (node (lf 7047028807) (lf 1153002877996924942) (lf 7047028807) (lf 7047028807)) (node (lf 958563) (lf 8117459201921619902512) (lf 958563) (lf 958563)) (lf 95662746484743))) (node (node (node (lf 9597722763) (lf 138546921832453) (lf 9597722763) (lf 9597722763)) (node (lf 131403519221903) (lf 1035940071326990412) (lf 131403519221903) (lf 131403519221903)) (node (lf 1080978823225868432) (lf 7674674278363839266836) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 3178765)) (node (node (lf 10182836929063844724740) (lf 136347495612444) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16577405095) (lf 1117024657037197408) (lf 16577405095) (lf 16577405095)) (node (lf 108203214782563297027211302) (lf 1153022670011826202) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3350935)) (node (node (lf 51131384569869) (lf 9298276000423524368428) (lf 51131384569869) (lf 51131384569869)) (node (lf 1432213954964701230) (lf 6125039685380314759180) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 16980484301) (lf 1153012775078117412) (lf 16980484301) (lf 16980484301)) (lf 3539325)) (node (node (lf 7046897705) (lf 98961818501172) (lf 7046897705) (lf 7046897705)) (node (lf 15638143177) (lf 8117288046444081840142) (lf 15638143177) (lf 15638143177)) (node (lf 8523817079) (lf 7305793459875714990136) (lf 8523817079) (lf 8523817079)) (lf 1035926879268028468))))) (node (node (node (node (node (lf 90119) (lf 98964502642693) (lf 90119) (lf 90119)) (node (lf 12416524453) (lf 1135006070466002996) (lf 12416524453) (lf 12416524453)) (node (lf 5167996939) (lf 7674593210272011567118) (lf 5167996939) (lf 5167996939)) (node (lf 7986798679) (lf 8560262128882793775160) (lf 7986798679) (lf 7986798679))) (node (node (lf 13624270987) (lf 810742494416699420) (lf 13624270987) (lf 13624270987)) (node (lf 1071953480082833550) (lf 112156629188684) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14564237461) (lf 846758097967349780) (lf 14564237461) (lf 14564237461)) (lf 3326221)) (node (node (lf 1237015) (lf 136347495694364) (lf 1237015) (lf 1237015)) (node (lf 135252279705766) (lf 138546921832544) (lf 135252279705766) (lf 135252279705766)) (node (lf 1108016365787996358) (lf 972862187813453850) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3342661)) (node (node (lf 1319067) (lf 810743595673223214) (lf 1319067) (lf 1319067)) (node (lf 12685025441) (lf 7674566187574735667212) (lf 12685025441) (lf 12685025441)) (node (lf 8523751535) (lf 828752495550857252) (lf 8523751535) (lf 8523751535)) (lf 3473791))) (node (node (node (lf 106501) (lf 1117004866700378188) (lf 106501) (lf 106501)) (node (lf 11745452195) (lf 9298239976024551850036) (lf 11745452195) (lf 11745452195)) (node (lf 100344237589254090412032012) (lf 8560172033800502018062) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1153058410315186392) (lf 1153040264479834172) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 918813498284261508) (lf 95663954444316) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11879686313) (lf 9298276018015710412876) (lf 11879686313) (lf 11879686313)) (node (lf 66526963769417) (lf 6493974572352735019030) (lf 66526963769417) (lf 66526963769417)) (lf 3293463)) (node (node (lf 5973155865) (lf 783720898934194220) (lf 5973155865) (lf 5973155865)) (node (lf 1515689) (lf 936852083230507068) (lf 1515689) (lf 1515689)) (node (lf 15638257833) (lf 747685503234785312) (lf 15638257833) (lf 15638257833)) (lf 3277145)) (node (node (lf 1319057) (lf 9150503890549486485550) (lf 1319057) (lf 1319057)) (node (lf 13624729795) (lf 7969822179145682452492) (lf 13624729795) (lf 13624729795)) (node (lf 13577312605488510992432) (lf 1153018272770555942) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 9060401180))) (node (node (node (lf 139269) (lf 9060483158) (lf 139269) (lf 139269)) (node (lf 103915460059277) (lf 1080966172667134010) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707800064226900869260) (lf 693635710636474388) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 141304224522429) (lf 8560262135479863541828) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 3288473613) (lf 918836583665713180) (lf 3288473613) (lf 3288473613)) (node (lf 12148170899) (lf 1135033558256894030) (lf 12148170899) (lf 12148170899)) (node (lf 68725987057693) (lf 7674737329858134196246) (lf 68725987057693) (lf 68725987057693)) (lf 3309863)) (node (node (lf 1270046982567772170) (lf 9150422824656682041388) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 103366643826842) (lf 5903624713299868942348) (lf 103366643826842) (lf 103366643826842)) (node (lf 909411) (lf 7674692299359418548256) (lf 909411) (lf 909411)) (lf 3391851)) (node (node (lf 99517413499043) (lf 1035923578652721198) (lf 99517413499043) (lf 99517413499043)) (node (lf 98530627489893313900199942) (lf 8117540246923703418892) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 141303419314385) (lf 1153022671488221232) (lf 141303419314385) (lf 141303419314385)) (lf 918828890909671468))) (node (node (node (lf 1384593) (lf 1080990363332509798) (lf 1384593) (lf 1384593)) (node (lf 34637904994343) (lf 9150620990736868098106) (lf 34637904994343) (lf 34637904994343)) (node (lf 53331750395977) (lf 1153009475469443092) (lf 53331750395977) (lf 53331750395977)) (lf 3227907)) (node (node (lf 1204243) (lf 112158642372636) (lf 1204243) (lf 1204243)) (node (lf 99517816152213) (lf 126452293746774) (lf 99517816152213) (lf 99517816152213)) (node (lf 15906709701) (lf 1153009475872096282) (lf 15906709701) (lf 15906709701)) (lf 3227961)) (node (node (lf 51129237069837) (lf 1135001672419557420) (lf 51129237069837) (lf 51129237069837)) (node (lf 12685107373) (lf 5903651734897633214476) (lf 12685107373) (lf 12685107373)) (node (lf 7584194605) (lf 7969930276531855818784) (lf 7584194605) (lf 7584194605)) (lf 3449251)) (node (node (lf 8486285992611741450374) (lf 8855274923874838855732) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047094345) (lf 1153003977508569102) (lf 7047094345) (lf 7047094345)) (node (lf 974899) (lf 8560226095687728234544) (lf 974899) (lf 974899)) (lf 1080959577006932014)))) (node (node (node (node (lf 548875) (lf 102263507566650) (lf 548875) (lf 548875)) (node (lf 15637881001) (lf 1116991671688151092) (lf 15637881001) (lf 15637881001)) (node (lf 13758980235) (lf 7674638246268285353998) (lf 13758980235) (lf 13758980235)) (node (lf 2039929) (lf 936852081955291196) (lf 2039929) (lf 2039929))) (node (node (lf 1155085) (lf 94563771711516) (lf 1155085) (lf 1155085)) (node (lf 62125695688749) (lf 112158642454604) (lf 62125695688749) (lf 62125695688749)) (node (lf 14765719700) (lf 1153024868632461332) (lf 14765719700) (lf 14765719700)) (lf 3260687)) (node (node (lf 1253527) (lf 1117019159478976540) (lf 1253527) (lf 1253527)) (node (lf 1515577) (lf 1135033558391292006) (lf 1515577) (lf 1515577)) (node (lf 1108016365720617126) (lf 1153035864151556122) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3375437)) (node (node (lf 1269911) (lf 9297969756748374245422) (lf 1269911) (lf 1269911)) (node (lf 17248493745) (lf 1153009474932572172) (lf 17248493745) (lf 17248493745)) (node (lf 7449927759) (lf 8560118002699601379364) (lf 7449927759) (lf 7449927759)) (lf 94560953008135))) (node (node (node (lf 1155205) (lf 112158642372615) (lf 1155205) (lf 1155205)) (node (lf 6862972516324592599178) (lf 1135006070600597556) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 100344827939109294114897932) (lf 8117504219226196017166) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1153058409375531192) (lf 1044943972181000254) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 9961448974183116652550) (lf 1135002771930857500) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 132503030833297) (lf 126450683002958) (lf 132503030833297) (lf 132503030833297)) (node (lf 12691900407449987383320) (lf 7969714098252183502870) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3244315)) (node (node (lf 12416393365) (lf 7527082324569524437036) (lf 12416393365) (lf 12416393365)) (node (lf 12416622761) (lf 140751447810128) (lf 12416622761) (lf 12416622761)) (node (lf 136904835915945) (lf 792721499508572192) (lf 136904835915945) (lf 136904835915945)) (lf 3408225)) (node (node (lf 11476967587) (lf 95663954706478) (lf 11476967587) (lf 11476967587)) (node (lf 1459205866317692932) (lf 8117414146134136815628) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 141303419363561) (lf 1153022670817132582) (lf 141303419363561) (lf 141303419363561)) (lf 126452897726492))) (node (node (node (lf 598041) (lf 138546787303429) (lf 598041) (lf 598041)) (node (lf 130304007577741) (lf 102261024538682) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535523139655) (lf 8559982885914686996500) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104060407996) (lf 8117540284307098763344) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 5436219409) (lf 1035930175722176540) (lf 5436219409) (lf 5436219409)) (node (lf 12550824099) (lf 131949851967566) (lf 12550824099) (lf 12550824099)) (node (lf 16980353229) (lf 1153040261929697302) (lf 16980353229) (lf 16980353229)) (lf 3359023)) (node (node (lf 1269899) (lf 918828888426643500) (lf 1269899) (lf 1269899)) (node (lf 1548349) (lf 6936642381429482881036) (lf 1548349) (lf 1548349)) (node (lf 614443) (lf 882793492458749984) (lf 614443) (lf 614443)) (lf 3375473)) (node (node (lf 12148088997) (lf 95665968119854) (lf 12148088997) (lf 12148088997)) (node (lf 1035937878814244998) (lf 5903624714399380570126) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9445818464107210014928) (lf 1153024870511509552) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 1080958477495304236))) (node (node (node (lf 1646761) (lf 1135039056553410672) (lf 1646761) (lf 1646761)) (node (lf 34637770711055) (lf 9298239979323086733370) (lf 34637770711055) (lf 34637770711055)) (node (lf 101553901283135817486237712) (lf 7674584206371291693076) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3383707)) (node (node (lf 10134659219) (lf 131948912164892) (lf 10134659219) (lf 10134659219)) (node (lf 846777897163571364) (lf 1135043453861691478) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 15570862244) (lf 7969786158045244817434) (lf 15570862244) (lf 15570862244)) (lf 3391803)) (node (node (lf 51129505521685) (lf 1135001672419639340) (lf 51129505521685) (lf 51129505521685)) (node (lf 16980091061) (lf 6936669403027247153164) (lf 16980091061) (lf 16980091061)) (node (lf 1974509) (lf 8117540257918819696672) (lf 1974509) (lf 1974509)) (lf 3219847)) (node (node (lf 3825541159) (lf 918833285265195060) (lf 3825541159) (lf 3825541159)) (node (lf 14564270279) (lf 7969687072256372719630) (lf 14564270279) (lf 14564270279)) (node (lf 111830139851395718072385586) (lf 1153042462697816112) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 95666438127662)))) (node (node (node (node (lf 1138823) (lf 1116994970222804999) (lf 1138823) (lf 1138823)) (node (lf 3959791659) (lf 1116991671688233012) (lf 3959791659) (lf 3959791659)) (node (lf 42336231399437) (lf 7674674275065304383502) (lf 42336231399437) (lf 42336231399437)) (node (lf 13872496543863466033208) (lf 1153029269363392572) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 80999653353768227677749252) (lf 1116987273641295900) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11216124826914795126800) (lf 1135019264605683788) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48934106488855) (lf 140747420975124) (lf 48934106488855) (lf 48934106488855)) (lf 3195157)) (node (node (lf 2214797335) (lf 1135039055815114780) (lf 2214797335) (lf 2214797335)) (node (lf 1405189058262892584) (lf 1135043453995942008) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 62129454243881) (lf 1153049058291286042) (lf 62129454243881) (lf 62129454243881)) (lf 3359055)) (node (node (lf 1318945) (lf 837765194645454894) (lf 1318945) (lf 1318945)) (node (lf 140750106329264) (lf 6936768482219049484300) (lf 140750106329264) (lf 140750106329264)) (node (lf 7449731119) (lf 1153024869706203172) (lf 7449731119) (lf 7449731119)) (lf 98965106622492))) (node (node (node (lf 122887) (lf 131948912164871) (lf 122887) (lf 122887)) (node (lf 26941055082509) (lf 8486421110491804434490) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301381) (lf 6789077440436839301140) (lf 121510062301381) (lf 121510062301381)) (node (lf 2072701) (lf 140751447654462) (lf 2072701) (lf 2072701))) (node (node (lf 11745222795) (lf 98961281417244) (lf 11745222795) (lf 11745222795)) (node (lf 1466419) (lf 8456421454) (lf 1466419) (lf 1466419)) (node (lf 1810635) (lf 7969786155846221561878) (lf 1810635) (lf 1810635)) (lf 3244321)) (node (node (lf 14564139161) (lf 8855247897879028072492) (lf 14564139161) (lf 14564139161)) (node (lf 1531963) (lf 6493893502061884063756) (lf 1531963) (lf 1531963)) (node (lf 16712016073) (lf 1153018272367902752) (lf 16712016073) (lf 16712016073)) (lf 3359079)) (node (node (lf 801734203301724323) (lf 1135002771931119662) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 13758963909) (lf 990868890009976844) (lf 13758963909) (lf 13758963909)) (node (lf 141303419363505) (lf 6936804530807277813808) (lf 141303419363505) (lf 141303419363505)) (lf 136348502523932))) (node (node (node (lf 1253511) (lf 9060728918) (lf 1253511) (lf 1253511)) (node (lf 6936768500368374268044) (lf 1135009369000951866) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12322920481182758551566) (lf 6789122476433113088020) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1720444884832075838) (lf 1153042464845299792) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 14026940559) (lf 102263037575196) (lf 14026940559) (lf 14026940559)) (node (lf 33538930286613) (lf 126450683084886) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332555735073) (lf 6493974574551758274586) (lf 53332555735073) (lf 53332555735073)) (lf 3260721)) (node (node (lf 18143888236565) (lf 94563771990060) (lf 18143888236565) (lf 18143888236565)) (node (lf 33539064438813) (lf 7674512144379207122956) (lf 33539064438813) (lf 33539064438813)) (node (lf 1941675) (lf 990879885126254624) (lf 1941675) (lf 1941675)) (lf 3482023)) (node (node (lf 10846892702916925472774) (lf 9298276001523035996206) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 4899528773) (lf 666610814337318926) (lf 4899528773) (lf 4899528773)) (node (lf 9445818464106941382832) (lf 8560172052492199690288) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 837765197128482862))) (node (node (node (lf 1812045835) (lf 136348368355448) (lf 1812045835) (lf 1812045835)) (node (lf 97318524510351) (lf 1135009369135480890) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912656949392) (lf 8117360107336654782484) (lf 114912656949392) (lf 114912656949392)) (lf 3260681)) (node (node (lf 1220629) (lf 6443155484) (lf 1220629) (lf 1220629)) (node (lf 12416606375) (lf 1117019159478976608) (lf 12416606375) (lf 12416606375)) (node (lf 57731273252903) (lf 7674674281662374150170) (lf 57731273252903) (lf 57731273252903)) (lf 3211583)) (node (node (lf 33537050976269) (lf 9150666019036560490540) (lf 33537050976269) (lf 33537050976269)) (node (lf 69823216705583) (lf 8117261023746805940236) (lf 69823216705583) (lf 69823216705583)) (node (lf 2072813) (lf 1153042461624074272) (lf 2072813) (lf 2072813)) (lf 3441021)) (node (node (lf 7046766629) (lf 9150503893848021368884) (lf 7046766629) (lf 7046766629)) (node (lf 15638012101) (lf 720654009865863182) (lf 15638012101) (lf 15638012101)) (node (lf 8121131061) (lf 8560136028093227171896) (lf 8121131061) (lf 8121131061)) (lf 98961818288133)))) (node (node (node (node (lf 1597579) (lf 112159112216652) (lf 1597579) (lf 1597579)) (node (lf 11745468587) (lf 9150620987438333214772) (lf 11745468587) (lf 11745468587)) (node (lf 51132727140365) (lf 8117414147233648443406) (lf 51132727140365) (lf 51132727140365)) (node (lf 136905775325369) (lf 7969930291925018607676) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 95117487743115) (lf 837765192095219740) (lf 95117487743115) (lf 95117487743115)) (node (lf 132503030849709) (lf 9298194953222417596492) (lf 132503030849709) (lf 132503030849709)) (node (lf 1777753) (lf 1153035863748902932) (lf 1777753) (lf 1777753)) (lf 3162391)) (node (node (lf 3825410069) (lf 138546921832476) (lf 3825410069) (lf 3825410069)) (node (lf 1515701) (lf 936836690067718176) (lf 1515701) (lf 1515701)) (node (lf 13282196222757367775272) (lf 7231862355198526914592) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3490127)) (node (node (lf 10625756950164750401552) (lf 837765196658720814) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1153024871049330848) (lf 1153018271025725452) (lf 1153024871049330848) (lf 1153024871049330848)) (node (lf 131957436235950) (lf 1153035864822644772) (lf 131957436235950) (lf 131957436235950)) (lf 5234720775))) (node (node (node (lf 1171591) (lf 8926511182) (lf 1171591) (lf 1171591)) (node (lf 90673421238059478307651596) (lf 918836587021303866) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121509793800333) (lf 6125012668180596998164) (lf 121509793800333) (lf 121509793800333)) (node (lf 14020088513050138345532) (lf 7969885260326791331908) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 2214731791) (lf 1080962874132037660) (lf 2214731791) (lf 2214731791)) (node (lf 3959840787) (lf 138546787385422) (lf 3959840787) (lf 3959840787)) (node (lf 14765605018) (lf 7674692293861860409366) (lf 14765605018) (lf 14765605018)) (lf 3260709)) (node (node (lf 10404224881745549475850) (lf 7527109346167288709164) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 94905178124558541550600218) (lf 8117206980551277395980) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9150666052579047833768) (lf 8117396142730743578656) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3228009)) (node (node (lf 10773096719422698307588) (lf 1080959575597432878) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 47834058006599) (lf 8117459182130410602508) (lf 47834058006599) (lf 47834058006599)) (node (lf 132507057856689) (lf 7674674293757002055728) (lf 132507057856689) (lf 132507057856689)) (lf 8455946245))) (node (node (node (lf 1253509) (lf 8456503301) (lf 1253509) (lf 1253509)) (node (lf 8707709974640019669132) (lf 1116994970223116346) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750412365) (lf 7674566191972782178324) (lf 53331750412365) (lf 53331750412365)) (lf 17249018097)) (node (node (lf 11879587985) (lf 1035940071326973980) (lf 11879587985) (lf 11879587985)) (node (lf 93091568025198314593337364) (lf 8456503382) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1585320401323032608) (lf 7674566195271317061658) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3473717)) (node (node (lf 15944730714125) (lf 1135001672419491884) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570810925) (lf 1153002877862707212) (lf 68723570810925) (lf 68723570810925)) (node (lf 130857723052202) (lf 7969876233336327274528) (lf 130857723052202) (lf 130857723052202)) (lf 3252619)) (node (node (lf 11745419427) (lf 837768491972378676) (lf 11745419427) (lf 11745419427)) (node (lf 5436416069) (lf 6051207674188580175886) (lf 5436416069) (lf 5436416069)) (node (lf 958547) (lf 8560181059691454447664) (lf 958547) (lf 958547)) (lf 95666437799982))) (node (node (node (lf 10403029131) (lf 138547391611004) (lf 10403029131) (lf 10403029131)) (node (lf 96218744414351) (lf 1080976068271784012) (lf 96218744414351) (lf 96218744414351)) (node (lf 5839151171) (lf 7969822183543728963604) (lf 5839151171) (lf 5839151171)) (lf 3195149)) (node (node (lf 10182836931263069331460) (lf 138546787303452) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 16577405079) (lf 1135039055815114848) (lf 16577405079) (lf 16577405079)) (node (lf 131407277777063) (lf 7674692296060883664922) (lf 131407277777063) (lf 131407277777063)) (lf 3547567)) (node (node (lf 85837127663781805736280076) (lf 1116987274044571692) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 174830805049390) (lf 6493974566855176880140) (lf 174830805049390) (lf 174830805049390)) (node (lf 16980484269) (lf 6789194542823244169252) (lf 16980484269) (lf 16980484269)) (lf 3359103)) (node (node (lf 11342766245) (lf 98962489589812) (lf 11342766245) (lf 11342766245)) (node (lf 8560262142083443769540) (lf 1153009475066789902) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8121147495) (lf 7674737348549831868472) (lf 8121147495) (lf 8121147495)) (lf 1080962875541815348))))) (node (node (node (node (node (lf 548871) (lf 98964973010996) (lf 548871) (lf 548871)) (node (lf 15637749925) (lf 98964502855732) (lf 15637749925) (lf 15637749925)) (node (lf 12175202411205714526218) (lf 7969741115451901263886) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16712130791) (lf 1153040264211398712) (lf 16712130791) (lf 16712130791))) (node (node (lf 11476885643) (lf 837764092583575580) (lf 11476885643) (lf 11476885643)) (node (lf 1071952929991475342) (lf 1080976068271849548) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14832672917) (lf 7674692292762348781588) (lf 14832672917) (lf 14832672917)) (lf 3162383)) (node (node (lf 1252013892092182534) (lf 138546787385372) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 135252279705750) (lf 9298240003512342544486) (lf 135252279705750) (lf 135252279705750)) (node (lf 1108016365787996326) (lf 140747823628314) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3260743)) (node (node (lf 1319063) (lf 810743596210094126) (lf 1319063) (lf 1319063)) (node (lf 17248526513) (lf 7969714092754625363980) (lf 17248526513) (lf 17248526513)) (node (lf 7584211023) (lf 7674674287159932289060) (lf 7584211023) (lf 7584211023)) (lf 3506559))) (node (node (node (lf 172037) (lf 1117004865827602439) (lf 172037) (lf 172037)) (node (lf 12550791339) (lf 1080962875072053300) (lf 12550791339) (lf 12550791339)) (node (lf 100344827885064449117683724) (lf 7969885230639977381902) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1153058410315186360) (lf 1153042463503122492) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 918828891447050372) (lf 1035923578652311580) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 132503030833321) (lf 1117004866230616140) (lf 132503030833321) (lf 132503030833321)) (node (lf 66526963769369) (lf 6789122477532624715798) (lf 66526963769369) (lf 66526963769369)) (lf 3326231)) (node (node (lf 10268893333) (lf 783720899605282860) (lf 10268893333) (lf 10268893333)) (node (lf 1515673) (lf 114355853721662) (lf 1515673) (lf 1515673)) (node (lf 136905372803303) (lf 7969741125347505913888) (lf 136905372803303) (lf 136905372803303)) (lf 3342681)) (node (node (lf 1335331) (lf 9298077843139431333934) (lf 1335331) (lf 1335331)) (node (lf 111063963566275) (lf 8117396131735627300876) (lf 111063963566275) (lf 111063963566275)) (node (lf 13577312605488510795824) (lf 828753595062485030) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 8926265372))) (node (node (node (lf 335877) (lf 126452763508822) (lf 335877) (lf 335877)) (node (lf 103915728511141) (lf 1116994970222968890) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854109071898132620) (lf 7674539170375017906196) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140754468831452) (lf 1153042464039993412) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 5435957261) (lf 102259816349724) (lf 5435957261) (lf 5435957261)) (node (lf 1532083) (lf 126452293746766) (lf 1532083) (lf 1532083)) (node (lf 68725718491165) (lf 7969885235038023893014) (lf 68725718491165) (lf 68725718491165)) (lf 3457325)) (node (node (lf 12550627475) (lf 9297996777246626889772) (lf 12550627475) (lf 12550627475)) (node (lf 103366643761306) (lf 6124985642184786214924) (lf 103366643761306) (lf 103366643761306)) (node (lf 909387) (lf 7969840204539308245024) (lf 909387) (lf 909387)) (lf 3457387)) (node (node (lf 11611185315) (lf 1080959575597514798) (lf 11611185315) (lf 11611185315)) (node (lf 98531217785703672605851654) (lf 1153040261258608652) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 141303419314353) (lf 846773491130138672) (lf 141303419314353) (lf 141303419314353)) (lf 94566926172204))) (node (node (node (lf 1646737) (lf 1135033558861054054) (lf 1646737) (lf 1646737)) (node (lf 26941189316623) (lf 9298194943326812946490) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192781) (lf 6493992585651732906004) (lf 62128917192781) (lf 62128917192781)) (lf 3416479)) (node (node (lf 1543675923) (lf 5772001308) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447573) (lf 1117024657037197398) (lf 103916265447573) (lf 103916265447573)) (node (lf 15637979301) (lf 747682204699901978) (lf 15637979301) (lf 15637979301)) (lf 3277113)) (node (node (lf 51131384569883) (lf 94566456410156) (lf 51131384569883) (lf 51131384569883)) (node (lf 16980091067) (lf 6125012663782550487052) (lf 16980091067) (lf 16980091067)) (node (lf 8389501005) (lf 8117504229121800667168) (lf 8389501005) (lf 8389501005)) (lf 3473785)) (node (node (lf 1384489) (lf 9150422829054728552500) (lf 1384489) (lf 1384489)) (node (lf 7047159881) (lf 5903651735997144842254) (lf 7047159881) (lf 7047159881)) (node (lf 811091) (lf 1153035865627951152) (lf 811091) (lf 811091)) (lf 1116988373152940039)))) (node (node (node (node (lf 286739) (lf 102263641866298) (lf 286739) (lf 286739)) (node (lf 8560118009301034123428) (lf 1135006070466068532) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1663171) (lf 1153018271159943182) (lf 1663171) (lf 1663171)) (node (lf 66527500640313) (lf 990895278289043516) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 42334217674763) (lf 94564442800156) (lf 42334217674763) (lf 42334217674763)) (node (lf 62125695672361) (lf 1035940071327137868) (lf 62125695672361) (lf 62125695672361)) (node (lf 14497120404) (lf 936830091722735636) (lf 14497120404) (lf 14497120404)) (lf 3293455)) (node (node (lf 1237139) (lf 1135033558256893980) (lf 1237139) (lf 1237139)) (node (lf 66524279119913) (lf 9298276037806919712880) (lf 66524279119913) (lf 66524279119913)) (node (lf 1908841) (lf 8117540254620284813338) (lf 1908841) (lf 1908841)) (lf 3391821)) (node (node (lf 1269903) (lf 810743598894448686) (lf 1269903) (lf 1269903)) (node (lf 17248493729) (lf 7231862344203410636812) (lf 17248493729) (lf 17248493729)) (node (lf 7449927727) (lf 846766894060372004) (lf 7449927727) (lf 7449927727)) (lf 95666437472284))) (node (node (node (lf 1220741) (lf 126450682937351) (lf 1220741) (lf 1220741)) (node (lf 1417261) (lf 918836583800078394) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 1153035863346249742) (lf 114912724082829) (lf 114912724082829)) (node (lf 1024123) (lf 140750776483902) (lf 1024123) (lf 1024123))) (node (node (lf 9961593089371192508422) (lf 95665967710236) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16174686377) (lf 131948912230478) (lf 16174686377) (lf 16174686377)) (node (lf 16711885001) (lf 8117288050842128351254) (lf 16711885001) (lf 16711885001)) (lf 3490077)) (node (node (lf 14563877013) (lf 810742496161595436) (lf 14563877013) (lf 14563877013)) (node (lf 16711622837) (lf 5460875833932270125068) (lf 16711622837) (lf 16711622837)) (node (lf 16712081641) (lf 7674638256163890004000) (lf 16712081641) (lf 16712081641)) (lf 3473761)) (node (node (lf 12013838499) (lf 1035923578652573742) (lf 12013838499) (lf 12013838499)) (node (lf 13758931139) (lf 1153024868095590412) (lf 13758931139) (lf 13758931139)) (node (lf 132507192074449) (lf 8117414160427787976742) (lf 132507192074449) (lf 132507192074449)) (lf 131950455947292))) (node (node (node (lf 598057) (lf 138547391594582) (lf 598057) (lf 598057)) (node (lf 103915460010125) (lf 1035930175722405946) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535523139599) (lf 1153006176934510612) (lf 44535523139599) (lf 44535523139599)) (node (lf 1720444884832141422) (lf 8560262142076933308496) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 9731956877) (lf 1080966172666970140) (lf 9731956877) (lf 9731956877)) (node (lf 12550824083) (lf 1135043453861691470) (lf 12550824083) (lf 12550824083)) (node (lf 16980353229) (lf 1153042460952985622) (lf 16980353229) (lf 16980353229)) (lf 3457327)) (node (node (lf 1532059) (lf 8855355984270085161004) (lf 1532059) (lf 1532059)) (node (lf 33539064504365) (lf 666609714825691148) (lf 33539064504365) (lf 33539064504365)) (node (lf 109412288176133264657432618) (lf 891800691847708704) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3408241)) (node (node (lf 12148121765) (lf 9298194936729743179822) (lf 12148121765) (lf 12148121765)) (node (lf 126457260597382) (lf 6051198666989325418510) (lf 126457260597382) (lf 126457260597382)) (node (lf 9445818464107210014896) (lf 140749300023344) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 1116987274514333740))) (node (node (node (lf 7379454317793767374980) (lf 131950321844336) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 91277957943850287122169894) (lf 1080966173606936634) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 132505178579145) (lf 747678906165018644) (lf 132505178579145) (lf 132505178579145)) (lf 3178761)) (node (node (lf 10403094675) (lf 136347495546908) (lf 10403094675) (lf 10403094675)) (node (lf 846777897163571348) (lf 136347898544214) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 15839297700) (lf 8117360110635189665818) (lf 15839297700) (lf 15839297700)) (lf 3440955)) (node (node (lf 33537319477261) (lf 94566456492076) (lf 33537319477261) (lf 33537319477261)) (node (lf 16980091053) (lf 693631312589963276) (lf 16980091053) (lf 16980091053)) (node (lf 16980517101) (lf 8560262115688654241824) (lf 16980517101) (lf 16980517101)) (lf 3375485)) (node (node (lf 7046766631) (lf 918833285802065972) (lf 7046766631) (lf 7046766631)) (node (lf 15638012103) (lf 6125039686479826386958) (lf 15638012103) (lf 15638012103)) (node (lf 2023603) (lf 1153049059767681072) (lf 2023603) (lf 2023603)) (lf 918833288956182580)))) (node (node (node (node (lf 1335431) (lf 1135009369605242938) (lf 1335431) (lf 1335431)) (node (lf 3959808043) (lf 1135006070466150452) (lf 3959808043) (lf 3959808043)) (node (lf 51132458688525) (lf 7969822180245194080270) (lf 51132458688525) (lf 51132458688525)) (node (lf 141303956300009) (lf 7674737350748855124028) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 81000833945388945089052676) (lf 1135001672419213340) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11216124826914795094032) (lf 112158642536524) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12618104419557713788998) (lf 1153029266679037972) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3227925)) (node (node (lf 3825410071) (lf 131949851967516) (lf 3825410071) (lf 3825410071)) (node (lf 11511308765289616048152) (lf 936825694951440396) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66528037642313) (lf 6493992592248802672672) (lf 66528037642313) (lf 66528037642313)) (lf 3408207)) (node (node (lf 53328528777241) (lf 8486340039101441851438) (lf 53328528777241) (lf 53328528777241)) (node (lf 140750106329248) (lf 7674638245168773726220) (lf 140750106329248) (lf 140750106329248)) (node (lf 16175194343) (lf 140748494716964) (lf 16175194343) (lf 16175194343)) (lf 102263641554972))) (node (node (node (lf 188423) (lf 136348502523982) (lf 188423) (lf 188423)) (node (lf 33538393350157) (lf 8855355991966666555450) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912724033677) (lf 8117243013746342936596) (lf 114912724033677) (lf 114912724033677)) (node (lf 14020088513050675347548) (lf 990910671452045374) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 783705509597364358) (lf 98961818288156) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3959857203) (lf 126450683084878) (lf 3959857203) (lf 3959857203)) (node (lf 1810587) (lf 1153018271696814102) (lf 1810587) (lf 1810587)) (lf 3277089)) (node (node (lf 1269787) (lf 9150395803058917769260) (lf 1269787) (lf 1269787)) (node (lf 34638710399003) (lf 639588117061419020) (lf 34638710399003) (lf 34638710399003)) (node (lf 16712016041) (lf 828750296527601696) (lf 16712016041) (lf 16712016041)) (lf 3408231)) (node (node (lf 1351717) (lf 95665967972398) (lf 1351717) (lf 1351717)) (node (lf 1646789) (lf 140746884104204) (lf 1646789) (lf 1646789)) (node (lf 132507191877809) (lf 828759092620623920) (lf 132507191877809) (lf 132507191877809)) (lf 138546786828293))) (node (node (node (lf 1384583) (lf 131950321729632) (lf 1384583) (lf 1384583)) (node (lf 8707709976289488486564) (lf 102263037804602) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12322920481182758518798) (lf 6936696429023057936404) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 141304224751857) (lf 8560280160873489334360) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 10805715085) (lf 112155421147164) (lf 10805715085) (lf 10805715085)) (node (lf 31339638464533) (lf 131948912312406) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287299617) (lf 6789122479731647971354) (lf 53332287299617) (lf 53332287299617)) (lf 3309873)) (node (node (lf 18143888236557) (lf 94564443078700) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723570860077) (lf 7969660049559096819724) (lf 68723570860077) (lf 68723570860077)) (node (lf 1958091) (lf 1044923081460006944) (lf 1958091) (lf 1958091)) (lf 3506545)) (node (node (lf 10847144907794660253702) (lf 1116988373556199470) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5436416071) (lf 7969660050658608447502) (lf 5436416071) (lf 5436416071)) (node (lf 9445818463007429755056) (lf 1153029268558086192) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 837765197262700590))) (node (node (node (lf 5033271307) (lf 136347898544135) (lf 5033271307) (lf 5033271307)) (node (lf 97318524477583) (lf 112155958034508) (lf 97318524477583) (lf 97318524477583)) (node (lf 131955422757008) (lf 1153018271562596372) (lf 131955422757008) (lf 131955422757008)) (lf 3293449)) (node (node (lf 83417800140907063963435012) (lf 126450683002908) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12416606359) (lf 1135033558256894048) (lf 12416606359) (lf 12416606359)) (node (lf 108203214782563847118798918) (lf 7969822186842263846938) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3244351)) (node (node (lf 51129237020685) (lf 9298239971626505338924) (lf 51129237020685) (lf 51129237020685)) (node (lf 174826577149998) (lf 8559982881516640485388) (lf 174826577149998) (lf 174826577149998)) (node (lf 1941709) (lf 6789149506826970382372) (lf 1941709) (lf 1941709)) (lf 3473789)) (node (node (lf 3825606697) (lf 9298077846437966217268) (lf 3825606697) (lf 3825606697)) (node (lf 14564335817) (lf 7674566188674247294990) (lf 14564335817) (lf 14564335817)) (node (lf 8389566517) (lf 1153024871048380472) (lf 8389566517) (lf 8389566517)) (lf 98964972683316)))) (node (node (node (node (lf 1335443) (lf 112159246434380) (lf 1335443) (lf 1335443)) (node (lf 11611234467) (lf 9298194940028278063156) (lf 11611234467) (lf 11611234467)) (node (lf 51132458639373) (lf 1153024868229808142) (lf 51132458639373) (lf 51132458639373)) (node (lf 141303956185305) (lf 8117504244514963456060) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 112711552835723) (lf 918829986595848220) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879702697) (lf 9150666036628746534988) (lf 11879702697) (lf 11879702697)) (node (lf 53332287348809) (lf 1153042460818767892) (lf 53332287348809) (lf 53332287348809)) (lf 3211543)) (node (node (lf 5972893717) (lf 6641611587432091074604) (lf 5972893717) (lf 5972893717)) (node (lf 12416622761) (lf 936838889090973732) (lf 12416622761) (lf 12416622761)) (node (lf 16175145191) (lf 7674584212968361459744) (lf 16175145191) (lf 16175145191)) (lf 3244369)) (node (node (lf 1297089471455625232) (lf 918829986730311726) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1597507) (lf 6936804511016068513804) (lf 1597507) (lf 1597507)) (node (lf 1974385) (lf 1153049058962374692) (lf 1974385) (lf 1974385)) (lf 9060335644))) (node (node (node (lf 1237127) (lf 8456355847) (lf 1237127) (lf 1237127)) (node (lf 90673421238057828838834188) (lf 102260353384506) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306960629901) (lf 6493947549655459119124) (lf 130306960629901) (lf 130306960629901)) (node (lf 114852565098911132447113276) (lf 7969930296323065118788) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 3288473615) (lf 1116991671687872540) (lf 3288473615) (lf 3288473615)) (node (lf 1482931) (lf 8456503374) (lf 1482931) (lf 1482931)) (node (lf 1810525) (lf 8117414151631694954518) (lf 1810525) (lf 1810525)) (lf 3309861)) (node (node (lf 1270030489893355530) (lf 837764095133827116) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 94905178115550791936065562) (lf 1152999579327774732) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 909421) (lf 1153022670414479392) (lf 909421) (lf 909421)) (lf 3309929)) (node (node (lf 10773132748219717271556) (lf 1116988373153267758) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 56630151028807) (lf 7969930265536739541004) (lf 56630151028807) (lf 56630151028807)) (node (lf 141303419347153) (lf 7969822198936891752496) (lf 141303419347153) (lf 141303419347153)) (lf 8455946247))) (node (node (node (lf 1384581) (lf 8926511200) (lf 1384581) (lf 1384581)) (node (lf 8707709976289488437388) (lf 1135009369001033786) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62127843434573) (lf 7969714097152671875092) (lf 62127843434573) (lf 62127843434573)) (lf 141304157634800)) (node (node (lf 14027071633) (lf 1080976068271767580) (lf 14027071633) (lf 14027071633)) (node (lf 93091568025196665124454420) (lf 1080990361923141718) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1585320401054597152) (lf 7969714100451206758426) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3522869)) (node (node (lf 33537051025429) (lf 94566456344620) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570810909) (lf 5903633720499123699724) (lf 68723570810909) (lf 68723570810909)) (node (lf 1941613) (lf 1153029267484344352) (lf 1941613) (lf 1941613)) (lf 3375481)) (node (node (lf 127005338427555) (lf 837768492509249588) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973286981) (lf 6936651389728249266190) (lf 5973286981) (lf 5973286981)) (node (lf 958515) (lf 1153030368069730352) (lf 958515) (lf 958515)) (lf 95666572017710))) (node (node (node (lf 11476770955) (lf 138546921832455) (lf 11476770955) (lf 11476770955)) (node (lf 792729753094504590) (lf 1117004865827618892) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 5839151123) (lf 8117396136133673811988) (lf 5839151123) (lf 5839151123)) (lf 3244301)) (node (node (lf 12147925139) (lf 8456421404) (lf 12147925139) (lf 12147925139)) (node (lf 12013854871) (lf 131949851967584) (lf 12013854871) (lf 12013854871)) (node (lf 135805324288199) (lf 8117414153830718210074) (lf 135805324288199) (lf 135805324288199)) (lf 3195205)) (node (node (lf 85837127663781805736230924) (lf 1135001672554086444) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685090993) (lf 6789122472035066576908) (lf 12685090993) (lf 12685090993)) (node (lf 15906480301) (lf 8117360116132747804708) (lf 15906480301) (lf 15906480301)) (lf 3383707)) (node (node (lf 11879653543) (lf 1035926877187457076) (lf 11879653543) (lf 11879653543)) (node (lf 1663051) (lf 1153011674090078222) (lf 1663051) (lf 1663051)) (node (lf 8121147479) (lf 8117504242315940200504) (lf 8121147479) (lf 8121147479)) (lf 1116991672560844852))))))
set_option maxRecDepth 524288 in
private def p25943 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d3635886878ed61a1a7a5c75d0d693d2619486289e8f1db433e4f4581ba01ba7a1c4b10c511c7e339875d0e3d3d0601a802500e602ec05681bf0d161aee3ae86ba9e7f03540374f3d826a01ba157c2b1055e01ba799c29d13cf1664141477d822e049424c47458996191a390c7650e41113e3a2844f13cd1d163be85751451153e2c3845f0a9e1d14229471d8e661c7277fc135041203840374ee38dfa1bca39dc7550e751df63be877f0ede3b8c2bb8eff13e91df6515877d1e663bdc50646518efa1bac2f2c6310ca2179419c4f338b22280a794c6ed0edd3c9e2d28f1385120a02771c6330abe18f41ab8579126d3b5e3878a1d8ee61cb2227c44f14551c563bf87148cdb1384771444f9dae15447998a291e26262c11388bf0cda0d8449b829b0ae60a042278a228cdb3c4c4c58f3314523ca476b855f0aa2089c318863d0ede19b43be82c706863cec50e81e30c163c9c1404f3b8c02162c3274f299e663ca276bced71e26262c79cc2271df53cde1e184f69e2b0ee42744ed79e6e0d347998a291e26262c1138631142a3c5425d855d0b02166c50e86011e1a3b5a79bcf131cf2262a79ac2cd09120ebc0114f339e26262c11383671d053b9e2b78ee69e63130c2b580931d553cbe1fa806e9df3102c26484bc86933cac1a484bd059a0b3c77c46a98ed61aa2796c6b70ceb19d40284f2b8ab612f2372c75d0dc93c4e7898e6f06ce3ca651488bf098a2852789c5931dc2088449b8a0d0c0618c40a78f131cd91d163a287730e2d1ba639486e89e4f0dfc1824f258b0a193a791c5990ba51d1e3a3854e8ccf199c3b84f2188be169a78fc66d0ede18e278ec227068d3c6e113855c9e330ee42204f119e221c8232ac6310ca93c5e115815306911cc62c8865488ef11dc38a466b8cd61cc278ac4c5117d3c4e1a6836714523c362b48f0d0c9d3c463b287829e1f18c4300858b0ca113ee27084fa9e1b3ba431e4f0b840207f42754f098ade0d9c7734f079cd6193a3a1c66d0e86153a782c63f1e07153c3b7877f0e851b2638987330d913c0615183989dcf196c324444f889e06ac3ff81fd03a20d94773844e9df3104420780229dcf06ac3ff81fd03a23b7e1108e82881310342048022889f074c5018edf042215541108227126e262c2278ea514511b360a78344889f0a342b28585089e1df4336874d0b4a143c275444f851a15942c286310c9e17642f08ee70c721dbc3b8866d0cce1b343a1874f04e2153c22785a69dbf3be476f4eff898e22fa77ecee50f053bee163834a9df315942c28631029e283477b877d0cda1dbc50a8347069a0d9c51488bf098a18f277bc6030c9d1c463aa87109deb159422f8401012610a2779c7710ee61d3a778ce650e993bbe2c28eed8c62194276dc2271db53bae2ba84ea9dd33b643be4ee786c222fa772c7650e7109be10b826e9cd339a42a74ee3878613ea131c5430a9a169c13184548c9f18c43274e7189d639c427742ff85fe17c2770c2c71db53b7e49b82c706ca0d0a76ec1251da13b6e0a7834a9db31dfc3b746cf8eaa1b3a76bc365126d3b563048ed3865218aa768c31900a21b9c33ac74b0ce93b3e16585f09d9b0e8c1e644fd808213f413c81e4814700b412580a282871db43594141828600240a04ecb8186066a764c0f10be13b1e16083429d8b0afc1834e61805e0afc16581029ac7182c7304bf9824204945fc4d619ac2358c1eb8d649d870f9c1f18d689ac30f641f18d609d8300bc096806e874b010c1d24ebf9a9e0f6c6ab43a5874a0f2a75ec1b104593aee72f83cf07d20fac2204eb981de040a75bc1f706253ad6077812d02053ace73180a51d6308742bf8eaf88161572756c3eb08f13aa62e2847a9d2f010c1f7806e9d1303bc17481029cc700b405146b98eda1ae2584c5750c910cce198833300dd2a661fc806e9437053c75049719cfa153421547498e26153c3358748921705240a680228ddb1dfc37546699612242c7448669029e298c09b8631096e3a5c3be87810cda199c3b786ed1cc62c1c2bd864d069a0dbc1b689711436085415b833e8cd32b042c8890b153211cc261845d0802063425b8e9719921df43c28adf0cda19a4395871b09b212542294ea79d22136223bc77f0e5511ce239806708ed3a267448ea70cda1df474b4e8989863a242058a989d4f18c47538a630ede398c5838e8f12e21c3475486310ede398c58384cb09793aae22e840108513aa61ff840b15322b042b5809308ba10a2747c57d06de39da731c4c506b218f431d8e630abe159c2fb8e8f12e13a9e3188ea112e23a5c3be866d0ede3a9458384c51cc53a961b38e6e9d47117426e4ea184420d941a34e7d8ad639f274fc63106ea164c10b86551d020cf274ec57d06de192274dc0ab03253a661a385550c993a5e3188adf1582180c2c8864e9d2b0fcc3124e93858e17c2748ce650e553a3e50d8a991d1b073c745c3b909dd3a2625f84bc9d0f102c25e4e858bee15a41ae86389d070b1c1a14e738676177c7394e818f0239fe3b986ec9cfb024c11f4e7b856e0ce273cc2c7044e0d0a73bc4cb0c9939d622e84d89ce70cf42a186389ce30fd429e4e6f829e39b616383449cd7153c3c08e698ee61d12733c5f30ace18e2732c77f0ef9398e2b4863d06c2242a730c59b03c6143272fc3a507a1397620083c308a5) (q (ReplayFast.packedGroup 6 0x18ea80bc6810d3112ae33a872509550da62be83690c913fc63048ff08617078c18550158ace18f2809ca4508ba28da170c1b705c140460db83a909dd3fe62fd8ff8a01f0afc177500d86a61d4a805c31d06c60e5a7a4c6091e9140261b28220a00f17f42f6500586da1922801c2c903c940062a1863e9fff087412d4ffd843a0a0a7fdc21d0ab9253e2b3894e86371b4c372831a9ff318dc77486529fdb17dc2b48fec9fef159c5484ff58ad218da7f9c29b07313eb62fb8fac9fe30cbc3144fef839e13aa4a7c569129d3fb61ae863e9fd708ac1a34fe9839e13ba7f3c2271f813f961af85f70c753f8e38286149fc3032c796cf2d03353f7e2f98f349fbb156c12d4fdb9fb628941a88a6c9fb70d7c1ac89e49fb33f641af835b12ed3f66512836112693f5e1d784889fab0b04177425184a215727e9c1cf1fa315e42774fcf842a0adc19f4fcd861a18527e5c491026639ce1f984b28e3f3be426481531ce50886110834288db0f940fd871f08d93f2633386369f8f08847e04fc580fe398a7e1c1c504ad3f061b18ec69f7f148478a4fbd9e221262396c72d0e563eee3338e650c6e14fc3274fb98a1e0eec2824fb7893a18427dacee90c713ece2cd8504835f06bc0e84fb187460f2a7d7c4c91ef63c541dc83fb096604bc2484f0589823cd422e8f050ef13ca631c8f2906753eb61af863e9f570eac37d80509f5315d43234fa78e0a143c3084fa5876613242444e958a6a3a521dac577076a13a27d1c57509d13e8625786289f3f199c3b04ed188023b427cec13509651b1636286709f3704b40814f999d92040a7cbc6711f1b1b1414b4f7f8d560eaa7bdc4c9077212227acc6630d113d3e0848f458d3a199278cc5771e313cde150829f00dd0d0615b83409e6b130478fc5670c6d3c562bb8f148ecb11743b24f0d8af6133c3234f058cd61362768c62f042e0d647824ebb83ee3b42759c2a9054a01ba14cc6710d8a0a62754c4a10c213a2610b83409ce70b3c79a454f8802153a131c59504c539763178f0c98a300b4759477f8c5e39ca3b9c6051e6d1db61fb8ea88ed7010c75d47658b1a39723b1c4e11f191d760b68f7e8eab05ac78f47538c6631423a5c0371e9d1d1e2708f588e8315cc7bd473f84123d1239ec3f708e91cd60968e88867b18cc19e40f7804e03da27bc4e109ed06f601481bc837f00a40df41bb805206ea1d5c02b07550eb601583ac8133009404c4095804a025204bc025012d026e012809a821300dc084410b806e042a083c037020d03ee01380fa815b00d405640af806a02ba058c0350161075601c81d481fb009c07e41c1805207020ebc03903ad03e601380f8878f00ec1e343c980760f221e2c03b0789194e318865289f3138427c470f8ee61c3a399c77f0e691c0e3a587028d7b1d2c35e46818e961a0236ac74b0da91a363a5868c8e0f1d2c38340138eba004a380c75d0e791bf63ae87008d871d7436146a18eba1a8234bc75d0d2d1b7e37e86de8d971bf436547138e661c4a357c7330d5d1ca63aa87468e4f1d543a947058eca1d8a36dc7650db51bee37d87048e171bec3a047098df61c9a37fc6fb0e111b5e394873e8d8b1ca436b46c18e521b1235fc7290d7d198e3b686628d571db437f46798eda1aaa330c76b0cc119de3b586c0880f1c2c20340518cf20142338c67700a119be33880508ccb19bc02840138cca004a331c66300251bce37986fd1f2b1e2477647318c621cc219cc63306710d063198340867718cc19d433f8c660cfa31bc62f0c6d18fe317863e8c7b18bc31e4e678c5e399a799c21d1e6513f60ff84fc814703640514ecd80863b327c9c5911ded3ad60178eb49d7300bc75c41e5808207921e8c04307a10f3602183cc8797010c1e543cf80860f3a72fc0431cbd029e01680a6814b00b40524103805e040a05bc03d016d02a601680a883a300c40e84e858c5e3a127aec56d1eb93db62b98f6c8cc319840094085810a15727c8cdef1bd6183c6e24f8f9a96388426b8e249f1b162c27c4f8b83c63dda7c4c52f0c493e1e200845d08a93e16300860315c536ce61082671b653a5674a84e89f0733c40ab8b9c99272ed464981691aa93e061f683f3074d3dfe0aa816916e90cae304853b0656189a62dcc5d179a114462d4f7d970631640bb8d5497cf2f9c598815d17993dbe37986fd1edd1bae31786ea943b0ca450e4f678c123d9a50ec37307291dc650e87709ef70aac12f46518c5e19427bcc11d1da118e631786389cf7149c39c46c78eaa1b1a669ccd518a605745be463b8c5e18ea628c2171cf52dee6698b7b02ba31427bbc5270c0e3d8a7bacc65171a05746724f738a4e3b662cb85ce8ca318e476c86508e371d5438d4f719e3e2e040ae8cd89e3f05540b48b6c8dd73c7c3754f6f8f123c3a7b6c02d00620a7410e82589ed70aac7b24f698ab2174a7adc02f00620afc7ad4f6786520c127b2c32907353d8e2cb85069ec300bc019848f0922127425f84d89ebf166415185ce8e730ca430486268e331ce43b287189ebb14bc2744f5b86520bc27acc58b09ed19ce3ae867300a11c7e38f80508e471c8c34ec76b0d393d160988f449eaf06747a5cf4b0d411a563b686949eab0d4c49f4f5392760d4c4a44f518d6a06827a7c0e702111d6e37286d28cfb066c0a1c1430cf917b63b2875b0bd9) (ReplayFast.packedGroup 6 0x121c179409d91360d343c8878f209a15e40e78fe9091a13ac1d883b7065e040407f85371e5e0bb475982c320be027401147598d961d62827c5770882112427480db0a6e14d40374983930605442b08f7b209d417e12f825b038a088c011504f9322227c81fc4c506b218f24c1c1510ac2054c81f86370bee3dec4c1503f8ac2054c81f834d098a226c7428edf110540fe31e8639098a17dc44d46178c2e17c20a8c49d0ac20544827905f207e17dc830863d098a416444d50658c120c8c76250618bee41941ac9060a0cb26047df83b91e2a15dc27786230a6e07240f2852ca07f158424e8151209e417c31b8639098a40fc83050639cca193a830c34d209a12bc2588ef90f221e3c44d8eb3065e06141c9505f932241644c1905d8bee0d4c31c50598c120702827cf350bb216148274151896212740a8905502a616144c389830c06413e8278e910c9d41560a78ef8a0a73bc43274153858240920a8c56105a217dc74286371e6a12fc262889f20a63be4248815302a200cc1d787911106008c1669008a0a73ae477c504f88ce130426c504d913a0d5c441503f86a6227280bc2b520493fee1dc84909fdf3be444f4ebf8af23fba6abcef10b452bce3348af29a9f11e429383ce9a9b186c2f84d4182ca4172692c0bd03351a4637f86909a37166c140444b97ea199207dc0e701f5110e2258553088532a62bc84ea800b001404b4bf58d3a041a3b6c025018e199235ec0e902aa03e235dc6ff0d4d1a161d586fb0d091a6e03484b28d2f018c25946838afe3fea340c133096516ee1ed86728a5b0afc81f44ff8c16166c0f185068747154c2ad8256861315f43264303885e10ec2ae40fd861217bc181404d892a0422005c00b1a5a013407084fe809b002c69683d3009a35341f083dd1aae35442e48478809b002c696904f006601346a883d707ca353c6ab820b1d2d0136019800b1a5a414c6a9904f07a6013407e820b0b9201bc01f803d19522fd42428c5901ce416423d40fd9d7e002c69683d30066413c021806f0406346c0ff8d250352082469b804d20a6354c2428c590a5a03f2026d0530902354a005c3a31a9e0f5c6a8800b17060f546a6843701b601348298d530eda3562296cc591aaa1a6c0b08cda87470e8c27fd0551aa10e8e0058b83009a413c01680db1d2e414c6a983d3079e14b4259400b8016013204dc0e701f1013675f8d5707c20e8c6a6400b8016346c0268d4f07aa026a0e0c2bf0be1026e2738d4c809b414c6a9904f07a612cc29083ce80973b242f882e50205002e8298d5307a616ec0058c590d0235341ea8d4f009601342418d5502f6350417185f1009f13fc1e7404da0a6354c8278eb90906336c0b28d5480971a046a685bb046a07040058c59009a080469281a920a6354c025804f0906355420f868301351a060058c5920a612146a9404d805e414c6a9904f1d2e353c1ea84851a99002e04690531aa603d40058f7d009a12046a6404d8016023407a904c801708d4340804d0096002c00790168d0308d4026804b009e1a0434c80f900124182340c04f0d0116ee11a808d20a6354c026804b009e355c1f08d4d090a120462c8f7d0b7619fc04a8009001603e434c86818d7a06f22ddc08d20a6354c1f08d4d090212147be8c59009a1a5c07c800920bd070611a81c11aae0f941f08d511a9a03545fa807320bd070611a86811a9a0f746a880d517ea418c62c86bb038114f601083cc838335341ee8d5107aa353c03281b720a6354c02783d3037a07040d482d71a4a34dc28086230a7a16ec27746bb80e6023402586bb0cfe0254826d04d1ef9418e3408d4d07ba354406a8bf500e60f546a782350096013c1e99063012a19fc35d81bd0352349428083cea0c701cc8298d53209e012c02784831aaa107c0b2809919b619fc75c86bb05a20702340c23520c600240398bf501aa354404690531aa601340258485090231647be8d5501f2107434c86810135418e11a905e85ef0bf417b85f0a0bf02348298d530096013c242848120be3df40079061812a1a0e0de86bf0d05417e04690531aa601340258485090231647be9017812a405c07c43a387460f4c1e5505387a60f646a783df20a503f616b80fc8d373df421b81bf80fa029207ec04d009e06fc07e86bf0d35417603980af012e416e7a38688a0b33164026804b082610dc5c18f7d00e603e480b8096a0af1324248504f80c60f4c82a8d5120ae35341f0904f1aad415e1e990551aa20ee40318474a0ab0f4c1eb83dd1a9e414e7d88d4ca0a30b2c011504f88f217146ac5033a0661a2a826c3dd1aa241342648472a09b0f4c1ee8d51209a018c2648474a09b0f4c1f083df07aa355c6a98d4f079e149c25946ad81d604fc08486a10d59412e09f867b8d5219ea2f2ce650dda1792824c633208a411e39486f10f0a1792822c5e10bd2410e77690419d020ce281fc60906093cbe0198f2ea07b1c14309503b81d6041a81cc0bf017a34ba81bc079015d40d606580c117e1374e1f183dd1ba540ce350810698d7009c015802918d51436305850ca06334cc6f484d71bc53b361f48ecca05f1c143c1502d9d221372815c361205315a431e50279dd218f215cc2b903720b7a812c6090be1408e06b80a8a0431a5434f501f8b263bb216ec6db05b9407622e8a86a03707d433a50198be6))) (q (ReplayFast.packedGroup 6 0x125407581089f63183c18c408581a602dc7d88084a24f07ec0928672a24b15cc2e846fd80561bf433980070755448e06c9106a2430004001813ea23f036c21c81be9a9f353c259511d84ce429288dc5510ab2095a35bc6d50d6d2a6606a80b68113082c54c40878112021c2ae50e981b643a288cc2c30045445e06a8474a0e741cc1d550338802108a779cef30b4d1a5e81b80eb20650a16033869684ff0a142ac827ea22b148427f51138aea1932888c7890ca9443e2fb905ea21b1974293862ca1fb43f4220510b86ae232a882c2c72209442618e8ec4a20f01f4731510586520c1a881c56120b944062f9905ea1ff088c04550fd8afe398c22150fb8b2e141287cc185097903e607380f88137044c04d46d78ada13aa18bc317213e041a28ec6d70a390b2e16580f2837b01cc0de4e8b8aee3a2a0dec0bb012d004600881bca1ef06a40ea50f586060292879c02b07ba19d2878c3a107aa0eaa877c3ed00dd42de03c90b6889700940658115006e112a876c61d1d9143ae1f583caa1d310dc05250e785ae42b212fc6a3020d095612a855504bd43961688312a1c740cc85250e182660dc2839d0730951437e83c81d0a1bb10dc23a50db818e106c04b50d980ea025a7abc1151eae042286bc20d00dd435608b81fb21a7041c18c909f8dd21a9207cc11301f2427a868c073017602ba867c52f0ada173a866c3ed0795432e03d80cf014943261fb84b28b7700ec2dd50c7883e025a862c0371e59430e1fb80df08e943061fb83caa17f00ec1d08faa8d7b046c35e50bd85ce3ad285dc07f0102157285cc26d015941be0fe906ea16f1144057509d804e427204cc0730836026285ac0cf1cc50dc601680d700dd09ee1b8830884eb09d413d855ca16707b418946718ce242c63748312a15f00a408c803707ce406a856c1f306250f461e783d100ce007405b50ab841a081427540f9a04203e2854c57108913ec60418275016d0fa61f48fb09533038454c50a780560f7c33a50a580f202b23aac755168605645a650a385aa047407b50a18226427e07381068377003c0dd509d8cea1a6407c4bf597ea066a84dc031005a097284cc0370531425633a860f2129425e0618075012942563738316802b005402980a4a12701ec05b472382121c8c2545091817619d283bc12720ed423e34380ac97eb2fd4358508d822a0422845c0c90531422605287958032040a36bc6d70ce11e4e3c9879500dd421e73f833a9edf0dd47b787528d8b1b14149508581b611d2841c3f90b9242060708478a0e316142fd8eec97cb00dc8388be4a0ff19c43748eb6a0fb15442aa8282a0f741bc83cc57909d141de0768102a0eb0d8c7365071807241c460450738e061c92838c30105fd41be0d581d0a0db0364731506b858e182c1834343859a08a41a150698256040a833c4ef040e13a2830c46708c2267a826c12f1d713fbe2e185b70ab93f8e7f187828c97418c3af45d78cb6192a04ec8a3115e175c30188a50c9e1e04333809d1fde22b204ed04d114a175c301864f0f02199c1b3809c8c931824183409d813a22a47f788ad0ade19227f7c14f1fdd417e7da864ea09b180c2eb864f0f02199c452809d1152053c8268fef8fae3cd47f745d78bae22ba826c65b1159175e2c888a08bab175c2a885d48ee713843b9503d8c6e3e7e7cf8610813b027445747338e661dba804c7770e4e168a04ec09d11493d463398f509d2718247494fe98a221842797c40108a53c5e28785a2813b027430188a2813b161432787810cce027475288ac9d1b15ec7464e7b8cba39ea76fc1cf06d60bb2746c4cf0c9926968178eec8faf1f5c45249998c0e262e290862a92430f0c7c987850e36114a3ebc8af0fae248445685750e8a248432c88ac930716142b184670b45260610a8338924324842f985f70982159c455889b13021e04333809d0c7a22a41a6856d1eba14bc27581cf209a0b0432e832f0c5a121417749818bee226c2f988ab1e76229c30381c09243227c4908781130222b42f988ab1f7e3cec4534981930219643eb49819302226c44f857b2009260644f85f5124622aa490c921113d24a628782890b4924863338921115a248c3ebc7d71155248e32c8f0c924317cc04e88ab1152247e1dc8f5c8faf17cc45685750bea226c3eac36d1ced1e4612b825d05520292110c57f1d19054e0a9809d04420d644ca4221813a158431e8639097e131c2f985f71312268c1dc8f150aee3dec277849105ca35344e44153813a15840a9834d0c7217dc1b1898882a702742b08153097e131c11086390be617dc4c482c10f2240944d2479185820ee42bb8fe908163c5c224844101b6398a110c4c706c20d7c4c482210aee0ee47f4892684430b04804892282a702742b0863d06c23b7c4934151839e15e412b409d8ac202740a884c5207e18f431b834d06c217cc0a9892913320b0411042f3a07a1e0a0a8c5610b0a0bcc2fd85f30c6e3cd444f864f0f0a1e0c393870502a21e3e2878f1485e7027445541538be617dc4c541518b461344308409d93063cd42b084c10c7a0d342fb8151013a40fc1b081530faa1f5c4c08921065e073c2bc82f309de0bb408080ff07620edc16180231d66088c12b415386c20d340a98edf123d027604e8153113514de2878ed4813b0d3404e889b209a073c2bc84ef065e) (q (ReplayFast.packedGroup 6 0x29c054913d229a408c00c806302063df292dcb7f02ee31528dbc4130126130c8db525989423c1292bc0f509214956073909ca4a70f841d5515982d245627d8c1fb1f61447605f911c9a4b056469251a38ada468a8f8c36b23e113ee30084faa00b15bc80252518a3e3c52927c9c1139e0f0c4da524d86a20d5449d524b869e25fa924c50f248111ae064846aa0db165c2e890bb055641b2923c4cd21d315ec9224ed78aea466a3a0ced709b10546155836b1fa6073c0a8911b0e82088c8749138a00b196c802524586da19328cfc401233d490e22e9032a483161c23085a2a47f160c2d1523d8aea401291dc21706713c862b18f20a473154c32652378a1e116489252359c12380426a8d3ea46711842d3523188ce158c2d3522f8b0a168a916c56312a5456e2c8915a9d63166c758522b87763cbe22e8f2ea347165c8d152219e2a0ee42878fb709111c8e08c87228767122424683b3244146162b391848ddf18cc2c982170e510b6e16d86eea023404473e52298c6608542b287289f9b1c147e68392976b2ed40bd817317052ed66aa816f1769489e0648f2ca44b118422e89f2a4470fcc2485221820201ba8a3c21d228d24d6910893506a2224a910c34f06aa22f290bc45d242d487e25084d8a42f130c90b8eaaa43b08742cc829d0501486e0598474a43314443b9521782ae1372628d0bb18a1421e09b9086a42b118426c52138ade196c7af520b8b26482a908c5530aae173a4c6c3511319483e20880a4a41b058c5c6520b8b2226d2284c5970a1148261ad920784260a348af4fb5a26a3ed2902cebf12d9480e2b985ce85b71b6c16d52018ac218da224c44907e211e2104c2091d8147fe03182b2a3fb15a44b451fb8b0a164455c51f9807e00f40c942dd85ba1dd28fbd1a70c9d47c614d91f0a3b347648384fb98802168c7dc8452a3eb3ba47c941df844a077a8f9c3f908e947c610e8150a3df18cc10a915b8802456a8f6c5fb1e4947ae15b82dea3d30dd483851e786a20d5449951e58dda45b2791c2a31e45478e2fd904386ea164c10b9042a3c30a342d251df8ab60a0a2ebc56f0bad477615b8a18a3b70afc18e8304a3b31e0473f89808e8716542008742a3af06541cd51d59e96042a8e9c55904b547462b485932089473e2b684e8a39b0a6c12c51cb87260aac32f51c99cfe0cfa8e3c57304b513ee2c584faa38b0adc8e1c217067d07360e682f0a38307dc83f51bf843a0a6c68d51bd83fe0aca8ddca95157a117c57e49fd93fa27c2828c2c920a146e67128e290c1e37da8dbd1b5174d27f6509845f13f946d6053913d010212f28d9c4ff12013c0e270858d1e0546c62c88401209146be053913d04563bea0e6c1cd039207928d6c21d0ae60a748a351ab8816053c26684bc9ec7182c7b151a983fa07928d3c593234d152e2cc8eb08a8b152c2a251a78b2226b278dc5991e3544a62cc9128a34b35d464f816917911d4e3a989caa347147c2e851a183a617f26f0c4d51bc105d60ba8b64a33f1d24819519d8e4e1cba8cdc033006213ba8ccc40b088d465e0aa8ceca32b147c27f500789c2401a36fc6df0ef5464e85d80a6a3231274191518f858a17c2283c54b0bd20ce20efc1df0a0d0c8e30483230c5546361f28672a31705745c451898c0e14128c3c5ef0c5546162008728a307159c2ca8ed0a303143c27f444d889a1ca28bfc55b04b1455e2c19156a2fb06ac0f245fd8b0614442fe84f888d711ac06185a70a8e10a28bdcf4d033945e675f89e2a2ef14442fe8612a2cb13848b2517588be40ca8b9c0b301c545c60e984f8a2df13842c68728a2db04dc19f516b87d2142a8b3c58722cd45a63ac85a6a2cf117c2d14cf982aa33e28b2c6050bd9458e2878ebea2c300c401682549d5f15c4757515f812615ac11e515d99122eb40b48d48a2b715ac394515982ea05dc6a44f218b0e3c828abc5110b49455639385a6974733d45d181571a71454e67c8d3d02ae2e9a8a7d0bb0149453606c80a89efb45348a7816d1ef945462c485a49efb453c0b08cd49927324c7be816d02e22d3a8a7cc3f02b6314a8a6cd3318ea0554677514b81b6441a68dc1e31a350c2e305830aa293096c865827ea28f096c8658ffca28b077413f51438c161672785cf0b03c945067858e70a0cf13bc83381d0a27f089c1a5513d80fa029a89dc7430e9944e61558fc38ae6174a494c21f1f85141e2cd82811252141a793c59b09fe078c2878f26a26f1dbc2a49136a25308742b9855ca24f358c27f83ef0795446600d821f0f211b2e365877a9f6b3ed47764981856e0d3c4c050c5822a4312839c3df20e542fe1ea90be862f045c18b454f8ac6153a7d8c1251f6144061f391269eaf03ac7ab50ad822a42b2822c5fb2201112e075844a9a8302ec6a04d2582423492490c591124115162a29044a16f046489450b5818242da026c119009902660608098a12f04cc864508f82ae425a296c3230a591dce2c68772a073030481c5035819a40d24a7c561129d1d8e30087628e97044c3a547478c021d1a39ac02f0e691b4605f8297211e1b4244ec09d1139424e03d90b497cb00d45f240cf819e424a162c2c522313ffe14e8ffea26f1bb419c51358a7e150c8214edf857e0c7476f51338a5e44c632e8738a25f10e42e94f3d84123cf2896c0db015144ae1f583cea253) (ReplayFast.packedGroup 6 0x2de25edcc9518ee09a45ed4d579aae31940b88b5c9aaf05b46ab4e5987ee3cfa27dcf3b1dfa13ea6abc17717192eee6ba8e5909ae3952588cde71b3a08d45e14b0f8af214842754b0389aa134c728463f816e064a16ec2dd0c7d1c663b287190ee52c060d2917295f7159c2f9851120123c7a573c5390a7601ba323c65b0c8d2b262008920953f132c7d44a6b978634340ae8c9c9447164493445278a4e462250ac35f24e11b7e1af8fe50dbe0b7a4bac579038e4462210c0931545105e21084170e511ab608c86ac92d7010c877491392d629ac4898a1514362c444ba8ae70c062b245118591069a0d9c72e8b0e944725ac7378a6a942b1c3454f896b14d6133426291ab161d1c3650a8975099a244c5888ac915ce1644798860320c61c3250aca1512d725ac5878afb0f0a1e043888e7f14ca0dbc4ba891316022a7c77c813714452c062668f3115912996265911292d72bec3c0866714ca13344b584c11f5e2a7a57dcb1115ce3e4c5644af59df211ca511c34d06de0db44ba8fcf14452b661ab821506ea19462c98650957715a41b0863e9527041452ec1d301f9285650d8a6a92d718f44b5863a939315ec8cc496b8bee288c2b4856712ea088454f49058ac61624146916922bd1336581830b9aae2c04482913514ba49cc4b5821506aa0c2c26690e9142a2b6415b86031df2248c09b833ba3f6193c740833e8617241489a8a5d24e625ac1aa8d57160249d43898a93012615ac2658abb0802248c57d847308be109c1d4848906160db45d5828501510c2e19d913514ba355c58084cb120a49cc4b58a93012649d4389856b157610044918afb08be109c1d48491091204bc730847306ea272483b8eb902060c2c25e801915ea397c56c80a707862eea19dcd57160244d452e8b031dce1334746834d1df204dc8c187811cfe0cf419d8215056e25ac13d8a149dcf355c5808f0f06de3b9a8d8cefd0ec53b9e8d88afb1aae3b9a787d1b115f6355c5808f0f200a2852787c905226a29744b58355042a355c58091b115f615bc5498b0313021bc477186c70f1239f478781b715ea147c27551b1952646c44b592739aae3a3c58051b18ac62c0c482913514ba08541aa91b11575410615f9040a4df0a2413f466d8c0a19b28c7c411231d49463c28f928dd70a34790442d8dd60cfa212c42d0a821092820c31d05d9355e6ab8567152615a44b58221142a410457d92510a962722928d13514ba0d4c15b8d570ace2a4c8208afb1606410c300925115e9355e89a8a5d1aae410457d8b03226a297493783751392465457a92770c02162c831876ea4df2c0c937858b15ea164c4e49041232a2bea937cb03226a29743288217042a27244b5926f0ede399478791bf15e949be89a8a5d042a25ac82e926f14294106581927b24e625aa328c65124fa177c8205273a26a29741ab856124e61e0433392778c7a24142639276a4fb3bb42ec8650a4f72c0c89a8a5d1dbe2854881876f1cca49ca93cc36b063a0a6c1ca526f920a44d452e835924dd49de7d78a92a4eb2c0c3c3927395b23e4c55d52718ac218e2937c63d098e088454942db856e40341a985f705b50b3616682290695028e85d80a2a4db2e840ab8d36a4cb0ec424851838e622aea336c58d0cd944d689a8a1514cf0b045335135858e44d289bc40f074d44d67528b010bee286c4b5835d0ad23b6c58189c915b2164c897c60320bd3eb626385671f593b9e7738b008de717ac2f183750de63a227dad1351f6a44dc31c50d7806200bc1784ea98bfe3aa27ffc5731ffd42c60d6822c80ff15642b8807f014644ba83fc5cd0b9e038423a482f89fe20ba823c14f1d0d400685886a49f130c741cb49938b22164c4c94eff819a41fa74ac60311f5355e1ac890494d318c42c88401208d299e1b186cc94cb0d6448946558b0a1952531c4c72305296673f866720020cf2527c5991d5d16f62de855c94870c741cd4a358b320a8c2e8426f86ea09ba179c5fb05e647b24f1c5870b1226da4cbd1ed08ce3a9a4a0c3ed0799248e2b7865b0e8923362c28d571e4920462b6852f219e3e2474a85cd1dfe189a32bc3f921ad147652c8a431022147426188cc8a3b293c4088a691f261e1c335851d12461e14388840108ba136424e84a1091229941d484230abe158c3a2865714c5248e265851c9027180c79248119022399451a851d1e1a248c32d8a6514d247b45314811946a1474527875f099e248c8748a6513c629a42fd84a10bea1e3c308451d94ce49945338a5914d2293c30188131022265c24e84a1093e128c532894122f2298c79287850f0e1c9c335851d09b945e632e8f488a3b16142b085a70b4607e4064851c9283299c52c926d0ede49bc531856108ce18dc31e8a350bee0ee44f18fd31281265e5338a5914d2293c301899714c6158479287810f0e199c33586370c7a13642fb846713c628d4110894192820d84466499794ce29645348a4f0c06204c408899709b2136c065926d0ebe1dbc9378a650be63fd430886150c76250428783e503f604848bc835f1e5949be521845d123e28d2936ca69149e39947c98a42932f1cac3968e650be6193c53285810b26197486782a3132d49ae230856109b21dc431b5265a4ca2962934c5fb0c9d499e1b78ee6a4cb1314466526380e602b2930c24b2245497e0958eb8a4bb)))) (q (q (ReplayFast.packedGroup 6 0x89a383c02524fd0f1605e917a815f1a3438380af001a0f121d6c3a107aa0eb2126d12d014a093485d47f981fa400c18347f7818643623f7c5870e4e1c6c22f8fb88fdb10042c384528fd3427c08547e58fca2c14261891c8fcb130426389088fbb1594109828d04751f4e1ef83aa8f9f046408b8e02888b05ac85142278052406a019c1570065042608c810880c3119c22f8a4080bf089c140405d97e6348c1338d2a80b700b40378f3d0416189a019c02501864312018c02b08360f747d5402da1ae00b2017c56304d209ac79087430e9900b63e7929b1dae017c017805b00c21fb443e886f107a16242fb856110be11e4230802d10563cd43bb87270b4e0a3402e87d2805b3b5c02f887d0ac200bc3f68589005a00c40198443097e48043bb87270b4e0a2414687d30afe11123ecc5f724011f4660982671b4d1f3e02f88068f8f05a40aa8b688f8b1f146fa82d91901017e76b805e84730574678405fa53600bc02d805f04720174159423984724a6c43587c70f9e0a343e8916106d60d341b28801102e1f24301884e8f9f08e494d886b109e204c3c28727006200cc276919b0a1e157c3e547c9856e410a3e3c02f04723b5c3f447c585a6322a3d3c3530ca111168bf84448ca30dd432842398fca08e43d3876f1cca46f4409881c8f4f08e494884bf0fca15842c28031240217dc3d387850e4e3a2c017803100661f643f784ed1fa6143c8f087c48f4f1f9494884bf240217647924239a52212fc3f285610b3e18d402d802d006200cc030841308f61e9c23387c70cbe36745e187c90eee3f7c79a863d0ffe08e47e987ce8f931f943d38467006600c42c285611e2d1f1e3d387e50b0a4a4425f87c91026119c2b0802f0fba3d6c3fb85f724021ddc3b787270dda169c42d828d101a286c3e347c988ce158401880331e2e1e123d3d291097e1f942b080330f4e1ff43c086671f5a18f43fc83611fa61f223fec8430c063c943f247fb8be64a7c90047e5a53621943fe85f7005e1f942c987fb10ae3cd43b78e651dee212a432d29b1eb6244c3fd80310066215c7b08fb68a4f165c2934651842e19423ffc5f30bee1ffa3fdd29b0ff5216e1ba900c908f3ba490048298546208632e8f648ff746f441047cd8f0a1c9c91747cb8b0a16923e1c2271a35017601880331fa100be76b802f10ea00cc02e884f0c061f0c3c287270e7600c442d84ed09de14842c2850f0aa215542af88670b4a3c4c3b147c380ba21d479d864f10ce16147c5886a805f0174019802f1eb61fec41485610f96124425f86370c7a17dc1a687c3043a15e484d47cb90ea1ddc3b787271cca3cec3e587cd0b0a204c3e3821d1e4d1f3602e8f8b237e1f323e5c8750f96211c7b6881310c91fee02e803310ea3a443fd8f3b108e204c7ae88648ff700cc02e8e910ad23d6c43a80310f0a1e0439d87270cce3a143fb87fb0c06162c2768f5d09de143c3fe85510aaa13e42d28f1383a63c4a748d11500b9216e0198f5d10d520a602e803100663d7427785790f99209601b92548e1b00dc7a7441594463ba47ef430b9cea08ce7488a2280bb4a4c02e88750c62016c01680310066018420a830b104a3b5c277929b0cbe157c2bc870d08f608cc3e7441590ea00c401984151dae13bc94d885b252215e442b85f3097e3fd43e4441590ea4a4c02e805b006200cc0308ed709de4a6c32f92910abe15e423d84bf082a20a43e288210be63fd67fa929f8ede4a7673291ec882b18c4016803100664a747db886b046716142338bc31b3a390c59685a3082a08cc89d4fb78bf600bc01985f31fbe3edc3ba529d8fa21f347ef858508ce4022245c59120bd0176030805d005e00cc26484b3091521d601888751d1620aa43aced710e94a4e01880331ec3143c2764875a53621bc7b0887510fa17cc94e92010ef219ac949885ea53b00bc01984bf09214a6e0188033253315b42774f6180663d74019802f0922132441584cb10fa159c42f803110de119c41e85871ec21cbc78bc7271e2e13b294bcc5f170e057466f52958ac218f2949c4671ec14a4601780330921462e630918b19c14a3e1178372a4eb2d3462b8157188531f60908c7ca4a701cc05d927524c546f62bb919a8c4713fc0f1862301f93ede3828fb7091d435e15f831d21ad0a1e020803d0ab6155c14340118022494a069c0d323791ade35b819ea27f051c167913ea123009401a9090a51b16841f28f968f2b019403487951cc54a2e06090f2a51307fc07e4bf5822a2fd27a5cf4b0335322e16b8c8aa50f1b8c189528587420f12941c5c508f119f633e81bca5030f6c33a527f8cde3d1c86cc15721b149f60aa80e921391ade35b8292a2f745ec852472381d61c8a93dc20d1d8149de03986d0a4ab044c92a5275a0b60252939c2690da149a609790c8a4970b4483b51ab887244b28c4c96101262a12873c11d21cd460e065819ca2e7093c84941d583da075216ec15b02aa0b728b4d16906be0d4453a5169923a0d4c46a4f539ea629d49258a2ca26b43bc44c5119a1de25fc44c8359129143be8778a7506c22352877c35706aa24727a9cf5306ba0d5c4f550e9840207927e7c60509f13cfe2c18587158d3c7e83b848e9e1f0fdc23c45cf8aaa15642e74ee79222246c28889169cdf030c08d81690335397e72f8ce502ca2e3272fc15b02e2) (q (ReplayFast.packedGroup 6 0x40d26ecc03b215930ce6ec8c33022e3152662c03b006e33126c0cd8d1b01001620f800497e303245f8503597e203340628b849f570fb42594de9a0f241ba659c03719652f860648be0801b00345f04be382362f8a6eec11523aa066a6eac24f04a613aa37ec1f103ee3462006c0cd224d001637e8005001936360fc81f103ee37946c6400d805619cc33f841f218e00347d540058cfe00126e8cdd11baa0f546ee4dd187c20f6c6e84d819b0237960f3907b1b4136060f981fb1b0132ce01d80391965378e02081ff00dd37860fd870298fb45d463e468587ba1a126ecc11d0236044c653482b99e22e744158dd697ef0104037431781d60c5a5f8cbf10186032c5cb4bf196fa031c6974b35966a2fc405d8b7c96732ce45fb80c701822cc25fbcb8501762fda59cc0c3019602f459c4c0d9bca2f446ec4be38242045461a4be1a07240d46064bdd97ba37846f44bdd89ae134c6f1422797ba2f8c1138be0966b030c05e8b348b570fec25945a98b5614fc2d44c3989aa379a18dc11718710a4e18d8292a0c3167c83090d91345449e05f8bf69c970f5c72544ad89ae12b272bc11b0335394e72984d509ae395a729ce5309a6393a856c03517c1425605f80c5166140861f484909b4f0cbc32f4bd180764a02381c3e721291a66132826917a111ee06d847a83ab03ac6d3400f801e0752003c11b0d7a49f434c80070e060eaa7b6d02101353d361f68dc1825212ca6d5c02b1f551a4634e90a0865b0cb47b6427788a242d43488276812f031c33286730d0e19fc868845d012d0b9617285f09b1700e401a8bee9aff35fc6e081f11b1535fe0f981f71afd36866d18da103f207ac6d54da19b4636840f78dc29b4707b40fd81f71b4536b66d681eb1b89361616a82d91b0902b60cd8f4d01591b8e8a68e630aee42ea35cc1fb231906ee0f990ad0dc21b8c34e86b90376041a800c113200242827f5cfeb00451d565dc816f0ea93dc6489846708c229fa723cd63224e0fa401090669c87057c0b18b4497733dc493a4b5d82ae05545ae441d82321a5a20cce43083a2f2420c8bb8883b106c20e8e469c87390c5e1841f1ca9488e60784511bbd47fe0f981f71b0508e611c8b9ca3d70ebc01151e18b22159c1ab82151cba18f42f0884f0eed2036264880ca26f44dc01143a7874e008a8decd7502f62e32632cd7502c231928cec60b0381466e09880df0cad463e10e91858af2157256cc56915b100b601e802ca2ff06b40e8517b87c61c8a8bac11f0246049462a516188a242d434883c6839710dc06d83f1025644b400a81cb00dd437606d83f121b9456e1fc9282846708cc90a515580d247fa622cc4519b605a45b7515180d6040c827474589961d142a984bca293135c686495788ce255a62cc15d02ae3162256c3e3095943de69f8e0709ae380287ac03f008203f286dc50f13050806020820100dd43664e3845f1359435e233845d11d9431648188db08be23a24abc45f12ad42fe033806d0565404e030901314b501860308a3308c228ba68accf11a1a168468a4b8f805600a40128b8ea16f065426d502d88ce40b26f8c3510f91363e0d181a515cd32166c78df105ae3212803c40f0822008a19ec21706ea0cf26a7c40f1a9d1dc626e87710c79124e2ff8ee50e0a401c27b84930c21428e1ad8948828f0b3c0a38344920b084c482509fa2aa1e1213dc4cb04f5426e2b18467247d211e4238812a0a3147c8e7504fa4461232813c0c302ae21f2121c0db048642ec87a501b804a031433a4f45806e42dc1ec8f448a9f13841e1854e86730d4c19c446d81961854308880708d93b662c384611db11a1686d841b0d094046075813ea0070afc1764ff583f24a327dccfaf1e2a186c7bd4fb786ea407a7b6c39504060bb27b1c6070a42189a7b0c3eb222d3d6e28787389e9f0db445e4f3d824a19c279bc1c91e153c660fe917c9e2f0dbc7464f1385ee0e4a295c1db0a563d8a212c0930e221b1c80884249db313648ce85a29daf06940d1806e92e315ac3638711012625c2759c28d22a1007e081801f03a11b7e2fb86de9cb315848138812953f17dc72c46598cb22a7a6d4c025005636a274bc025005610042b1845f084d3a463b98efd1f253966014802706a647aa6d4c4670849369e08b89e3213e3ada016c02d1cb12b9e0168ae69a9f00b48c7496b805a25aa408c02d10210ece01683b29a4700b4828490b805a242a162c02d058902260168088991700b4827471f805a1c7a640c02d1e6d2fd60168eb28e7f00b439f42af805a0aba1a4c02d069110260168408960300b474b4023805a008a037c02d00dd0cce0168332942b07ac0fb8da893c7045c083446b8ac611aa43ec0eb17e900460fa8010844f00ec11347ed88be1fb243ac03525150a861508b0090df17dc50a46f38b261bca07bc11301ed09de1ea928481a709dc06941e983d243da435c0bd2149219e2c289e290cb02ec931429f853e076413f485f843a452242bc62f2309213e318915a90970fe46a74843805642fa41ec56322e903de07380f69057106c3fb481d86c20d7446143398cce39fc15b905d0a860ce240bc3b91d1606dc92b82de8f331eec3cc8fdf0f6920362058f18900f048c09086149003010401e803f01fa0e3413f47ff831e3be238ec71d0ead1ff62958ed88caf00b432b422787b6) (ReplayFast.packedGroup 6 0x2cce5f48b3704ca09a45994b3797222cda5f4c69902ba2f565ea826504d22fa25eacbeb04ce339a34cc69918de099c5ea4dd98aee419a079c0f3059a37641a54c2b888e16cc2ae47538ea6285a611cc2307c20f5461551118b7e157286cc56920b542562c89044a11b0fec1fb85d0a0b7085421640c5a0b634cc0628b88a0b703240618b9aa06b0fec1fb85d4a0230fcc86c41d983b203f2803ca3b06162922156cee322210a9e15382ad00dd40062628fe49feb159c260845d0ee13e561d48f5c9edf16640598ffc987f09a493b4a69987e272a4c0c5910ad608544c08a691dc617847ca4f4183523d020dec1bd20b621926d9cdb3197211845414f11a4c23192779c5611de64a5216bc2d71b0536ce2338cb8981336cc132826918113bc66e28cb7200231da777c3d722c108e611c8c769d97076c07e4eb3826a0e6a1e4c3a107aa0f2268ad27518ed31ee0aa8c7a8e97057468a40af8e9602bc3514de581d642320a1c1431d9530fe5828a5f142e3dbc57b4b85970a30fc6974c7d9a460c1a041c08301f92d160ad8b448237046c63e44ad824612b2085c1150215370e2b28eb284fb15849204113864a4a22041c08304f903ee08980fa9a330f9481a4d17845e46da16ec5f705b9332e10e91cc8063031c018470781861c1a066c0cd1fe92bee2c18afa99732afc22f8a96993b346411a8b7e848b42ec122420f836206b41074c6181be11e25e6c2eb09dd2d666f28b5896632cc40bb8bcc984b01e48084b9184ce2e42611cc2507b6308a62bc4d5230509161228e628e7303f41008738989725bc14689cc9887327407c8cca977b477c25e46fd8dfa345c0f98d2a84fb09f475e475d977a1d7261dceef1de21f2a292c5251d9905e68ce907682d715442aa828082cf241c2b0909482bf315c0af816718c2056462541679886059c61d415f98ae05e40b5815e98af32e462b8c43191132e60bc8d4902aa33fa64cc121022a32e25bbc6030c9e3c4424d417b9b862ddc0bd4b65a2462d325a9d00709791d765a9817119311d563aa875d168a2d940bb8c3a968b05940b08b44a24f40dc8688b6498bb449c8ac8c5ca47f180c3e451a5808206cc2045127a24e05a40b68bc0a15b0b141b982cd2159414e82985a6a12b2424452890711961e9c45c4f759cc20c1a72fcea11f8a0d1a6bace5f1aea2f240ab8d129af7313469a4d5794be0d4450b4cd1818203346074cbb9aae4692636c0c5018e379a627c82518da32ea5aecf7516ba33446274c4783e607b46bd4b35a12a2cd25b8d26302ae05545a54b5596aa311c5b88cdc96ab48fc5b8815716a948fe91f8c5ca1b30fdc2214ca99952071e0e390d8a4ff02f40618b3ea4fb03e463b520fa41e0e5a93ac1691739483e930839a993f35ac5e18169193905e60bc8c4302c23362632d20f18ca327c0ad8c4ea4af05540b58d00848b15fc122855c8287050c3fb4cd38226047465d47c78f8e334a6d6d1ff1b592d0e934848508851d763ae875502b605c45a1509581924252907cc6502aa05b46894c6598ca3392668c16916f12f866688cb70b42332a006cbe10019366610080fc993700ac0148d9882f72e140bd8d4498eb31d464d51eb96ea46f46a5518b96ea483c6a4405b81b2016a7f5c15702b62f025e5cb9d179616845e14e5b80b201542594ca198ee32842d08c9c84a7029412990ba9b0339546f685a11cb531d663a8d8118b9347e5fa83728497092c8a64c7598ea326a3aac7552315326e6858c9b02aa359a63ac16d02b6311a638cd6b193a05546864c4d98ee05546784c4382da05cc0ad8c42987f08d468f4c0d98e2009c6064b7596ea495c5d6815719fd2f660b3817b16c92dd60ac817316e92dde0b98171175502860508c7502e205b45a44b5b96b62ddc62647c7987e1f1c0ab8b4896ef05a45bb4b7182aa05a45b84b3d967a2f6263acb9b02d231d2204c40923d60e9a721c343028e3faa6ecc22b0045370e6b38e1f02de2f026c6cd4f09790c160a68d22835f41bc0d7830482bf057c6704d8182c233726bec2c505dd32ae01b8dd8977300ec01b8caa96b336046c68d7d03ea370a3aac75d1896055c5ac41758eaa2ee47218175187530fe3e38c3ea4c72dac0b48c408d3701b434d4b5b82aa055c5ad525782e2056c5b652558be20b8c9164b7582de2dd2907cb8902c6338261bcb6302d230da8e9c8b9120e0d4c465515d923223441a988bea2b32e140bb8d66a24f2d540b88c9a977b05a40b68bbc814334cc8938c52813f027c05090fc8097121402584ee9fbb3be490784bc809704bc0254ce38aa63f72619c55123a52d365a68c3319c62d140bd8c60969b2d340b7816b02e62d625a6d15d02da05c45a64ce382f245645c44c339702456462b4be397c630ca631c59f218a435c23088d69717318c5c5815d19c509461f683ce84830904128523f82ba2e12916c12f1f3115e62bc8e70a3ab15fc2234b3d82d205b459e518d857e0bc2893c17716f91a4634886929e7f161479f50d9a4ca008a1d7c3071a460ebc24850ad859e008a84ecf71099940d61f083db1c75364630f85aa990f046c0908c7a85ab0b5481a8c8705ae3642636c11d21390b5681a82d505a631b283dc5610aca48b2804c561201240e62fb9270a06b361c63d82d91be5300e01d8039006a300a5a8c027005600945a84bf197e2))) (q (q (ReplayFast.packedGroup 6 0xfa41d290a8983b0b24324411f8232047c0928c34978f0f641f38e2c970306c4139822c92eb39347018e4903ee00ec1eb8f9692d315847fb49578aaa15642e84791999a409c5e347359fde11ca1e2cfd70045090e7c687351f9106867c4831d2395049e194910c80fb444c03e4085a3f6193a03ec127010a01f41218e6d089233fc7118d4902460f14849918b175a030c03a81a10d621aa467f8191027e03ac65f43c588923524711812319fe307403c80bd033e1ac43438193078a383c85c810f063a400c6d781ab16a50f1683b85c102be322467f8e231a92307470789091196047c1ba83c48e6b3e341af83611265112622485c98b920d841ac893e8b9325b41aa8a5e8b83474c6ab85b5a3a60d641af89e089cb25344ab896885f71484191428185fa0e4a0e4cb8102ca3362042c24300fa0d2409384bd1df23554208840f1a464094803808515ea197c2da91eb1ea643147104085824e12f4208840f1a4640942668349091a021418e900301fe07245a94085897a10442ab855b0aa641dc0c9808505460a041c982db85f63b247cd4085953202147aa91a707260b6c2e8424380fa049c1a484bd1df2154c2ad8411081e1e44691902504860aa432f829b04923e248f590d684870aac12142db8a1e0c342e441c5863a071480142a582e2352a03ed1cd00fa0b6c0c682a509760aa42468eb91d6a45541cb80fd04f2197c139855d0912139476a45b583820c7480184890c12139c266865f23722f24224c9072216223a16dc18d097605346a38393072e03f416d82a30b6a3af42ae42db872617041cb42a98726338c1cc407d855201f4246818d05b60aac15242db84aa0ba41c942a9943612ec03e82db05560aa40a6814912ea15fc22491d485b712ec619918f04aa06dc0938393061a1cd45a688cb120e242445c88a506ea0b6a6a2c5ff15b901f66a2807d2246170a803c7e5152d01f603e8d44854b419432f8f8880fb01f42e180d9054a0ecc0524fc991720d744474f8d92da241c1ad8a169c6f18248824d459a8a441c0318e369a8b01f40a48f8d091a3ad41cb83930556351432f4f8d80fa25d20b3c16712053d567a98a1713c2286449989890ad219427a9cf8d1ea60d747aa4f8d942e27841ab89329ea725b41a78a5e9e0317dc15b842c9d1b3a3418480a89c6704647194c2d81b630b48964e53912a1284446468f9f1a1a3a719c125194d347601580291a3930c61348265180d2fee5fd8c30985b3f141814bfb985a135c5fd420b86ea3a22093c20b024e378691c84bc9aab3be48da461791a623041a78896824f355410581271606197c25e8411081e185a6b7c8cf122a0d5c449461796063b54691861697d3318c5f44d558416049c6f084bc8417082c6a3c31d1d6a12325e4d1bd02de05cc5e44ce38652197a105d113041524d649a894306b62792105c3931a8e049c581865f097618246aa8ed51d9e082c29a8521029a06341e780fd19c644dc27e827309ca15725eecbdd206235bc6974e318ac2159444b4e1d923a207444c4d47824e0e4c1cb80e11a8e197a6f0c40b08e535ce8b489eb06b228b26a3c609031a456c6a34d6f89a234c26b4cfdb117a24541a988ce8f9b1f3432a4d55859240926a2cfd72221338e30487f8978b078c07e453f8a7e355426884d31aa126be5df8b8709aa2f124cdce531ad235cc2688d6e925704946f045d7894e128c5774127a39a049a04ece790139170e18e839285db45a446141c383860bb22dbc55d217642c229fcd551c6213546a9438d8c9e3cec2c88593135d0bf6193832500dd049e7bd812685430d84495412799c60bf4581838d097a154c2ab82a10546171c042819309d212341db8127055d0a8625e85570aa646d42e88531091a14fc150927b072514fe8d184bd0aae154c2e8850f07fe2c0c32e91b50bae0e4c18685c30b6e38748c5831d1ea645742f985fb0c26192c3b0853f1f91170e186831d0b8635144cd9263241638cc2e4c5f50c95170e70e85c31aa90e3617e8b0319c612ec0a6818d0b920a8c2e085b5071a1574760c22d131b06c407e45cb86ae0d7445845c9831e46d41c980e30ada42ac244848d076e3b022e1c98d1ea60dd480345b79a8a131426088c506ae222217ec2fd0b9216dc2e185cb20fe16fe1f8848885fb16fc25e85530aae0bf478085c5177a445c1f884e885fb16fc25e84111532103c691819307260bf42f8500794aa29c425090068b7f12341cc83930b8a16fc39a84ea9c6f3ae42464e33940a283c4fb8a1f08ba24826aace371c66135c6aa4ff98be63fe2671cf7b0556090c25e814d029225d2325c5fb0c96184a121c5730aae0e8c6718243224a139c244497592ea477c01152638fca2aa24cdd15d09862a924c6c8ad131a266a930c4a11549477e1d88488a39b053c1a451b79a8a38728c1cdb315fd2eee2618a8a96072c0c5dd4225844a293a8acc94d098e223a64cc56720891f3e64c87cf195d38767118d4909ae387a237c47108de01ba6a2cd4509a6135470e51119a464092581cb031ae213446b54d47a30e0c1a6a2cd4709a2351286bc90711b622e44658909114a339e2b387a68b6716cc8884c6f8aa62f362ab85d2892312442428bcc8923124461bc4e705e12fae61b8cae967b2cf45fd4be9a1ae237a5c8ca97012625ba323c56f0c8d2cde551845d1599) (ReplayFast.packedGroup 6 0x196424e86030886054c1838a6905fe064c865844d16aa2d1432791bb08d71e043338622889b12c407442ff83220bfa221c60306ea3edc3c187810e4239fc91d85eb056a126419481050c9106ce32c844917ea06ca149c05b15ea3be4018844323f619643068a5b149a297c52080611466204c2638d0d1636342c66e87850f02188442b8483190e1c4438d87270cce33d477a846b1e42098c43781f70525110e02d8af523f63be432c803108862b5c56d8aab150a15841ac84c708be18f474f8cfd1a1a2c6c6858cdd1de61ddc310861f070e47bc2408483190e032482c8b590d6d110e02d803123f22bd477c8659095e12c430184430326432c2268153016601bc19981d88c4725a431e444d86ea3edc3118cdb1a062dbc3c085df237605bc0b88a588887180c32c849d020a064417f81530de63ef47db42ff860e09fc53482fe82a7054c4e3405b80b6110c01884af09621eac32e82af1ec9110e02d8903029e016c47a818d1196242432c8907102615843c0866720ba419445c41539396054c4dc405b8cb2053c25b805b031a00c4221844c89db180c2c88f9320be1e042ef91c8889b1974832904d06e62d941cc444380b60ee601882a58cba3daa128c3b9191506ce1a685c1065e0e4a02dc65900b505de5d782a51c4d016e0a6814f096e12c40c6803100b6293456b8adb15ba21142b083590ca226e41838a6906523dd481292651a45016e0a68149029e12dc25784b1031e04dc018805b10b22bfc52d8afd0c060d640bb8c81138e13b47db417794b6216453485f1056a188c4e3827f0366008c7b28a690c420e4c92a926480b7053c25784b1093a0944144805b101e298452f8a4119022fd431891fb0c06204c2b08153089224fc3c2878320be084c39387210bba176c2d3844d092d016e128813702ee016c58289cb0c06405c3114177860e0ca487a405b86b212bc1289081096e12c409b803102a6085c55c8b8317ea18241ac8561051212dc25784b1031e04dc018805b0ef617c415a833f0de23b8c363878910262afc4b79007047a110c0b88177090a0fa462d4b839d3e218a3bdc359026e1dea55cc3590ac20e1c328886317ea448c5b2817b090a110c6d94251829e06340188a6904a2298452f88130f02199c437910913c109460188a69096e063c09b8251160a180c2f882b50c46272c13f81d31eca2af453486210c3e3e4c1c9878524aa1cec810866d1f662bda311cfb71d02082a128c03114d205340a484b7031a063c55c827f008217c40d98623004609441d8913695730d64534814d026e054c55c84c71eca29a43108e9f0726218c54b9255075d054e4e689ad23ea054a55cc137042e1dea534c6190c3a0e6a3bdc5f1056a0cfc771877b25291f166228c59170605545a747398c32186c83f45a198aa2dfc0ae8cd689db3a0419e443f8c3648421a3cd011a96495c0ad8c8d0906389a183c4b1095e320214fd0df09d9094e8098cb90ca24182018c13304a616ac01890970d020fcc1c081851cda0e3c1c585d51df21d1414f84e920f2154c22484bd1a0238845d78483218a0574646429fa0f2408a129c3290061076e6378d91191106c67d68a1282cf154c2ab85cc81e70c042f840318266061c018909701be0fdc079865d0e7103ce01883f718c103a62418d8d1f3100c6074803101e606140b3817d899637820b3c68107e604cc6c891cf0cbd03a6079818501d2299c50d8343068e15542ad90f90902419a074c4af0062197430c81331b220e440d280f3030a06240c380e904a23b2c4b540e984a619640d88ef90c1a04cc0ca829f21ea419407e8c1d1eea0b2c037816716a6079c0ed81fd097e120453489690c7a1dbc3bc8e650d5e03a4046825523122e44301808481d331ac655817f02fa03a41838d19087e43547bc8cbd01822f7a21fcc111b6a37cc2d08cbe860f37d46e58cc11b261f140ea429f9b8e38447068c1b1c1616842288ab884a704cc13f8041053e01ba0d8d0650b8100c60c48187026610fc7d58cab0d020fcc2d5869b01e60e540d281850e8a3be401891cf072a41e415940319e3a0a6c22490231c4238547148df71986386c5d783a103f6045c01840f3830e04cc079909701be0fdc1c4873881e70e241c2818901e641f46c38133087e120468940f38712361c25a8daf070a0d340c28189030e04cc0d28745087e133434084810d36396c7d585ab07a640d47c084c9195603cc0548a1b06d6093c5ac8c6b03620c1c15a825315fe271c8f18a5a84a732845f08cd321421a9435186e90cea334470090e71b3906c68a1825281e70d3407985f10362286c67190ac83633b1463e90ff06e503ce2f780f30c1603f42ce81e5035606c4178855d02ce29a42af874b15fe2f2e8fd9044887f06940c38bca84a710fc12980a8887f10fc1224bcb8c1204cc31383fb0e711d2e650874b179536be2418d879b0e12140c2813324aa12f42a986091a2716ac2744ccf999e38246f681d51a25361e1c48187026606947e584af0e71355e7d082010c4d35262a985570816453a6a3d0350d0131f687a8c7c8d2f02ec34b47919ae21e446884bfda4fe02ec5fe4cff8556480a671c22b0115081610280fc99b345246724533971a135c5e145318a6614c40374a1583e207dc50a906f1b0d2cfe03a8079167d32fe03c92729913154c2ab85d0986b)) (q (ReplayFast.packedGroup 6 0x7c15581b3058a3be40e642c58eaa49a409781db83b612f20e6c2851cb6029400d801916a506ce0628ef9002a120c24084bf06d60d3400f82ab045e03142cf8285099a00c424e873d03662d543e38b510f8a2fc40e68add10c22c1454b8a19157e17fc2f9901908b61dd438286110c2a07e41888298839b17ec0e6859306ea297c51985f30ace417a0e6c5fb090212fc24e81cd0be640643ba8fa7239d07364e584b5225106ce240824f1fa103160e68015050a031488384b7006206cc0e68015050a031488384b7003e00c465d9269090a04bc20c84b3152e28cc54a894d206a2b6415189a2839b005414280c5220e12dc01881cd169a121400f812f0b56473a0e6c015050a031488384b7003e396c1c1838706e607342b883b9202230d42b88149029a102c6158409058606b417841cd818a0dcc1c38383003e073424282eb2531073600a80c5096e0dcc00f814d209e12cc09482850e7a396c0e685990ada49942e882c50921073615f919d039a03f2062c01f055615cc25b8015050a00c4062839d037e3fec1dcd269090a04bc0ed8440873b15cc5a68c33052b04bc84684b2818b0d341b580c5096e41347fd40c5a09a007c155822f096e04dc2cf8015050a133401881bf0142324c1ce8b0514c2401c54b8a190be603142b382b7085a085c1be82950daa1be21cec01f0556005426685fb073a297c5198a410be6159c245439da09a12dc0188015050a06fc00f8e5b029a052464984cd093a0dd41ce89cb0b32063c7fe439d8ae617cc1ce8e671346071e0e38cca873b17ec3ba87050c22143c6544369855640d47ce839c848340d475984b280b7120400f84b9239e4a642d68240803f016c5328367093a0054266805b003e2424532834d120616142fd88cb06da22e42fa87c9114a193c3c187050c22143c28891b2813f3a341b79106803f016c00f809f06d20d9c74c4369813e007c00a805b050a00c424184cf07720da4054836702e90ee618386451cbd027e0a7801f80b6007c1a691130996016a00fc09f002a016c142869b00621d14265817d097a0dbc1b686431a920c1c242812f003e13ba1a3c12f1f55027e00a828500b63c3c26584cd00623a3c88389c9026e027c826833b8aea491204fcb4d18ba0db4809918309ca27f42fd8215056e0cea02dc015099a016c4848903120e16142b0809f208a053c153409f802a197c018809f00b6240c48385611212161400a904509990a9e7509075048506ce5a18cba80b7016c00a8031099a0a1432f814f1df23c3c0d984bf090631c48dd91830be625a42fd86370ede3994042409f869a3e242e0405b802a197c018805b013e0d347f985c8813f005432f828500620a9c0d98015050a3c3c32f84cd0062053425d809f1976121420c90fd15222a5c54a85611795027e14281bf241e441c04f81351ce50a9e00a82851e1e197c2668031096e120c264834718e246ec4b482a717961132153d0cb0496064c1cd82f904fd016e00a803100b60d342e480e98342170202dc153002a0a14787865f006203a402d81b3050a3c3c72d84bb054e32ec826812f1f120c74259836b217e0e6a153c1bf241e441c04f83f305f9016e25b8483099231c48dd901312d20dd402d40e9802a0a14787865f099a00c40748e391ab2384c0ad816d02e2341c64a8bb7217a483a0d9cfdd1ae903a625f84b70906132463891bb12d23fe402dc25315fd005632c8e9300b6005407482a70366241c4478569119608542578015121218c447a805b097a23a41ff83a50a4e24048b792508367223c483890911ea240c40987810cce3a140d942a7802a23d407484bf00b60a9c48184811eb90a9e44789071212204c3c086671fda4a5445c9075089103a600a805b01d20ee4750890911ea241c48188130f02199c4659103036722e43d58ef9097a23a486283ff1a9e2484303890081d3005424088f5097e03a41dc890281d3241c48488130f02199c3ec8fd31171005632c81b310c6016c018844308d600543aa84af09623be425e80e90aa6155c39c4015802a110c02d8d54802b11ac22181b310c6016c018861f0eaa12bc25882a7002a12f421f80e88c3f12bc23584b10366218c153844300b600c42b984af1df2005425e9085179911ae22181b300b600c42358aff1df2355430f446b80b63a8402d8ef900b6110c01881b308d62bfc30fd0070c3736cc57a847b9ace342c0ab8bc088d73be45828a6106b22bfc2578863200e11ec23584b1002a12f40748db30aa6155c30d8e1f01463602235cdb318e9110e7498483090206cc02d803108863be47ae844d95fe2bd46d98b54888706cc5828a6106b2120402d808d1df23d740d98b0515fe158425f8a97157e36cc20084290e221ddc31142e5825218fa12ec6030c022b5200ac4bd0ab6154c77c84b10c3e186422180e924aa3e64172801504b9110e3aa8dd502bd06ce25784b10366016c018882123f20aba183c7550c8a05d217fcf831a6906ce74981b285271e143c086c70cce06c457e8a95142e48244b641b1852606c45484293a0724a5426389f083670a4c02d8ef90cb212bc258803123f206cc17f8a5b149a297c5198813098e11aa17fc05b006247e48fd8ef90cb20c1c56b8adb15562a142b084c70c46117c20086510eee054c38d82ff1d361152183c05b006247e457a91fb1df2) (ReplayFast.packedGroup 6 0x17c2018c1db006202042e485c10a960682040c1db0102297c018801514c245e426685f3232a14742c5816683b7077c0408031002a076c76f85c883b7297c8bc81db0be613320efc08114be00c400a85c113c217dc0edca61132a164c52f917902cf2934301905f0ace3ebc519408181022b6c0ed816703662bdc76f896d042a13845828adb157a3cec74887850a1e213c78a8a948367182c0f191da82cf0054018808115b6076c5829179099a06cc57b85990546059c287856d1e2a174454a845915922af20d9ca170bea2c1456d8603002a358c55e83e9144640bc0d941db960a076c0ef42238b2e182c294912507d643ea0efc9cb06ea180c80f87811cfe1e1410b85450ea60cf409b919d1df22bdc55e8a951d22213c2879204838f166415181c683430a8c2cc857306d6451a040c08104462be456e835903be090450c82c50eee1cec2708edf157e25bc2c6877323de0682120c1df099a17cc0408add04462be41ac863300620adc12089cd058a0a8c1728abe858b0b1426642e58b1a15b42cc87770eea1cec249866d0a1e074c78a91cf0ba209fc1db921a8483133456e835904820b167338faf152d0906319858f0be613843ba84930a1e3c5454b8a63157d088e30580310a3e41441f490fa838f19748674081806202040e391950446159c12085670ad20b147d78a84858b3ebc4a6921d03a629e4129c3c309f509067d78a8e844702040188359038e13348ca85f30c721dbc73282231e762b52111c359099a17cc31c876f1cca3e4c79d8ab6836713fc28781b30c25071e0408031002a03a632e8329105243d46c7862c81030d64074825d03be13342f98081038e27142c5905f0ad2159c49382211345071e12e83590ca2164c56c8375042e407c2b385e50f021dbc73f90190efe12fc09b8e8714f225345428a8f22c63a42040c4cd0be609741ac80810f92071a0efc031002a45e2074c3590062005409384cd073a17cc0748375038f26e40e385671f5e268a0e3c6390ede39947c989ac81d313342f983591f6a0adc8ce808186b2262432887c90ace3ebc4f8405b8c16409417a862a806300c4266839d01022b7442e886114c22c1457f86330be615841ac86390eee1dd439d87270e0a016c57c85110b0617f48ab9177092613dc2d1861103d6049415b83c11dfd016e0408b0514c20d640188aff00b6467458284cd0be6158431c8777157e161c2cd87270c16358c79381df0fde0fa410e8dd9152d016e0408b0514c20d6401884cd0be62bfc2b0865f139a162410b919d00b604dc77c8af5157e094c8038a97165a3b42040c031099a0e7404080e915fa296c57985f306b2162c82f8faf12d103a601884cd073a03a452f81db0ac217cc0d8c58520bd03a60408031099a06c456d8af70a22059a040c031099a03a456b8afd14b60d648ce808123f646fc8fe904481d300c426681c714be03a40edc5c91dbe17020e3c031099a06c40e3919d0b81071e8ce839d002a285c2fa87c9139613fc6b1850f07d20bcc0d9c30d1e3e2f120d8c031099a0d64074c5610b0a4112018c0e915ba298401881b120b228620d8caf9160a0d6457f90390eee1c6c39d8abf07861dcc3f681a18a1e3c5454b415f8a423b52074c01501d209740af8a5b149a297c28e858510261e143c0873b0cce21bc0d089e082bf03a400a815f15fa2bcc1ac8f3b0f02199c7bd8a91098e188a0d0ced50a5a143c8b8415f81d2057c57b8adb002a14dc0b3ce911579057e12e85850c9e1e0433387850e4e1cec00a856106b24a54263815f0b0a0c8c296850f03a648bc27c8459101a2a3a0afcf7b036104a630385211332369c31240e9802a03a452d8a4d14be204c3c0866710de0bec4f040e9802a03a456b8afd06b20bec88a808081d3181c0e085c101d22b6c50b86030f9244544e540e98b0a15843289115131226e42fb912e81032bfc52d89c7247e284a02dc5610ca2477421640318c0e0054194898a803f2dc42d04015803e248c040801500b613344838909006203a477c88e911b6164464c40e9869a0a9c074844880b704a400a84cd0102241c2f98909073a007c018849d029e232c02d815f111e11242b48ad90c7222943ba82a31f99057e46589091ffe068445285c10f9222e202dc015099a02040a7890712120d3402d888f06e615a48ce89010b16411202dc34d002a1334040814f119605340a48e5b025224241ce801f006215cc155836b048222e4826805b0f92071c4524129802a0a147d781be818b2e0407e4081818a007c00a82851cb600c40948081055605f477c80a902ea120c8c58b75069217240e44081802a04a401880c5003e3be4142873d03b6057c240817502fa007c00a8285015215cc052822304ae020400d869b00620da40d090df0b5a4612094c0c5002a3be4094824b050a1cf400f8031070e2d7409784830b56059c25e4129825200c400a8285018a007c77c873d03b606cc0548755096a0b142aa8efa858b0a1478d82c5211a1574259822b05c90b162ac8efa8253005400f80c51df20a1401881b301523be4142873d03b609041c1812883b704bc24181da82531d5424084b5058a15b4846855d096604a40418192877317cc7cf9018873b17ec6a242c58b5a473a0e6c393026a12cc2d583f719123e02062c01f1246053c06241b386de0d9406280150062))))) (q (q (q (ReplayFast.packedGroup 6 0x165c40845b58b22118483d92150b46137424e850f032a18ac7cd8b548b432ad40a78a1b12ce17dc2628abb0eee1c447988ef915190cf650d83c106790dee3bb87111e610cf650d897f029e2b4c43f887b002a0cd4589858708c2159477c8af5235e2aa42618f3101260cf4388871317862eac5d8837b0e5e1d5c1c3838907061bdc26c85a317e244045d1458f92f23cc455145898a1e12747694545898a0b9229bc4ff0a1e3aa221fc43f0ec914d60cb8f9685430d641504527978619145e044f7a49a428a276c18d09cb41bc07e44e394a62bb45448ce7137d110e25087830f0e1c143358ea9246e13620d8c1b114e104a6194812886d3110c1b44309899e0c244f444cf86b60d441af8946898f26f442d8a508973143c249c3a920f11246233898308d7136422fc50f08b7127476a43c1878220741af893a8253182409442d785ae3712094d0f50ff23b5c0868128881b14d483c83f30c550e961f48441081a0e940338e62889b113422d817102b62da222dccef02ae2e6a226ccd51a6605945be41b9a2a606e40b8815b16d506e60dc8cd688931124226816d02b63102226ccf918fd112666b8d3d02c23152203cba102e234da109c21318fe34f40b48ba68427496c0b68171169506e60b28b7e80ef2e4c67481571a55004e109858309c21ddc3ba86c70e5200c48b287dd047a481c03b840708fe06e4009442b927610ac515444386be0d84498443f8e2e199c7d6442b8be62aea1a5c9ab12aa0d2c8e88ab085c340a480c901512a10966046816905c209621e0ca2d06b625fa1ceca0506b625721b4ca0f06b625921a5cab306c225521a4ccbb209a35d211ec565051a084c11e433da4121b2477a416386ea1e143c087110dde39fc21485e902c63a2219dc21706ea4122191cd4b175e055c680430986a20d5449c43058be6184217ac21d053a487468d81d30cda2c32172ca231dd24062167c5fb203d0a9e03782af0ff9097678a8a3a839f073c58741dd8a1e41e2048c561098e100422f8f211dea10a404886c4836328a46f889d48343281c8e289b682530e5c68f839a824f2b4c82189b481d30d7c1ac89dc810b198c37a403189c611f42f64015810a3a9400a89230109005604281df0062232c45c8085121223d430180150cb23a3c265888f091212341a787c907d241dc4528d63034102160428a67024d021601888cb0362223c4838909010a2b644524085810a00c448381b1111e15a42248909002a03a4266909511d1021601881b1111e232c48389090ad20854224812711ea180c00a808503ba1e1409b8ef90251077647a890909da23a2094c8e91212240c2c289070c62236c862847310ae153c59689010252197a0d8cedf024f00c448388b9024e07741538ea1111e15a42fb890911ea180c0d841dd824e3be4018890911ea241c45c85b50bee180c46d85670363122c4744127829e04dc0188907117217dc46585b5056e049c86c888e824f00c448388b9119616d40d8812703ba152c45241dd921248fc47a41278062241c4818561024d06c60a78031120e236c2b38137117217dc46585b5056e05240d8905b111d06c6018890711b6159c09390d7225248740ee8286824f00c448488f5120e22e42da85f70c0606c44814031824e4154018412780623a9409382e504ba00c4582896f06c22e4454b8567200e299c55f8a1908023eb43bb87110d8e10ac1d4814f059e3ce44e642cf842639f40db929884bb049c0188ea5029e2bfc54b8b05200e0a9c55f8a1b12de054e77a87110eee4a52093c03114ce054c0188f0902a600c400a814f14360a9c1678adb1412258455585690bee164482f904504ba049c26642cf829e005477c8603029e0b341538a1b059e3ce48fb87850f02199c18282f4859f053c25f84bd0ab61044207834b059e12340818055215a3a0a182d1790e22133480c8abd152a10042b5809308560ea42b6906685eb25b449991591fc90a4e7958efa850f1044207828682a700c47528152850f0a1c01141538062299c01881530bf63a4c266415380620b94121814f23f63be479c81530526193a172ca1b00610b162468f9900aa068c03e41678ac61fba018c16714c200c400a84cb09120ea452084cb0cb2191c74784cd14b624fc8f685650f0a1c447d78a3300c21004049842682cf059c491803084830a8c7918d6303c63d8413f41af8c1606ba0edc36f0611059e01881db02ce3a3c4b7821515fe159455f858715ba132c00a848907d2133431981df04822be427092190e6e39a47d78401152d090657f8863091a358c3058c4b0be2020492e8e6108e6460c5c89155172d059e0188e8f03be479c0188e8f0996005424681db099a077c83b816706ea0b1417281a19f52132c40081a103be0902172c9c7138a26e44d685111d210b168fd801509120fa46b1860b138e249c3f089b9135a02047c98473236a268c830878501262c5c8f741678062059c0efc4cb0675059e01884cb002a12340ed84cd073a41dc0b381df1f52132c40082410343154c32181a084833a3c73b838301fa07648378e7083bf132c00a848d20ee3a3c0ef87451d6a3ae40c291550735077e2ba8e8f1cee0e0c07e906f2281059e305816683b7196401841a1a1f201f20b3c4cb23f612342f88eed1cc23b2415a82c90f0201548438b5281033be42648fd7060a) (q (ReplayFast.packedGroup 6 0x182419481c68553197442985e8843f0d4415b8ab30b22214c4268851002a2ba40d0821f1f0a2b8c79287850f0e1cec393866b0c120aa4261808115150aa623084d909ba12740cc81971daa143c3b18747248216a40f583bf0aca1b1210fc591056e0d440d09115138106861ba82ad2475057e02d80131d26005426290010ede1de473286ed0cd606842c88f3b0c9e17e410f885b02be197415489bb1e9220a424e90b6855319747bb8597008220420afc015002640043ba86db1d26016c10f8a9f0ede1bb442d8e6503420d7c3bc866b0eee1c9c0af825b9e7616442628adf10921584230827d242a1dc477983e7032a06640cb828903f20aa494786c482bf00540098e9300b6068488a90010ede1de433586ed098a131c90a849d02bd087e00a90010ede39940d08f3b0a3a0ca410f8e7b14a1087e800876f1cca164432785f90ef219ac3bb8727098a09f490a850f093a18aa0d0c01520021dbc3768a3f10b626ac88a81a0838f20a46c7862683430054800876f155a399479d405b802a3a4c009805b0c06087c12d8df1059239ec0e38ef9030a20a43f581a0838f00543018df100b60b140e389a6858b197416282a304b22872162c2c5139d0b2600a82c910da0cac583838d03422a821c6c45d15910cae301825b1be244544e842c9802a180c12d8df106a20adc40984610f0a1e0438d873b0e4e39fc12e82c906563be409b833f0a9a248443481a08657164454e89a70786248433684570a82074c055926f0b4d0b2600a88130f0239fc3c287270e361184301825b1be20d4415b85910c0e17c41648ef9026e05240a6833f0a86153492084530a1e0eec8d2850a859344544d3425d90261e1c33587850e4e1c6c3888591098636a44c1883d0fda3e1c7908e751e620f8401d81f9017e128c362425b802a206412d8a6d1cf6147416281a11475096e00a881308c21e143c3866b04b614747488ac90a1e097212dc0151032181c12d80811475096e30387270e22130c2b189831cea059c7908eab1e62143c24e85510ab20a2404689470c4a18ac1c1825a843f0054749801300b6180c5248df1136a087c0e38aca843f204c3c287870e4e19ac10f8a810986124210fc83903431824040405b898a17dc42390010c061dbc732864f0b263cec7c9805b1cf60e3441888291b1e44c202dc669222a26c2009c01500262bc455a8e9314ae35cc0d08ae509c2163402d8aeb123e17dc5468fad14c61ddc4e191ef04b2259a02dc58d08c24024287805b1e2a2a320d0c8550c0e0684575865d0b91068630385f7098a2ad42b0886f0eee1c9c2f8805b151a13240d0405b8b0e1184804850f10de1ddc38884c50ac2490c79883a920f2259a009c01500262b4c02d821f161a247c55482c5856a1c6210fc65d110217a202dc01315a622047498a751ae60054589846100b62c341e182c515523be426487ff029205340c29151079e087c1b9807d1c2e350c826914b0eb9087e4408409081615fc10f42c5961a18cc26187650e32158c2a787170a1e0854387897f0926490a02dce9300262204303805b01033be40c6814d09920ca4040922d075d016e5698015162611842c38a750c6635cc5548473098610042b1805b06e625fc59282150e923bd202dc01514ea016c8df89d880b7158c56984c308c2161c31982170c0e148483c83a907d2467c2858b2b0902016a009d13300250a9677c818505490ad6287913084b30aac32e8599219d04a67ca924280c300542628d73103614741e1843f147a3be42b884c90ffe1dac0a4814d18523864715840906e60894155899d04d2376a009c0130bee00542628e931ae6018409482b7056a09645798979087e2aec10a8aa30ede479477c42b584b221c4579843f1546102c77c84c90afe1ffc3b58149029a102410fc21f0aba167414d914484b317dc262858708c249ac22f9008825317dc2628a6f0a3a49ac21f849d1ef628f2030c0130bee00542628e931ae6181c030812912f22aec3bb87111f7e163a030c0131d263efc03041a1a4d6490424e850f0c4a0b141c1918680c3181c00a85f7098a35cc239806102522cdc55185671f5a1ddc3b787110e361bb49218eab075202348df88710be20ad42628d7313a6165453191c31d9e0b247c38f2f165604dc05583bb096a43fc1d341298bee161c230926b0b124022030c6070bee13145378a3d00c2161c2b0886f24d63fd477990090eee1dd424e82890a1e1c440b386db0c563aac2a88559061a0962009ce93002617b40e3865d0c120ca41958fa10251004e7498a4b056e20ec41f85f7002a13143178d730c1a2b342b091030eee1dbc39386ed03422b1c79f86050a260dcc4af821500260cfc4db81371df22bd45418db3012648c4212861f1755144e88187750db60adc2fb822f0a26132440b4513a2061ddc3938561107620fc2628a831b66426c91887710a2614540cc81970c26098436241a1802a2b347498a4b22061ddc36384c51ae606841b9895f042a3efc5418db308e6024c904915f084a2eac4db861f8512424c83e41a1959a3a4c52591030ede1bb46b9861f1d623be409b81a08c3f00545668e931496440c3bc866b098a15846b9860d1b661dc426c8199032e127c8df8613a2061dbc37687770e4e158415b883b107e219c0d085a705bb3aec16e45ed8cba21042f4c6070b93) (ReplayFast.packedGroup 6 0x28fc5588a7710b626ac03e8aaf1e764654556407d9306119c57d850f09fe2ab2018c01520021dbc376835f14ae0adc03e80311df204dc19f91c30422293c4e14031956a40043bb872700622baa03ec01520022ad452b82b710aa1ddc3938711098a2a3422e84010ace3cc4214842312ce02341d4807d0ae602cc4e18f332252487466580b5081e06dc0d5890b00461b7c07a810f059502ce15b90010ede1bb43bb835f098a18bc10b91c322de057457286df0a3e06dc275407d956a2bac0ee827c80b7415400a85a120021dbc73287770e22016c5118a8914363cc44b1405b802a1684800876f1cca3cec3bb8711098a2ac453b805b155a17ec2b38a1b0c9e25541a5854701260a8c09c842880b72ac48f68aae80631e3c13e402f802a016c0188013005e01f47d78f930f061c143c2873b0e361c442c88603016617d42508ea902be18542878a3b061a37c44d384ff153a0f0c3368a9316ed02ce2c8860314e206c45528df11e623e1c12e897b01563ccc489407d8c06005441c8a49159e0adc1a8812701662b2c151813b150215c420581c7097e12f42a590f9044a0dcc48581cd00f9071e0598acb0b320a8c25081c70a1e13fc2e88ac508b23a9c79d413b81662b2c2cc82a30bea130c0e3850f09fe2b1479d84430275071e0598acb054612842fa8ea90ebe1da4732866b1e761364562813988b2468a017c01500b600c40098139005e41547c987870cd61e0c38287850e22087c2fa84a11d52143c0a78ee11cda15542ac8f2b097e136422c81c6843f2a9450d8f3112f500be32f9055005e12840af8aa1046606a60a78ee1097e3caa0afc4c3061500be2398f930f0a1c6c2c8863112263dc45528b2d1c6a09740178f868273005456780b3159604e42879055002a2a042618a1b027725741ce856d027613ac2748ac5036e0ea479d89710f0904ee2b6905109d60fa48378508827302cc56585f50c063aa43af8e651e76193c562920b05461f0a059c4a10bea204c3c187051d52143c78a8a810123130c4cb405b802600c400a805b0122130c09d4091962a02446b98ad314ea0054059850f027204ee7d78aa88273128422e806109b225fc397871b0e761d94586859705ea182c4ec85050b2a48aa059c2b7094217d475487670ec21da439d8e7f0cd61dcc26c8b0d08ba165c5548eaf1df208448b64091802a024425f84c3208e2aa2048c01515a6128450d814f12fe018477c8aa880c311743a08f3080b700540188ad300262c54250865f1626118419e8faf1ae62aa423984c30ac639547288e211db212040ee83728063004c00a84c50bee00c430188470e5a40043ba876f0db61c147328f931e76193c329859300b6018405984a11d52185426d84d90a1e0c3c188819907ca04e454f809100a21c2c28d41398a3a13fc4c940b3906e2b0c4d982a30a5613fc0f191bf0a5209fc1b98ed701660a02030c5f720021dd4382805b098a0cd403084a11d52185426c830f06ee0f9437b87010a35024641787da80c326cc0a7913f059a0a1c2b68f1a80b7244c5608537136100c600a90010eea1de4335876f0dda1c1439086db0eee1b3c009805b0122057c2cf85f7098a18bc15485ff09423aa430a8f0509b61364287830d061e0c440ca819908b20f9403082b7006204e47d789a90546166410f839282730adc1af91c3027204dc77c882c82732a7c332869d056e0d7c2fb8595042e470c09c813b02aa19844f186df0572126c0d48299078645841384061947a01842b8840b099241b422342a9a0021de4335876f0dda1ddc38d871106be29cc15b82a923860cfc4eb82110a920a8c52789e7154e02ac7c342a9826e3be45538567242d057e2cf835f0bee13143178a4b15a220fc41d82b70bfe128480c87770eea1dbc3bc86cf0db61c8438280310dda19ac75486150a1e0c3c18884db09b2066422c83e50d721a2c37b815f136e03341be82a30b32371c10fd12506e5057e02886ff0cea1a8c33282b706be17dc10b91c3027204ec0aa9037020e198436f849b057206a41e384f3211609c2048c0150026016c04890010eea1de433587050eee1c442fb84c51436053c0af84a11d52136428784591dc239b42aa8559038f255c1c385cc82bf25f477c8f31154d024619a859f06be17dc2628ad1107e20ec2ff84a120321dd43bc87050cd63aa430a84db09b2143c188819908b211b435c8a1b058e104c37b895f235e0de40498ee10d9a2edc1c3895680b717dc00a801320021dd4382805b0122244c2508ea91e0a143c78a8aa28123005400984c50bee0d7c80087770e221c9c3ba87050ef219ac048815f0cbe016c0e386db153e161c2b0846104fa49ac90f87711de60f9c2eb8877032a066414481f90d8a4a3c1cc41c7a0021dbc3ba86db153e0adc3bc866b0dda0d7c2628595238604dc0e3891309423be459b84d8838f40043bc866b0eee1c9c1af85f7098a1584230827d24d6487c3b88ef307ce175c43b819905b9016e26285f720021dd43bc866b0e0a016a0afca7314de292c250926a8123131402d81c70b0e118413e926b02be487c77983e7093a175c4eb887710e621e40fc80911db61c7c55341c79436053c77c858e82bf1654230921f1de60a3450d897c80b72b445668ea9243e143c78a8db280273a4c009805b02be214c52a821f0cba0aa47c28df11382))) (q (q (ReplayFast.packedGroup 6 0x113c747809f1cee24dc4fa834d1456241412e40918026248c00a84a100c20054018801301223a3c265809f236a11cc91280cd899602d41c480b31aca26bc0b88e4c816b132c0be818502f502ce32c84cb071202d462e40618102004c0488ea500c1024600984cb1d1e005404f91b508e602cc3a240618026132c74780150102027c8da84730cb200c403089131ee20244553897d00b7130c02d40918b0e1964301864f0f0a1c440488a39128a130c77a40918c06161c32787870cd61e0473f87850e4e19641a882b70f9209744118951104e08542b2833f2482169c88981371fd6143c148828f07120e0c0dc84df1d863b72030c01309963a3c00a8081013e46d423980310942024427b80cd098611740308e1f1c9a25e41c4861b01d3413462e40cd89421964551846122260e2462e80b51c9a2efc0b88d64816b04bc24285ab1f4502462fa85ff002a12840098081013e3a3c01885910c9e057c04887850f061e1c51b86c70e761c1433592190c22147428780b4813f132c32c8ef90292454404f8063050a040c246409f9df215ec2658479013e466205ad013127a28dc26f84d906b613fc0b8823d132102462ff85f5002a128401885910c9e1e0c3828615061a1844287801309963a3c040865906a20adc3e48091016a11cc8da80cd0d3606bc77540cd8bfe17d400a84a10062164432787830e0a18541878311061a1b6c00984cb091212341f480f520ee0b7c0748029070e0e240668bf117ba08cc4ba40e9899605f40c291b6819b00a41c3838917e22f744d78171046a2ee46b086c4816b19647d740918bfe0d443e482b70bea12842c8864f0f061c1430a83110c22143c36d84cb1d1e19647d78473236a15d4775911309d206dc837838707123b3416f802701ea0c1c0508c5d031a32cc06640819246004a018c0130cb200540188a071406248c2508a011f5e02444f64031802600c432c8015010212fc26181db0c8e3ebc5418a7f145e29f430185f5094203a2040c0130cb23ebc0098031002a020474e8923002611cc2658745236a02ce0c283491605020604084a10bea17fc32d84731d1e132c8da80b3016a28bc53e80e99be2204c4cf87830aea391c3828fe914f502d64cb88351066291449a89591be2024c5d68bc1070e0e241c1846908ca2e6c5c48d1703ee14d2059c47315062b344af8db300b5020632c8a7f12463a3c26584731ee2256c8da805b81262f02018cea5002500be0a7829280270054009802f13f6283c50884c50062016c4ef835905ca2834040891f1415020650789df06b2284426287f50b3e158494a86510eee1dbc3bc89870e4e3994335827d2302096a02dd05500630054009802f13f6284450784c513de159c0188a0b00b6286c4ef83590ca20b944c382591419016e50784c506d202d44984031805e004c5078015142227ec2b3845d0b2213143fa859f0062286c4ef8359207e3bcc32887770ede1de414489870e4e3994335821d1a36096a018ca0f06d2054c498402f80623ebc009802f140a00c4516880300b6287c303808080b71e3c7484031802600bc5028a2d002a00c44f48a0513ee100422e84c30b223e4c5648787143e19ac73a84a1145239ec512856304ba058c19d403193ee28b47c987850e22286c7988938805f004c00a802f0062016c7d790551f261e043338e7f0166247c26289e51fb640fc31d85430bbe45b477c40b3898a3e4c3c3866b242a12747bd405b802a004c0178031098a2024402805b145617fc2f984a101d235cc059901881d328ac26280e9143610aa074c5f3098a12842ff8805101202ce3ba87790e0a19ac754861509b2136c1f281fb08c6065c338405b802a00c402d8a27098a41546b9865d0992389c152837280b7131423090551ae64a543bb87790e4e19ac235827c8063104c2628a070fe21fcc30180311402247c50185f309421cb426c84db08da1d847dd875e80631314018402f802a1314009805b016603a47c987850f021e1c38886670cd600bc4fa85f305ca2aec1ac892d1436276a074c9f91456038e2f992588167131450387f10fe627b450186031fbe17cc25087750e5a136426d870508d211940cb8ea90c2a07ec338405ba266005402d80b31f261e1438887810cce1e1c335802f0e4e131423980e313e6276c1ac8e58805f13142b3802e81c7131450d814f235e253c31e834d1fb21b340a385ef0b6902ce4fc856700b6100400a84c50c5e02cc32e80e31436096415585731ae627ac4c78f730c7a085c7818a2081c7131449d83c1016b0dec81440b393f2159c02d8401002a117440584c5144e11cc2c380b3143635cc7fa863d1de606543bb877905121c4438d87270cd63aac92187651e5e115413e84d9011a0ea451083bb0156143c24e80e30c0e0ff4199862a816724ec1e0815280b7005450389ed0ace016c74989dd01d240fc328876f130a399479d8f8b13fd016e2628a01006339641b080e9143624ba017ceab202a05bc7514013802a004c017803115663ebc02d407d89b2184422c850f1469016e5788aed14461e1439d871b0e2217ec2c88a8b1e623e1c4b280ab143629546f889c1053646fc799827f15c646845744031802600bc02d80311f5e0054800876f1cca131403e8a231e76294c54484e315c247848df896280fb0054800876f0dda39943bb8727098a) (ReplayFast.packedGroup 6 0x197c521407f8ab215548c9909301460d8c03f83830326424c234408380260db404184650aaa156400b80a308ae30b42ad91930882004c154895707060afc61b40838aaa156422b8017185a464c051801306da020c32f8087863a483a041c5550ab611042ac842b12ae0e0c273918d0025005e009836308ae005c041837f070e021c5ae82eb0aaa121c27741ad801603ce079867083332f945c78c47033219c409081251ae106660cc82d281e703cc0908bf9024a2e1c6908d2704da3d02079c1fb03da07cc6bc40c5856215642aa82af0a6217341f891ce810f15642aa8087031a0312041c01700260d8c1b6845701e60b9c17182eb0736120c2f8865f096e004c16880150106064c0bc8487060206b40b4c27f171e2cd42cf8c0302d20f0403b835b078e017415081c880bb065c251805d193a24920b4cc03171e2cd40b481c7045a171410f8dd30ce2084437e422d9b46374433841c78242049469841ada2560f3c1f7895682d307dc2cf8c0302d2171400581ad024a19c41f1810e8017108c0928425001619c20b4cc0303ee05a40d68125052e19c41348c22835b07dc1af8c3117f20a5a0b4c423178e3cf2079c017096e03cc1c18b5c81e7115c009836d06c6005c25b839b057e03cc041c191010503ce00982f1035a1f1c00f81f7002a0d242cf87c50ab215541688b350326071c1df8169045a03cc13f422d83ee167c116807124e62f9c26b8b550b8a0b14495860f102a1f9c1ba887684270244107c4a12139005e795801300120bac17385590aaa0d8c1b68457010e063406285550ab203bc0c7808700260e6c32f825b0426466423885c5002e08b413f80410789005e00b820f0765084e2aa85590cbe096c2cf8013002a06340c7808705a2084c5ee8ec104c205b212dc5590aaa0a52109c65f0b8a1b5a0b6cb35014205b41098291098a02042619260842735fc12d8ba682db101c6fc40a1844a0a5a004c0130eaa063c0c68009070e32ea004c36d0696167c0048213070632ea004c25d19260284134816d03ee002493944698ab615642aa82bf03820c04178827f0b6d119632f8c6488c70e1c5ae429783ee0a5c3ad8312844b0484112445f8fd23ada0b6c0a103ee324c59a825d052e49cc36980730d42278c5af816d17d5115e1b58012889f0a145814447898a28ec5548e9f134d110e2d685b9217510fe2f792548857174c7e185712279109626b8bb102ae340a211cd531a0a055c5d943d981ba0aca191c32319ed089608b8125195907260e482251f2d0f1e1af8c16878349b467943bfa11a37021adc1eb06b505de5e48176875f037c756439d81fa41ac0f2438d87363fbc581425d967a097459841dd9c4e38942688e20808f011c0ee426597aa1a64132826902aa2fba1bdcef9091e0fc423a4379977e055c6844377887242121b4c0270d310d6e0f88d7686370f8c7cb415d86360d6c0ae835f03ee07c46c4435fa4e632fc0398b7282bb34145d9815d19210d6e5f68b3b02ba2f5a1a8c57123310d2e32f8cba8693197c5ae416d82da2d0219ec4d706790cfe1f283e31c950cf68cb8c72865701940349088864734ec0ab8ba482df05bc191431b98e633b40ae8b98861f0c3c5b9817119bd0c3e0ad8165170d052e721814b00450c262fd89a50c290c1e0f78bd085eb334c18d42dd83e607ec6cf42d7804e00ac64b416f82de4834672416f82b205bc5bc42d397fa2e32165c53302ae3362063cd3f196233940af8d6b1abe2e3469480eb0056031c0f681170e190ae615c8de682d305a494b42c998ee34d40b68dec858b2d6c5c542b99bbe303c6eb827719e10ab66048238855315547b442a59b7a36ec6748c0b04ee36e2150c3d907be37ea14ccc6f23e64842149cef105ae31da133cbe7224e099c34742919a7605c45d2428787c60f94702428189a2135469d42718a0243a212ec17102da2cba12dcc3f183109662988f14847b32bc5b18157194508ce30790d4844b0994600421f972e33ac0ab8d2e8423135c67681571731077601380290002319c6349273179d076e01a81c8839b135c1ee83d71c7907261348f96838f009c0128001169e2cbc9398b48836332d426b8ca482c7058c5bd41afa3162dd45ec81c882f7343c4d781571ad9049e2be857b2279035606a8eac81f7049c07d8e4f07c238fa0b4c16916ae055c624416982d205545b9416382c62d1c0ab8c3c82c705a40aa8b6682bf057c6b283df1ab5057e1f183dd1ab9049e1f18126827733d463d8d388237046c8ba813a827345d409c41538612133c1504149824638ca09dcd3b027304740908c5e824f0f741f28e44821f0f641ef8e3a81f70f7c1f38e4081d3361463482d318f1033626b917a816b1a4407d40b3990633ec0ae8ba8813f16648d64081898a2eea030c6750d46278a02dd02d1025004e0408012806300c4638902314d500c60c2913d193d004e00984cb002a018401886591d1e027c5448963236a11cc7b8805a80c300c4009809f00c202460488a7708ce2aba030c013013e11cc74784cb236a01842658745030a03a4581409188c24072030c013013e11cc2658e8f236a00c405a80cd07120e0c1c380b3094a129c62e8bdd091241dc50a83e9198a018426184d3129613945c240618a4e359c664901b0d46042a018c013124600c400a809100261964489846100c2)) (q (ReplayFast.packedGroup 6 0x21e08a81ba81070a747b7407f86d6071203bc035012d01c605e80ac80cf04647a2406382d6217a02ec4c123c1013e168892a808f14744488357121d00fe18e8012807319bc35583ac8063125413b4027824e1932004c039006200240098001007e0afc17b8027200609248a6403980620004004818d035e05d424382f7072e171c8e7403180120004789402781b20bbc0808258803f40d425940179d8a400c07e860b23510026000801300120a8c005c31d0ada400c88480fd0c163cda004c0010b86004a001cbb51c1d00060008189000600041c48381070a004c1b68457069a0b440c3801500160bac00b8483004e002477c8195204611cc00f82131621007e00f84a1129625947fa8954804f121c94c401f92f6256c7fa8950802f069400a818700260b4400b8ccf098a130c57a8ef91aaa2a84540895308c22c4200bcef9053212f2005c00100060e241c0838508ae002c00b81a5002a061c00982d1003e0024264837b042600c200fc1a3030e004c84b85ab0992408c018874b016608e466882f50105005e00083850712000c00581a503460e0422b8d470b3e061c264848f06f6408c1f485d51956139c1fa8201008e057408f8031047236b41568cd10635002e0008fcb091900266888ccd1c0e07546f54003830a000600180011df1000e00183870002004c00482eb05c60b9c00b836d08ae0b440058483096a17c4243865f0b3e16cc00a801f212602a4053800d0326019c038844302f20c041e780fb1b4200e402e804f004e065c69b8cd71a5632fc5f940278072003433a8725004e07246de82a51a5636fc25084ac809f013c338405d805600a464d8d1d09ae366a027c12117f204940e386d11862354a00fc5b30b3e0b445f88b8f003e013c0c881790602279c0b483cf07de368401c8063078201dc191805d0391018e01c8b8f035900e601c80351b16301426b8c06809f16cc00f8b8f17e2167c0c9804f174601dc191814909ae1bf464e9099194d013e2d9801f171e167c1128bf105a246740318037009e0f4413082970362087a031cbf10ce2470437e8211043d013e01d8037198a2ee426b8cc6803f0f4c07d804f003d009e6db87d11f2d007e0af81cd021e0de2005c0010026002417582e3002e47e400580ed16a6009c2f8400b88ae00240008d55002a004c17381b900060e1c226836d0cbe0b440c9800b003e018c03f84c3098a0c3c930808080ff08f423d817b03aa135c67040638b7e445a00fc5570aa60a52005c0010979000e000801300120bac17182e7002e115c1688003049647e40318483096a17c407f8101090e1cd400a8b8f21ee007c03f819102f20c040458be5167206d4623800b074e0f3c1f783d301e501fe0c9879101a60b2c6b5820f018d007e00a90f723f2004c151801f055e03ec1fe82d1233a0f440c983010331018e0008003049635d2013c3010369007e2d885bc8007004c00482e7073500060048013031e0bac173801706da115c00f8027070e12dc32f85710b3e279c0c6801305a212ec0a68eaf185616cc00a83a51cc6165c2d6800d050a266c29f8bdd000213140018281182a37f4134924e800707e465580a1044a3adc13486e10dce089c34e810700061c0c5e88c268003266c0fc8bfb0f9e09a49398297000237fc14381da804f12dc1cd920f004e00545a18b031f4a4202013c4bb1fde0d4200fc0090026063c17582e7002e0db422b913d004e197c1cd865f17ca12dc0c6801305a212ec00a873516062ce4242812f09662e3c2d583d3003d009e009836d00120d8c0c782eb05ce005c22b834d004e0e1c01389e7031a04dc25d85b3002a018c2cf84b7227a004c168807f17ba2fec29f826902d901fe242929880c7130c2234027a27a0e6c25b818d00260b4425d8735002a2ce41c68485025e12cc1a38b8f0b560f4c655801fa46a0b743388117024232c2004c009003e009c264824a804f004c1b6822d00c6007c264859f0012115c8d59093001a004c16880a9014e019c00e801b00e2005414283cb0ada468c8c985991e16300c52183830886046c6d0807f01460cfc043833d1a56314c0138670810f099493980871f2e009c5e940a39b42003409d83130dce3034132829680ff368408d8c03001a01fc19f80a3067a34b2051c0870fa21b446094087852e0da4338407f991e35440aa8d0280c712dc00fc00900fe007c031407f88ae0024009836d0cbe3194883914b089e0052031c457002e00240318e87002e115c004909300fe279c1c18063002606348838065057e03f488482f11d5e140c8be407f80123194043801280c7424c009836d227a02a4053912d0036119405c806300ca019c0098c650706279c224859f1efa0b4400a84b3027214fc14b91a303ca099200fc3871e210026009801f00120db425b8348803f002400f8383096e2d7200fc07f0012005c23184b50b3e004c1cd87c70b662fc40518191003e07dc16881c10602058c5998297023a046c0908f4d18b6099a051c39b0b662fc43e3801f0b3e2f8c041c2d1057e03f4884860b052e0bc40fe826122f901fe25b8008802f004c22b85550ab2005c8c9807f05d6020c21e84ee8107004c03f82e708ae005c79585550ab230b42ad9193088212147e2805321760634077898d078901fe22b80170ab21554051801306da020c25b807f045b) (ReplayFast.packedGroup 6 0xf5c85a84d70d1637ac339848309020b5a00cc0871bda0044090810b19e202346ef803b03ce01b48428de718720f5c06580191ea21ac435491208217042c0c28168821705840468ddf00ca06fc08581851a69042e5ce8cb70186042c24a8deb090631dc68a80f88217004465b811703ce042c6ee86a500261ba487240b780220c348eb8d34811b004418680b701190586008830d016d056e2428c76816f061c1cd408d811a377c0b08011061a104c6f68cb7022e34d4043816919e2056c6078065204e2e7403d81d9016d056e65b81e7017a056c6f28f570d3e30e47a388430fee375c86e8b9c82b732dc075803b03ce12546f588431bae056c242869318ee1a1c62783bd206d05860b0818519e105866ef8189181e32dc075801113c61a8c34690b5000b00146f3409b99e2059403a816a811b377c01d801103ce02345ce8025013634d40c38cb7022e05846f38c6d07ae19d40c286a319e203ac4f141618022026c69a8187196e104c6ef84351bae0f541d0818519e203ac4f18f7f0d3d026e0468b9d0826377c00881e70242030c04d8de7086a210c6eb409b9bbe00ec1eb87070eda33c4343809b21a2063c607409b831e488a046c4131bbe004421c843d1bce375c046809b1a6902366ef8011030e32dc08b808d03123342072c1892445026e09080cb011b079c42140199bda021c62b4011864a3712007c18f19e100160c2806d061a00145ce800f030e32dc67880eb022e079c06f81070d4a1a7c37486bf0d560c4c168832b0f2a104c21d842f086e08bc6eb8395049e09146c18c61002216bc6f7400f830e32dc63b816101f100160028187196e045c0f3806900da037c00c8def040e08046d2800f19e203ac03a804f820e1a9434f86e90cf20c4c1688013027d003e1868187196e060c6078dcf0526003c168925e8033009418681e7030e32dc00c8cf10306303c05d804f18ee3bc40b680f8809f061c65b8037090a497c0278dea803302340c38cb701d604dc11989e31bd61a7c242869518ee08e404d4005861a079c0368187196e375c00c8def07c2001400982d101ca33c40b08165062e37b42418f9081cb00940c38cb7022e00dc0c18c0f017619c2002c3e1004a061c65b811703ce00dc002817319e2060c6078171017603e433880e518ee0b448344173830e32dc0758171996e08cc07c8deb090631da002c187196e045c6f6800501760624607401980d201b406f82011b4a061c65b801901d6039c6788c770306497c6078dcf05a2003a00cc187196e01a403680df040236941038d83022e079c08386a50d821ba40f490e70626098463b82d1020600646e7826d1532303a0b0ccf118ee058411c83771bd905b6168801282d704fc678416981ee34d20b1c3f90401057e1748de882bb432c341909282b7121404d8c7681ef063465b815d1bda005461c80f7031a475c09a9065219103de0af8cb71bda37ac269812302b6475c0438195031e303c05e819d0d661a5407b8c77217a0e620afc2f723ad056e8eb808702be32dc8eb82d102b5057e17c818b1b9e3694607827f04da05220aed1d702b73ad463b90a118ee3db4043cded02b633c4043818d196d021e0ca82c91bda056c67881731b9a42f46e2801305d647fc6c182d102e22e740ae8c0f017a37140908313010e1b9411786b5229630e40cf415da2e6424c009818b1b0608bc1688087196d05561eb83dd1bbe0fa46eb4153841a2c0203bc073006a030c01280771ea101c6134807081df054c077414d9e863e84157413b8ad2049c365823a81230d3c3e4408191b20244545801314ce28c41ac8a85010229dc54682e5057e409454440918cb22a2454685fb029a196c5438f250f0a1c9c747894b11b2207c009836d012228c47f381471342034c6e1850f07623e8a048c8d900260db4168865915122a342fd8a85029a196c5438f250f0a1b1c747894b0aca0d5410a9041063a06dc11d8289012211cc1c98187030a04ea0a6d23d002623620a5cf3b15e502ce2958f23048211bc0d183270165052645788a5113a05241a6814b115205544418357069e22b444d8659248e22ac44f88a3094205344cb41558292227476f889b06a63a3c456414d897e444a0a5c14b124622b20a5c8af1146180c0a587830e0a1f5c4528149029a22ac2508615061a1e04333834d113a3f7c1ab8353113e220c44d82ab00fe04041c981811df105361a6889d0cb2197419488ad072a0d5c1558882829722bc4518f931141052645781491cca052c4558a231141052e0a591331151052e0a48e65115e204c45141498e9a1d7c3b78149115a22bc32c88ab114a17ec3eb84cb12463a3c45485752442491444f89830a1e144427484eb114e41bc305916a829322943eb8f350c7218ec44f855f097e3ee4025cf7b00963fea007c117216609b4370869d0cee003c4f1413b9be633f46e481d51979040618e8016818f04040634139a0b2004a093c5690c71049605488ff0bfe246a077c0ef0c2d047e2f9903c823b1584917411b8c9e3cec30188f6821f15842b388de82030d641b0894481f70d8c7ea40f38ad2159c44440ef8b96221c1a9888481db23241a988b681a70d0c0a540c794e20d544bd40b385460e6a056c8d106ea22aa054c5fb1d29029e2c2859111d9028e1a98f008143164c19d40978b260682045cf431aad)))) (q (q (ReplayFast.packedGroup 6 0x17843a14019802622fa008c0970291003e0008b08801b0d5c216400785d241ba002c021181e003c0108c0f0022379c0038d35001a2e7406180191e8e00146f58065196e045407581570fee104c7b08ddf005b3d2c0264011801a00647a380051bd6019465b80071a6a0184678882b019a12541f48dde801b00146f580071a6a01240108c0f002200146f58065196e12546ef83e91bae00643558f6121d6104c00640118042303c86580110d4e1c240028deb000e34d40328cb7022a018467880cd1bce437421c8dd71bda0f7c26984a880331a7c008c0071a6a019465b8021181e00440074005802a001c69a8005187237b42418021181e001c0c78d7b000e34d40108c0f000a379c0c78cf10196019400c4005800e34d40328cb70042303c002802d025e04d463b8dc501ce4284352869f0d3a1ba434a86b121ce11147378d831b9a45cc5ce4065804206446074021804233c4030c0071a6a12dc07b40499bce135c00a402180ca012409b80ab000e34d46e7819304da369418082f91b8a048403080130042400c17185f080c3001c69a80bd026e02ac0c980491b9e09b46d280670d621aa46e28141000e34d405e8065026e02ac0c980491b9e09b46d280670d6a1b943598f47066e373403091ff24960c4a033c0071a6a0be46e281210335019609b80071a6a02f463b8d7b00ca1a543598e5680cb31dc00386bd1a6901260038d3510d61a2c3508049002232da030c2eb20de08bc127908f173901260308049000e34d443586870d6202f418082f91b8a0484692819b1b9a021c00084830c5101860038d3510d61a1c3588137017a31dc6bd8e56809302ac13f8da5000e34d4435868b0d8607a46c18149004304dc0038d35002631340ac82eb1b99004608a903a800f061c65b8185031233c46078dcf01d600446d2827f04da001c34586a10d86278c85081e91b8a31dc6c182e900260522003c187196e06240c28cf11b9e001c0088da5004237ac0998c0f04da09fc03c8005214a219405880b919a22e744b58de71bbe0fdc23c90c9078643847bb87e28043303c1368119092a40ec6ef86a50d461b0434690a5009233440eb8de709e244aa008c02104c201040c38cb7030a33c40758189181e001400880611bd604cc25990e1173a219434586a113c6371430e806680c300440108007030e32dc24a8ddf03c60f3a008c02104c2001c0c38cb7030a33c40758189181e00446f58119092a377c1f58de719a2438a008c189030a33c46078079030e32dc07583f707da379c6ef90b50d161a243508679027e278c00840218312303c0c28cf1000a01846f5802103ca13c4305806707ee0fcc1f6806480cf04cc0c38cb709664194034402180c237ac0998187196e061467880eb0312303c01b8021034e06ac6c1802903c225046ef80670966419430480699f32004c93e406780f20fdc1f98de71bae42d41d08f5880cb377c6f38dd707423bba030c18519e2061c65b80eb0232097c0038187196e12546ef80611bde04640c28cf101d60624607800507d2375c03283eb1bce21d40fd8dc5020e1a7c33c803f18490196075806503ca041c34f8679233a004c6124065804207841e6406187de09c4280853c809f004c48b4011807e3712006c39f0fa5001e0c38cb7030a33c407580071bd6042434f86790312303c03c8dcf0d5a0514009833720ca00046e64007830a373c0c48c0f000a04cc003800d01be01bc5fb8da504fe09b43ef400d830a06240038005001a010c76b400d8312379c6688187196e06146078ddf057203941eb80af02b5001e1fb83f307da0ae2002c00519e2061405b4005800a34d40c38cb701d601a40328011061a079c036800d000e36647c8400d800a34d40c38cb701d600440f3806d0d021834003ccb7022e434a002c04f000a0034032806d000e10ec75687fd079d001e0308c0f017a013c00280151bce104c0f38c3909ae37b46f5843d1bae0f74241800718ed01860088121009e001400681e7212601846f3807700ce033a03bc0cb086610c46f680871bae135401583dd0f523d42033c00d00da1a0c2cd83ce80c301ec21780d522522a62027c005082604dc0088b9d009e34d417f81210285013e5ce80750022079c0c38cb7022e03ac0274005801a0044032806d00ce303c00284751a6a048409b81e700ca01b46f3808d00c234d45ce82ff00ed00160338c0f17ca0034032806d030e32dc0758005173a0186052801d079500160088005017600940088187196e045c00681e700c202361f283dd1bde14946eb4067826e003400881e721963d845ce8de7004a31b40338d35030e32dc01b811701d6278c34f86a30cf243cc33a809b1bae0f8c6f684811bd5019e0068f611bce432c5ce81e7032232dc0aa844a801b00440368ddf011a042c678800d1a6a061c65b80eb02c21a8c3468067173a062460790b5210a379a033c0250022377c0068d35021633c40c38cb701d60584351868d011a079c0c48c0f017642d40338de7218637aa0b0c18713c632da006c10b1bbe00ec00881e7024200345ce8f83004a030c0b08de707ae3cb20b0c06d00ca079c0088ddf011a042c0068b9d1f06058488b8c0e82c304840b083d700ed058623a8de6803321f465b400d803200440908195021633c40468ddf0076079c03683772196379c607800d002a) (q (ReplayFast.packedGroup 6 0x1ddc3ec82fb118501c630385870ac6167c3888727107a168c1d4850f091e18943158ec91b4e3e6a01dc06100aa05e403880150073158c30180591f261e14393811d03f210042c3871b08aa02fc22983bd00761c4474b84c100a620f4251803880e301843d187a111ea046c732816080c305e402a80350826167c239891d0c6210042c3856311fa180c4098ac900b21e143c0890f0e361c9c303816708aa166c0a4826304d22c9c734403594ca132c1b6836f06ce0d3432c805502f2005401a88d1112a006448d8981015a246c0b48ac9121a15d472340358826167c239865900aa05e400a836706de0db420085870ac6104c01a88d51132230c31982150bea46d47d4838907060e1c5f8809500e201842d340719186226446a84010b0e158c047823500e601c436e8311164647ba04ac5870a2e129492087510e9e1c1473485e10c21023e46a8633162e048a038c89911aa0d3420085870ac6023c11a80730dba1b6438d91ef0dda11542838071163901ce44c828f11aa230c15b85f50c660d3416f80f5104a048c246904f1b822c6201ac4010b0e158c31885fb144601643c287830f021e1c14487110e361c9c39087050cd63a5c22a8453245e02ac01a80bf0a32145c0b885bb0cde19fc35583ad084e01cc04a828d046208d40a48e69163e41bc13f41718bf6129c26f8807022a177424c81708247167c46a8899042a0a3473481490e9e02142d1409d84c6052202ac12311e205d409188f100aa3a3c4454055813a231c479819102f2158c02a818b029101561ba828d00a9062e47981790ac6062c9178193a53a1d3204ec8f30bf6048c47881790ac6286c445836702f602720c8c58511e5062e2878511030313fc475417b851a0162091c8e70ac623cc0bc860300b2204c3c28727023a07e43c3866b0f3a1e6c47484c100b613640648123093e3cb20bcc41318c505d632c88ee82e7235c33688dc82d73e4c0b8411f89fe243a051c4ff11b9021628784ff1dcd00362f98635001a05ac754850f0146047c3f2808482d71d843338fdf11ca04d63068fae801b12842ff860d001a0c143b086671fbe3ebc472400d8a1e0034051c567010b3c54472400d82d6053c46a813708fa11fc2f585f3010a458c44c8215001902160a788d5026e17cc31a87bf0f7a230c176813501463ca41be82190436021208fc5f30c6e17fc25087750e42125c2f986370bfe128408f87750e0a18540fd87790cd61c843df87bd07b612842ff84db0efa3f8426c4135826e053c09a88d482d73be447280e311e5054647f817111f2248c0b888f9226605ac0b888f902a223f446488fb0a9605241ba82cf0f020ce40ba416b911a232447e835702e223e40a8857102e623ec2f9816b024d05ce1ab8069054619747af85390a76042c7b2415191fa02040a8817111f2197447d88f51fbe05ae3b78e651446239a0a8c17111f205442c9858b0292465447b41518ace05c447c88c902d6143c297851f11f602a447b817302922b643d3888d02a222da0b9c56702e622348f8921d116e074c82e873309f105ce2b38357208905ae2b6816b1ebe05220b5cad90f4e223475f88b682d305ac0b440d3828e034a0b8c01501db046c3c086670f0a05cc0a4816b11fa05c445b9039069a39e4076417182361e140b9814902d623f42b085851fce0afc4648edf111a0d5c822817082e7046c0b988c90f0a1c9c2c28a1b111a0a346e192310a1e3c54040417382e623f42b08ad90f4e22340bacedf116d05ce08d87850e4e3a3c4468565051a0194473411b8caa046c0a4837511923c9474980a88237161408d8f2509fe14840544171a04a23ea0b4c78511ce288c0b4416b82d623dc0b887271306020478b8173111905ae393816b09fe436c040417391ce159492081718a2205a20b5c7271e2e22342b288e7249213fa0b4c65911f5058626087fb08ce158c2c2872b0e9a136426e85a70b460f9c09180c903f212aa0adc06511e5056632c801882af118430088cc82ab11743b2847709b105360fe8204829733fc1fc913882770d5c10a813a828b0aa409085ce82873aa48178f3a82832394462888915b2238a09fc3290c12189c1638d4d1e9104d610b80a2807b00f40a640b3807a02ca069c03d01a5031601e80c4824300f48cd410b807a3b5a084c03d054d03de01e825081cf00f429840e5807a082206ac03d05f9033601e8d7c816f00f468f40b1807a0e9a057c03d0811029601e8656813700f4573408d807a0dc2044c03d0111021e01e8bf480f700f439f4023807a008a037c03d00dd01de01e833280db114470d403d807a0c7487a403d802600f202cc58520a5015e409814a80ab427c83840539d4e193a021ce3508a238ba01ec03d0f760154029805700b219643e087b50bf643d4186831d0f3e1e4c3d587a5144617d42508fe280830e041c78b08807b00f4020814f0f2d01063e080430f5e16142b0805500a6015c02c90f506520c743da879306a6411201ec041007a43d48fc838f0716001413f8c090291010e3cf806d0f4a1f0402187ad056a3a42036c7ab0f82010c3d68f3b0f02199c31a8faf0f31010e02180410b2e1432034c5690ca20522033c27d0e3a1fb2032c58724650186590913a8093457c3ac92308043159c2c8862f09823cd43bb876f0e221c6c7328eab1f0e1cc4327925304d6) (ReplayFast.packedGroup 6 0xa6c5e28d6f01de44d40238e310b0a41943008151102601643c284670e763f3c2fe850f076a2382022c3b701ce473a01dc391070a2c2201bc3b7053d00ce0748c84806303bc003402da1de25241ac897e805700ac1ac835512ed00ae4a1836114d9001e0038c8d00c2330c0158007191a018407c8cc28057004c16880b4800f00b400381851a01001e0308cc301d600b40038e2101be00ac01883f700aa041a018c02d000e388406f812b00c2330c712804d1c360fac89583af08ea15c4084402b8d4a1ba40158e25005a001c71080df02560fdc03781e700c2330c02a90970c1a01dc18c8df6805700b40368061198603ac01680071c42037c09580790056011405d80bf175e373404480311c2a0fc421b806f20463afc1954031800e3884016812b011238a435286e90d3e018466180311b6200cc70d83eb00f63ec46fb403389ea00ea018c02d000e388406f812b00c2330c01b8de303fe0fac70d83a10076198c27881a703ca09e41398303049900ae03c806119860464351868d0d3e03ac01680071c42037c0958037214a09840188dcd011238a48578d95040601bc1f883eb1c2a386c01583a100760c1c33184f11b62069c0f2403180c2330c08c868d005a001c71080df025600dc88e8db102c638a41f381f9215e429c8488d951c2a072c5d74007805a018466180331a02001c05c80dd01a2035c0028c1f175e00c4712811907c601442288e1b07d23854033869f0d463d1c346909101320a2c8524067806634040188e2500c2330c08c903a80a3018420e8cc2806300cc680802d000e034406b8b3f175e307c22c84850906385420c8e271a82059422886851c360e7c8664007800e120c7138031183e03040198d0100f2001c0308cc3090a38540288baf02ca431c33d8c2480a300b46a490f8800f001c0288e2500c2330c08c80331a0203ac2438e150062307c43a825e80630624016400780a238940198d01005a04ac0308cc303ce019c5d784871c2a001c7148b011c3600c4036c189183d001e0fd80071bed019e02880670836121c70a406783ce00b40308cc31c4a04640198d0101d604ac0c48e13183e019c6fb82331c521a5c580806c80cf00b41c5800504d207c40de8d9505d2004a028c45903ba0052019c185005b00b46a580331c4a04bc24284831c2a389c00a84d51c42036c02883e107aa38a44258e1a80a300cc712812f005a352c2418e27002a135471080db07ee01bc0f384851c2a00ac03380611986045401b80510df601c420990f10756386c1cf90c080e300cc7128d4b0906389c00a84d51c420fdc842802c800f07e40fa81ef1b9a36546d88249000d00ce0198e151a96121c0388e26806712746a58067005a0184661811507520f7c0198dcd01b201cc03a8df7025a02140a980a51c363e3c24a83a10e4641cc6808413037d021671481f503de36540af8db080cf032c0338e2080eb00b406c81fb03e607b47148d951b6209240d584fd0dc500ce6a580c900e607dc0198df680e7127401680611986352c08a8037214e1a8c00a84d31f1e389c88f8d0106ee03ac1f5804d1c3500ce0f881eb1b2a36c417482da805b01846618d4b022a2ebc06180730906121c7128e1507be00547c780851a0205bc0758075006600b470d4033800a44ac01981f903d638a42808db0806701840198cc280eb01cc24180151f1e38942438e1507be352c5d780c300c2330c08a803701c201d424a8e1b07d6420c1e580e508ea38a41cf8df7082607ec6d54075975e021468080751a96018466180eb02de379434f8679027a0cd40a84085896e01ce6a58e2700e6121470a8d4b1c4e2ebc20f817700c2330c0428d0101d601d482587f6810b352c0618061198604540c7867d183d01ce712807189a60052033c0c9018602f46e68baf183e432c067842f087609d2030c18705ee0e5a02ac111022e01bc1928df680a709a40a4403b809a1aec24a83c88073158c0bc8055006a00ec01c891d123217ec02988d300c20524033922f0e9a39940b540678a1e144408f4061807600d401c8919123a167c02a84010ac60dd483887850dde197c594405394360b1c44b8edb02f6052201cc05300760154030803900ce00642fb80210999019e0298061007601540bc88fb159246744864039807601843d987b100a601540bc8067057e17c42fc84cd0b0e00e4831816080cf0184029803b00aa0064742876f1cca3e4c47d406180a600d4033807100e6090c030407389821fea038c05302f201cc8ce807080e7288c02a40718f0a1e043938667023a3f7c288890080cf3b7c030805500a617cc1178021006a286c2e0406180a601542c385632089014e01a803b00aa05e448d806700a61f9403040538b3e246c2878ee700e22264375805280e31d3c3338e6700e23afc50d82ec80e3467470e40678076246c02a856322ce1d3c3338fdf121101862f985870ac648043bb87110e4e40cc25c85a280a702140a4403b806a01542c3817900c200ec24e8067002a130402985d91e09019e31784010b0e158c48487e511fe05540338f0509b23b6448883bb0bb61cbc28786071f661ca438d8727013900ee030803500aa05e401d87e51212019c03888fe80cf10042c3856308a6019c38b87150a1e1c3c333874d107a10a431e85a7075208dc83c889880e31f941e1891100e2))) (q (q (ReplayFast.packedGroup 6 0x3604f800d1235007e002812b0086007c01d4043865e43b4081401f8256061c1c7801e8047061c002812b212e0fdc03b803b003f18647ba4005801e04ac1c48483000a0614743873c800b002c00f8189030a002c00290f91d0e155c207805b011643345de804300a630ba00fc079003d003e06d8013090a120c07f90f90aa6103c2088023001e0fec27440db81b6061c21f86490001036e173801280eb080c12381d1059a0192001c00300e9019e00180668063000c01840d7800644d206ac003223100f6001803c81a3000c0a040cf800603ba023c003008d03360018d688057000c01540cb800638c205bc003016d0326001915c818f000c3f240c5800645a2061c0030f6d0306001865e817f000c48c40bd80062bb205dc003112d02e600188fc816b000c46940b38006243a058c00311e102b600188e28157000c48a40a580061ee2051c0031449027e001891c813b000c578409b80062c3204cc00315d102560018aca8127000c4e8408f80062b4a046c003155102260018b12810b000c4bf407b800629b2037c003160d0196001837280c7000c053803d021e443a02dc8d7007223b2014c04b111100960148025047e1e2a026c7850f0e1c9c335922f09b2143c8c84049884225e2020c4c9009900d6262863c8037158431b87790cd61ddc393846100ca490493584dd03f20f9c2519226801f006c0078041025e033200cc31d0075003e03780410111000e0ef8013009600d40a480190006003c2fd8049200a014402d888900c6024446240639e12012202dd267009300640248e8f1111012600c88df000600d40a4800f1d4a23141ba91d903be22ca01ac019001e000c025803511120dbc8df829b00c6027c46e88d703a6237c28891b1144500d600780190096000c0ef80510bea005401a865b0ade484c059850f11ba050c040403580060064025800f11be00d42b285850326318c2d140358a1e144405140199d4a006401a84e1002a15d4001800f0bf6132c74789231cee491444988cf0cd23d3c0488e470291006600c8003001e00d4491856b0c62233c05388ed042a10047358a2280333a3c49180351125003e0078049006a0062024c923001e245a013c48316b9003e32c800f0002444a007c00f0c8a190473b40198aea1f54025801311c9000e02580030cb2021432d8913006a2382001c027000619640b6801906da021432d8913099a299c18e81c10bf2182c024846704f6016c529851d1592291a02dc4670ac6016c144805880b7130c1c98195030e408c02d807b12c5012632c816d0032009c024827b12a1012632c80850cb6244c001802702da00641b6808110261e1436381c10c162a6c2708a6714720c7480181b70b0a15941aa8215245208ec1ff82890726132c87c40278cb205b49238018800719640b68019248e19640b6801906da000c09b817c80071964042865b1226133455384671d4a29cc0b6801906da000c13d8aa712fa0d540498cfd225a2db2001c659010a196c48984cd154e130c0b6801906da0c7480181c10c162c2c2c1818d01fa3c6402484cb030a009c0014049810a19647528a7302da00641b6865b12261334130837d0dee1b9413d8aa7227a25f41aa8093042a2e7c02481f706290216042800f8cb2003a042c65912460214489408b97d2005203dc35501262d845cf807b1729022616181c2810b00e478688e080f7045c22f405d8c12022c296402180ba0082038c55b045608a40584041863e0c84037400780820e3c03d8a1b0702001c18e800b064a01c40428d6880e30e040028131028a15cc0388257011a052c11185991e3205240678c08810b01ec18e80510bea0c340d280d5010a0edc83c40858b0a143c325407b80f60e04003407b80160014192834d063a0144077807b1d0639b40368e7922fe060c0a48bdb04d20b645ff407f8096239203dc007064a0c7450d8e8300da45fc64a82d91b2d01e604d85d480eb012c44b84c1111101ce009805080e30e041c78c332406048489c406d9d6a3e6c0788344801300b400580088087010c61040678cbe001a025c4c90095018682c805080973ee42bb804a80ab17cc3c187810e0a199c7ef846c80a301444608055116600e449188bc80ab0144460813502b1014645b8051116a230c00a8f930f0a1c4402a88b301c6159c26092431f2a006202ac051123e3eba028c8bd007222cc82a88b5117a005423088c3007222cc2b0863511620154077806102923ac402888ba80c3158446183750f1e1f3202ac8c30ac2164482286510032052402a911511750156461856100a31e3c0ab404d881603dc2588f7a807b238c01c891480630dcc018402b805635ba01dc39500160e5a01bc4af096201ba016c3290cba182401e4017881a41ba005c18707220e14003838b0512068c0058013002e03f488490652082074c3058f1905460a6c01d80c7005600b401b851d0a2217f477287510f061f2c40985650ac2259201bc35906aa25944b988131dfa17f200bc38507223f9c7e38fc105820cb406283d88017061c1c883850716044c00b8b090015005e1a18e790739002e0c3811302160e2c07e801507220e14003804d00160aac00b805103ca148c01b405181fa30740f081ab0af1005e03f80168017044c1c280dd01de002c159404d830e0e2c07e81d307220e1400382890546) (ReplayFast.packedGroup 6 0x3aa428786d709da01d2010c007005a002400ec015001a23fa008c0070012000a003c0110002001c04f8007002200740008027004a2b741a685f324e21ddc39380210512056a013c0011235009600a8011000e0004006401d8002245a003c011003a001c00080ab122617cc000834d11f2011c449401d80220004144834d0b0a00540038003024a032c1b180510c9e01643c084610cce40e40584011803a0e1c1a6813f004a004c0398065016a0adc14d8010804b0e1c09f837f001641947f8805d0006063406c80271ae9007600a838706fe3d8c00e9059009d007600e80218ac21594042836b0026027a00ec289003a0e1c79f8f5b0b4900763a7874d0e2a007404d8021013a1d9404740218082023200ec667069a4a5401a807e802f053c001400786ca115c0014005802e000c00281871c6d00160038005002e000c07d800b02661a0434d90c90b560fcc0c3801d071240d46219057011500761f683f300a2034c0a38343003a3e0486f80af1912022c16a4017830e004c8328013000a001c000900e800f005c340838f00160e0481a801500ce00fc1c08007030a39b200bc1a5066200da001c151002e000c00680148007005c010865d122e005400180b50072239478a891711e6027c287827d0ea21d3c77286670ee6440c48881cf00a1008600b809f000602d489983290c12008c48b803b00a2440c3bb873b0042244430285831e86189c7d080b70a1e3d9427c818714b900861948f62802f02d40109133002e009415f805106a6180c0208062804b40940104017816a00a4001802100a218241948603002e03f4082810d030e00940a487c9069a0e4c2068086804b44cc0558585237e02c40598e910786143c22d8b76802f014415b91330156180c0e98017069a410c0128148802f074c02885850c120ca440987850d9e00c41c981a3030e3dd400b80330746446c12a8375029208740ae8282802f07f400b810a80630a2414d826f029100a682c80218c0602d4010814906ea164c77687870cd61e0473f87830e0a085c0018015005215cc155803100a21f248068341069a032409b84a10bea185477c830d015a0e4c0ca84df08ba02c2018c36b12520c7402981008053180c01081490006030401180b500a21f2406680810191008e1b580188043000c10e829b004615cc2cc8083004201441b58c51238d00860148023002a000c05a91bf0bee0d4c10e8603004223ac2c58a4f20be159c46b40218bee48740e98f9300421e1439d854b02e500a60018023243a074c012c0b1237e094c0594023800602d405380c11dee1e04333802500a200a48df802280534174025810e804b49e40014023815601e405f401b809602b2001c0150046000c00d8125018200c4012809f01ae01fc48d8917094201c41dc814903663b9a012c01b0006008c00a80b5004a0d5c02685f3122602f472c40258046006c0608031000602fc0558079036601da00dc01b0046010401e401b805202d4001821500460d5c2b481270eee1b1c012804d00fe02d402689170f7e005400d88f2809b0d5c023c1270ede39942b486030916204c476402980460184025803c8007008c00a80bb112622642b088130052000c23387fb1cb2225402680ce8047005405a86332266049402380550186029404f80bb017e08542508069009602b4011814900da143c308875f1cca3e4c058406d8ad644cc05f84a109fe02cc270858b1e761e143c187870d8e1c14335856d0dae01f40db8417047d008e2b584a106ea164c7db80912086008c05083090f0617ac15e82bb0ebe100c20287211d52198c3be81fb250d01a625085dd0bbe17d404b8051029206cc0624055808e44cc0928015016a015448d889500d201b42fb8051036624342c58e5d017b012c05e406d8ad244cc24588ee80ab011c8998125002a02d400684a10be6012c079865120be18e424581490b161dd438283050a1e0602023d133024a167c00a80b501aa033c0368357112a1e343c58e53000600a42f9872d0616136426d8055233a3cec023406d819e035405a863301760854063804b015a46742b580b30b1601b420080b0818f005489980bf0942033c06a8125233a03160598f3b0f061c8424b83c3016101fe063807e817b1304470400f8bee003a05ac01511aa02d405e88d1118e012c20a88c4817b231c05a804b118a159c06284c1017a164432787850e2204a2062c60302a102f605e88ce80c317dc030408181020d4c05ec04b00722312040c0b505a2033c04080b3056e46fc0a4809f23d21e0473f820b026e167c77c803c810317d40628081069a18342cf830d018200ea040c51105e501e6059851101723a4405840778bf60524146856500ee143c6e18c3b0e9e0dd43338079016901de03b814880f33a148ce88b080ef08bc01c8f1501a101c6146809f11aa17cc09d81b71d1600e4472406d8bce178c7834053830e0e4a00fc01f11f5010e53380128047085c1ba85930bc9007e00a8aef0026010c529801f0ede39940114043802602f426280430f02199c8158fc712c5010e57780239e764674570401f91f602f42628359205640544b182210101003e79a8e85005100160d2801f0046003c00a80050016121409584b3090616ac1f6804300ce030401d8007028e01c4763806c800f05440068007063a0322021cc8921f1)) (q (ReplayFast.packedGroup 4 0x5e00180171436003c4468569003e17cc00e80a90916239a007c003001a001c00e800f1dee3cec7c985810b26052402f81e311d5003e00187810cce003c011ca6700a1003e0018a1b001e005200ec00d000a007200bc005001b00340d48002801b000c5338051001a005407688130f02199c3ec80170005003600188ff002a008c09f800c8047000c533800b1d26006200bd055002d004618e80108043409400540198026000a002d133000900260048004802f167c01e4007800e0012004c06b0089001600c8015063a0afc5338009233a40940e080031226030400b84c500460044180802b00960b840ca80050ede1de473286af004203d4178848f029a0edc0854021801213140bf80490a8a015c55740198026000c00c8e931225006600485f3002a000c47c84a120aa237c782805a801302ac04480990c0600640048093008601ec6f880a3057e0c748ce90251e32000480140198156004c00bc31d057e3d9c07e818701820042004c0ab002e002406080010031005e04c8009036601bc296808903a613ec1e180948013004c0554007800e00840048016804300247368002802300ec003839a8017167c06040078022008400382a3055600b4004838706fe002c805801500a205242c980a90c9e1e0c3c087050cce003c05f85f50172) (ReplayFast.packedGroup 2 0x1800100260c748208005030e069401d9065029a002c004810a800b0004009831d00220e4c006800680030014000813f0c12070400c40058272002c002400d857e0082002c0050001000e001800f0036003c0068005017e005405c84a1013e00bc05884bf0615003e0018a1b001e223400b835d0045))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25943 : (runProg 6 (evenMask 217) (s25943,get4 s25943 0) p25943).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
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
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [5, 39] [48] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 39] [48] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 39] [48] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h64 h78 h79 h91 h96 h106 h109 h111 h114
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u95 := (R u96 (R u91 (R u79 Z1585 79) 91) 96)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u47 := (R u111 Z2401 111)
  have u112 := (R u111 (R u109 (R u79 Z2431 79) 109) 111)
  have u107 := (R u111 (R u109 (R u79 Z2440 79) 109) 111)
  have u103 := (R u111 (R u109 (R u79 Z2442 79) 109) 111)
  have u127 := (R u111 (R u109 (R u79 Z2443 79) 109) 111)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s25943 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4306,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1006 68),(R Z5369 u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1874 53),Z6960,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z3010 57),(R Z7722 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4732 u127 127),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1177 u95 95),(R Z5661 u103 103),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u106 Z2173 106),Z7126,(R u106 Z2173 106),(R u106 Z2173 106)⟩,Z3376⟩,⟨⟨(R u106 Z482 106),(R (R Z4884 u78 78) u112 112),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u91 Z1387 91),(R Z5850 u112 112),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2649,(R Z7361 u64 64),Z2649,Z2649⟩,Z3635⟩,⟨⟨(R u79 Z732 79),Z5194,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u96 Z1644 96),Z6783,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2806,Z7510,Z2806,Z2806⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4498,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1058 117),(R Z5411 u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1944,(R (R Z7008 u64 64) u95 95),Z1944,Z1944⟩,⟨Z3097,(R Z7758 u64 64),Z3097,Z3097⟩⟩,⟨⟨Z270,(R (R Z4773 u78 78) u103 103),Z270,Z270⟩,⟨(R u96 Z1216 96),Z5703,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2248,(R Z7172 u64 64),Z2248,Z2248⟩,Z3425⟩,⟨⟨(R u4 Z563 4),Z5059,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1423 91),Z6469,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u114 Z2694 114),Z7406,(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3719⟩,⟨⟨(R Z784 u32 32),(R Z5249 u107 107),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u1 Z1663 1),(R Z6830 u95 95),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2878,Z7567,Z2878,Z2878⟩,(R (R Z4013 u78 78) u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4552 u103 103) u127 127),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1107,(R (R Z5535 u103 103) u112 112),Z1107,Z1107⟩,⟨Z1971,Z7057,Z1971,Z1971⟩,⟨Z3198,Z7806,Z3198,Z3198⟩⟩,⟨⟨(R u4 Z341 4),(R Z4797 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1268 121),(R Z5743 u103 103),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2362,Z7255,Z2362,Z2362⟩,Z3498⟩,⟨⟨(R (R Z622 u15 15) u45 45),Z5110,(R (R Z622 u15 15) u45 45),(R (R Z622 u15 15) u45 45)⟩,⟨Z1473,Z6731,Z1473,Z1473⟩,⟨(R u53 Z2724 53),(R Z7444 u95 95),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3800⟩,⟨⟨(R Z890 u50 50),(R Z5283 u107 107),(R Z890 u50 50),(R Z890 u50 50)⟩,⟨Z1773,Z6870,Z1773,Z1773⟩,⟨Z2900,Z7639,Z2900,Z2900⟩,(R (R Z4048 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4671 u112 112) u127 127),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1129,(R (R Z5571 u112 112) u127 127),Z1129,Z1129⟩,⟨Z2038,Z7078,Z2038,Z2038⟩,Z3317⟩,⟨⟨(R u68 Z379 68),(R Z4846 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1314,(R Z5808 u107 107),Z1314,Z1314⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7303,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3581⟩,⟨⟨Z659,(R (R Z5158 u107 107) u112 112),Z659,Z659⟩,⟨Z1520,Z6754,Z1520,Z1520⟩,⟨(R u53 Z2755 53),Z7468,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3859⟩,⟨⟨(R u91 Z958 91),(R Z5333 u112 112),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1834 4),Z6910,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 Z2920 57),Z7673,(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R Z4228 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4311 u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1013 68),(R (R Z5383 u107 107) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1903 117),(R Z6970 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7729 u64 64),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4756 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1182,(R Z5677 u107 107),Z1182,Z1182⟩,⟨(R (R u106 (R Z2183 u105 105) 106) u122 122),Z7133,(R (R u106 (R Z2183 u105 105) 106) u122 122),(R (R u106 (R Z2183 u105 105) 106) u122 122)⟩,Z3384⟩,⟨⟨(R Z515 u15 15),(R (R (R Z4888 u78 78) u112 112) u127 127),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R u91 Z1392 91) u95 95),(R Z5865 u127 127),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨(R Z2662 u113 113),Z7383,(R Z2662 u113 113),(R Z2662 u113 113)⟩,Z3651⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R Z5201 u112 112),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨(R u96 Z1648 96),Z6789,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u53 Z2810 53),Z7517,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3886⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4506,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1067 117),Z5415,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1948,Z7018,Z1948,Z1948⟩,⟨(R Z3101 u122 122),(R Z7768 u64 64),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4780 u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u96 Z1222 96),(R Z5707 u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2264 u42 42),(R Z7193 u95 95),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3441⟩,⟨⟨(R u68 Z581 68),Z5070,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R (R Z6597 u64 64) u95 95),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2698,(R Z7422 u64 64),Z2698,Z2698⟩,Z3756⟩,⟨⟨(R u1 Z814 1),(R Z5257 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,(R Z6838 u64 64),Z1712,Z1712⟩,⟨(R Z2884 u64 64),Z7582,(R Z2884 u64 64),(R Z2884 u64 64)⟩,(R (R Z4023 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4603 u107 107),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1114,(R Z5540 u103 103),Z1114,Z1114⟩,⟨Z1975,Z7063,Z1975,Z1975⟩,⟨(R (R Z3206 u122 122) u125 125),Z7823,(R (R Z3206 u122 122) u125 125),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4817 u78 78) u107 107),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5747 u103 103),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u109 (R u106 Z2379 106) 109),Z7279,(R u109 (R u106 Z2379 106) 109),(R u109 (R u106 Z2379 106) 109)⟩,Z3533⟩,⟨⟨(R u109 (R u79 Z638 79) 109),(R Z5114 u127 127),(R u109 (R u79 Z638 79) 109),(R u109 (R u79 Z638 79) 109)⟩,⟨(R Z1498 u125 125),Z6736,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u53 Z2729 53),Z7449,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3808⟩,⟨⟨(R u114 Z899 114),(R Z5295 u112 112),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1789,(R Z6880 u64 64),Z1789,Z1789⟩,⟨Z2904,Z7646,Z2904,Z2904⟩,(R Z4162 u112 112)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4704,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1137,(R Z5580 u127 127),Z1137,Z1137⟩,⟨Z2045,(R Z7086 u95 95),Z2045,Z2045⟩,Z3335⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4852 u78 78) u103 103) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1328,(R Z5812 u107 107),Z1328,Z1328⟩,⟨(R (R u114 (R Z2607 u113 113) 114) u122 122),Z7332,(R (R u114 (R Z2607 u113 113) 114) u122 122),(R (R u114 (R Z2607 u113 113) 114) u122 122)⟩,Z3586⟩,⟨⟨Z663,(R Z5174 u112 112),Z663,Z663⟩,⟨Z1535,Z6767,Z1535,Z1535⟩,⟨(R u53 Z2762 53),Z7477,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3863⟩,⟨⟨(R u4 Z973 4),Z5338,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1848 68),Z6919,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 Z2927 57),Z7678,(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z4246⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4401,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1023,(R (R Z5389 u107 107) u127 127),Z1023,Z1023⟩,⟨(R u117 (R u109 Z1917 109) 117),Z6982,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R Z3073 u64 64),(R Z7739 u95 95),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z243,(R Z4763 u78 78),Z243,Z243⟩,⟨Z1198,(R Z5689 u112 112),Z1198,Z1198⟩,⟨(R (R u106 (R Z2187 u105 105) 106) u122 122),(R Z7140 u95 95),(R (R u106 (R Z2187 u105 105) 106) u122 122),(R (R u106 (R Z2187 u105 105) 106) u122 122)⟩,Z3390⟩,⟨⟨Z546,(R (R Z4897 u78 78) u127 127),Z546,Z546⟩,⟨Z1410,(R Z5870 u127 127),Z1410,Z1410⟩,⟨Z2671,(R Z7391 u64 64),Z2671,Z2671⟩,Z3675⟩,⟨⟨(R u111 (R u79 Z749 79) 111),Z5223,(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨(R u96 Z1652 96),(R Z6809 u95 95),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u53 Z2820 53),Z7525,(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R Z3984 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4536 u103 103),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1079,(R Z5523 u107 107),Z1079,Z1079⟩,⟨Z1957,Z7027,Z1957,Z1957⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7782 u95 95),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z307 u15 15),(R Z4785 u78 78),(R Z307 u15 15),(R Z307 u15 15)⟩,⟨(R u96 Z1228 96),(R (R Z5722 u103 103) u107 107),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u106 Z2284 106),(R Z7201 u64 64),(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3469⟩,⟨⟨(R u68 Z589 68),(R Z5079 u107 107),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1438 96),Z6716,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u114 Z2704 114),Z7429,(R u114 Z2704 114),(R u114 Z2704 114)⟩,Z3762⟩,⟨⟨(R u65 Z849 65),(R Z5264 u103 103),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u114 (R u106 Z1746 106) 114),(R Z6850 u95 95),(R u114 (R u106 Z1746 106) 114),(R u114 (R u106 Z1746 106) 114)⟩,⟨Z2892,(R Z7596 u64 64),Z2892,Z2892⟩,(R Z4037 u78 78)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4615 u107 107),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1120,(R Z5555 u107 107),Z1120,Z1120⟩,⟨Z1984,Z7069,Z1984,Z1984⟩,⟨(R Z3233 u64 64),(R Z7836 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4823 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1288,(R (R Z5751 u103 103) u127 127),Z1288,Z1288⟩,⟨Z2465,(R Z7292 u64 64),Z2465,Z2465⟩,Z3545⟩,⟨⟨(R u109 Z644 109),Z5135,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1506,Z6740,Z1506,Z1506⟩,⟨(R u117 Z2737 117),(R Z7455 u95 95),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3828⟩,⟨⟨Z911,Z5308,Z911,Z911⟩,⟨(R (R Z1817 u103 103) u107 107),Z6888,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2908,Z7660,Z2908,Z2908⟩,Z4182⟩⟩,⟨⟨⟨Z175,(R Z4720 u127 127),Z175,Z175⟩,⟨Z1152,Z5584,Z1152,Z1152⟩,⟨Z2072,Z7112,Z2072,Z2072⟩,Z3352⟩,⟨⟨(R u65 Z421 65),(R (R Z4857 u78 78) u103 103),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1338 u122 122),(R (R Z5816 u107 107) u127 127),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2613,(R Z7342 u64 64),Z2613,Z2613⟩,Z3594⟩,⟨⟨Z667,Z5183,Z667,Z667⟩,⟨Z1544,Z6773,Z1544,Z1544⟩,⟨(R u117 Z2782 117),(R Z7482 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3874⟩,⟨⟨(R u4 Z982 4),(R Z5356 u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1857 68),Z6934,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u125 125),(R Z7688 u95 95),(R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u125 125),(R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u125 125)⟩,(R Z4269 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4416,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1041 53),(R (R Z5402 u112 112) u127 127),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1935,Z6988,Z1935,Z1935⟩,⟨Z3084,Z7750,Z3084,Z3084⟩⟩,⟨⟨Z251,(R (R Z4767 u78 78) u127 127),Z251,Z251⟩,⟨(R Z1208 u32 32),Z5698,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2212 u47 47),Z7154,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3417⟩,⟨⟨(R u4 Z555 4),(R Z4901 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1419 u27 27) u32 32),Z6209,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2684,Z7400,Z2684,Z2684⟩,Z3683⟩,⟨⟨Z773,Z5232,Z773,Z773⟩,⟨(R u96 (R Z1656 u95 95) 96),Z6824,(R u96 (R Z1656 u95 95) 96),(R u96 (R Z1656 u95 95) 96)⟩,⟨(R u117 Z2836 117),Z7540,(R u117 Z2836 117),(R u117 Z2836 117)⟩,(R Z4004 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4548 u103 103),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1093,Z5529,Z1093,Z1093⟩,⟨Z1965,(R Z7052 u64 64),Z1965,Z1965⟩,⟨(R Z3180 u64 64),(R (R Z7793 u64 64) u95 95),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z334,(R (R Z4792 u78 78) u112 112),Z334,Z334⟩,⟨(R u57 Z1244 57),(R (R Z5734 u103 103) u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u109 Z2330 109),Z7244,(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3489⟩,⟨⟨Z605,Z5086,Z605,Z605⟩,⟨Z1469,Z6725,Z1469,Z1469⟩,⟨Z2709,Z7438,Z2709,Z2709⟩,Z3787⟩,⟨⟨Z869,(R (R Z5278 u107 107) u112 112),Z869,Z869⟩,⟨(R u114 (R u106 Z1755 106) 114),(R Z6862 u64 64),(R u114 (R u106 Z1755 106) 114),(R u114 (R u106 Z1755 106) 114)⟩,⟨Z2896,Z7635,Z2896,Z2896⟩,(R Z4043 u78 78)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4660 u112 112),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1125,(R Z5567 u112 112),Z1125,Z1125⟩,⟨Z2030,(R Z7073 u95 95),Z2030,Z2030⟩,⟨(R u96 Z3303 96),(R Z7845 u64 64),(R u96 Z3303 96),(R u96 Z3303 96)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4840 u78 78) u107 107),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1305,(R (R Z5799 u107 107) u112 112),Z1305,Z1305⟩,⟨(R (R Z2475 u47 47) u64 64),Z7297,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,Z3563⟩,⟨⟨Z655,(R Z5144 u103 103),Z655,Z655⟩,⟨Z1510,Z6744,Z1510,Z1510⟩,⟨(R u117 Z2745 117),(R (R Z7460 u64 64) u95 95),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3832⟩,⟨⟨(R u91 Z948 91),(R Z5312 u127 127),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1827 4),Z6897,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 Z2914 57),Z7667,(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z4206⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4728 u127 127),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1162,(R (R Z5656 u103 103) u112 112),Z1162,Z1162⟩,⟨(R (R Z2081 u103 103) u112 112),(R Z7119 u95 95),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,Z3359⟩,⟨⟨(R Z462 u42 42),(R (R Z4872 u78 78) u107 107),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u91 Z1375 91),(R (R Z5846 u112 112) u127 127),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2635,Z7349,Z2635,Z2635⟩,Z3610⟩,⟨⟨Z671,(R Z5189 u127 127),Z671,Z671⟩,⟨(R (R (R Z1576 u15 15) u27 27) u32 32),(R Z6778 u64 64),(R (R (R Z1576 u15 15) u27 27) u32 32),(R (R (R Z1576 u15 15) u27 27) u32 32)⟩,⟨(R u117 (R u114 Z2786 114) 117),Z7499,(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩,Z3878⟩,⟨⟨(R u4 Z989 4),(R Z5362 u127 127),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1863 68),Z6941,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2999,(R Z7701 u95 95),Z2999,Z2999⟩,(R Z4286 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4308,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1008 68),(R Z5370 u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1877 53),Z6964,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u57 Z3011 57),Z7723,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4751 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1179 u95 95),(R (R Z5662 u103 103) u127 127),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u106 Z2175 106),(R Z7127 u64 64),(R u106 Z2175 106),(R u106 Z2175 106)⟩,Z3378⟩,⟨⟨(R Z487 u78 78),(R (R Z4885 u78 78) u112 112),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R u91 Z1388 91) u95 95),(R (R Z5851 u112 112) u127 127),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z2657,(R Z7364 u95 95),Z2657,Z2657⟩,Z3637⟩,⟨⟨(R u79 Z733 79),Z5196,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u96 Z1645 96),(R Z6784 u95 95),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u53 Z2807 53),(R Z7511 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4501,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1059 117),Z5412,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1945,Z7009,Z1945,Z1945⟩,⟨Z3098,Z7759,Z3098,Z3098⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4775 u78 78) u107 107),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u96 Z1217 96),(R Z5704 u127 127),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2249,Z7184,Z2249,Z2249⟩,Z3427⟩,⟨⟨(R u4 Z564 4),Z5061,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1424 91),Z6509,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u114 Z2695 114),Z7412,(R u114 Z2695 114),(R u114 Z2695 114)⟩,Z3725⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z5251 u112 112),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u65 Z1689 65),Z6833,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2880 u64 64),Z7576,(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R (R Z4015 u78 78) u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4594 u107 107) u112 112),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1108,(R Z5537 u103 103),Z1108,Z1108⟩,⟨Z1972,Z7058,Z1972,Z1972⟩,⟨Z3199,(R Z7807 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4798 u78 78) u127 127),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1270 121),(R Z5744 u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2363,(R Z7256 u64 64),Z2363,Z2363⟩,Z3501⟩,⟨⟨(R (R Z623 u15 15) u45 45),Z5111,(R (R Z623 u15 15) u45 45),(R (R Z623 u15 15) u45 45)⟩,⟨(R (R Z1495 u95 95) u125 125),Z6732,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R u53 Z2725 53),Z7446,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3801⟩,⟨⟨Z892,(R (R Z5284 u107 107) u127 127),Z892,Z892⟩,⟨Z1782,(R Z6873 u64 64),Z1782,Z1782⟩,⟨Z2901,Z7641,Z2901,Z2901⟩,Z4126⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4672 u112 112) u127 127),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1132,Z5577,Z1132,Z1132⟩,⟨Z2039,Z7080,Z2039,Z2039⟩,Z3319⟩,⟨⟨Z384,(R Z4847 u78 78),Z384,Z384⟩,⟨Z1320,(R Z5809 u107 107),Z1320,Z1320⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7305,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3582⟩,⟨⟨Z660,(R Z5162 u107 107),Z660,Z660⟩,⟨(R u96 Z1527 96),Z6760,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u53 Z2756 53),Z7469,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3860⟩,⟨⟨(R u91 Z961 91),Z5335,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1836 4),Z6915,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 Z2921 57),Z7674,(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z4236⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4312 u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1015 68),(R Z5386 u107 107),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 (R u109 Z1905 109) 117),Z6971,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7734 u95 95),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z225,(R (R Z4757 u78 78) u103 103),Z225,Z225⟩,⟨Z1183,(R Z5678 u107 107),Z1183,Z1183⟩,⟨(R u106 (R Z2184 u105 105) 106),Z7135,(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,Z3385⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4894 u78 78),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R (R u91 Z1393 91) u95 95),(R Z5867 u127 127),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨(R Z2663 u113 113),Z7384,(R Z2663 u113 113),(R Z2663 u113 113)⟩,Z3665⟩,⟨⟨(R u79 Z742 79),Z5205,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u96 Z1649 96),Z6791,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u53 Z2817 53),Z7518,(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z3977 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4510 u127 127),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5416 u127 127),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1949,Z7020,Z1949,Z1949⟩,⟨(R Z3102 u122 122),(R Z7778 u95 95),(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨Z281,(R Z4781 u78 78),Z281,Z281⟩,⟨(R u96 Z1223 96),(R (R (R Z5718 u103 103) u107 107) u112 112),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2266 u42 42),Z7195,(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3443⟩,⟨⟨(R u68 Z583 68),Z5074,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1429 91),Z6657,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2699,Z7423,Z2699,Z2699⟩,Z3758⟩,⟨⟨(R u65 Z840 65),(R (R Z5259 u103 103) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1734 u42 42),Z6842,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2885 u64 64),Z7586,(R Z2885 u64 64),(R Z2885 u64 64)⟩,(R (R Z4024 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4606 u107 107),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1116,(R (R Z5541 u103 103) u127 127),Z1116,Z1116⟩,⟨Z1976,Z7064,Z1976,Z1976⟩,⟨(R Z3208 u125 125),Z7825,(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4819 u78 78) u112 112),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5748 u103 103),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u109 (R u106 Z2380 106) 109),(R Z7282 u64 64),(R u109 (R u106 Z2380 106) 109),(R u109 (R u106 Z2380 106) 109)⟩,Z3534⟩,⟨⟨(R u79 Z639 79),(R Z5129 u107 107),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R (R Z1499 u95 95) u125 125),Z6737,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u53 Z2732 53),(R Z7452 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3823⟩,⟨⟨(R u114 Z903 114),(R Z5296 u112 112),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R (R Z1813 u103 103) u107 107),(R Z6883 u64 64),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨Z2905,Z7650,Z2905,Z2905⟩,Z4170⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4714,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1143,Z5581,Z1143,Z1143⟩,⟨Z2046,Z7087,Z2046,Z2046⟩,Z3337⟩,⟨⟨(R u1 Z398 1),(R (R Z4854 u78 78) u103 103),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1331,(R (R Z5813 u107 107) u127 127),Z1331,Z1331⟩,⟨(R (R u114 (R Z2608 u113 113) 114) u122 122),Z7337,(R (R u114 (R Z2608 u113 113) 114) u122 122),(R (R u114 (R Z2608 u113 113) 114) u122 122)⟩,Z3589⟩,⟨⟨Z664,(R Z5175 u112 112),Z664,Z664⟩,⟨(R u96 Z1537 96),Z6768,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u53 Z2763 53),(R Z7478 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3866⟩,⟨⟨(R u4 Z976 4),(R Z5339 u127 127),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1851 68),(R Z6923 u95 95),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u57 Z2928 57),(R Z7681 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4403,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 Z1027 53),(R Z5399 u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1924,(R Z6983 u95 95),Z1924,Z1924⟩,⟨(R Z3074 u64 64),(R (R Z7740 u64 64) u95 95),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z248,(R Z4764 u78 78),Z248,Z248⟩,⟨(R Z1203 u32 32),(R Z5690 u112 112),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2191,(R Z7141 u95 95),Z2191,Z2191⟩,Z3412⟩,⟨⟨(R u4 Z548 4),(R Z4898 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5871 u127 127),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2672,(R Z7394 u64 64),Z2672,Z2672⟩,Z3677⟩,⟨⟨(R (R u79 Z752 79) u95 95),(R Z5224 u103 103),(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z6818,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R u53 Z2821 53),Z7529,(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z3986 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4537 u103 103),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1082,(R Z5525 u112 112),Z1082,Z1082⟩,⟨Z1959,Z7038,Z1959,Z1959⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7783 u95 95),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z315 79),(R Z4787 u78 78),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1231,(R (R Z5723 u103 103) u107 107),Z1231,Z1231⟩,⟨(R (R Z2293 u107 107) u112 112),Z7220,(R (R Z2293 u107 107) u112 112),(R (R Z2293 u107 107) u112 112)⟩,Z3470⟩,⟨⟨(R u68 Z590 68),(R Z5081 u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1439 96),Z6718,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u114 Z2705 114),Z7430,(R u114 Z2705 114),(R u114 Z2705 114)⟩,Z3763⟩,⟨⟨(R u65 Z851 65),(R Z5265 u103 103),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u106 Z1749 106),(R Z6851 u95 95),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2893,(R (R Z7604 u64 64) u95 95),Z2893,Z2893⟩,(R Z4039 u78 78)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4616 u107 107),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1122,(R Z5556 u107 107),Z1122,Z1122⟩,⟨(R Z1998 u47 47),Z7070,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7838,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4824 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1299,(R (R Z5752 u103 103) u127 127),Z1299,Z1299⟩,⟨Z2467,Z7294,Z2467,Z2467⟩,Z3547⟩,⟨⟨(R u109 Z645 109),Z5136,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1507,Z6741,Z1507,Z1507⟩,⟨(R u117 Z2740 117),(R Z7456 u95 95),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3829⟩,⟨⟨Z917,(R Z5309 u127 127),Z917,Z917⟩,⟨Z1818,Z6890,Z1818,Z1818⟩,⟨Z2909,Z7662,Z2909,Z2909⟩,(R Z4186 u127 127)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4725 u127 127),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1156,(R Z5585 u127 127),Z1156,Z1156⟩,⟨(R (R Z2077 u103 103) u112 112),Z7113,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,Z3353⟩,⟨⟨(R Z436 u105 105),(R (R (R Z4858 u78 78) u103 103) u127 127),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R Z1340 u122 122),(R Z5843 u112 112),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2619,(R Z7344 u95 95),Z2619,Z2619⟩,Z3596⟩,⟨⟨Z668,Z5185,Z668,Z668⟩,⟨(R Z1551 u78 78),Z6774,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u117 Z2783 117),Z7484,(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3875⟩,⟨⟨(R u4 Z984 4),Z5359,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1859 68),Z6935,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2947 57),Z7691,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4271 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4420 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1043 53),Z5408,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1937,(R Z6992 u95 95),Z1937,Z1937⟩,⟨Z3086,(R Z7753 u64 64),Z3086,Z3086⟩⟩,⟨⟨Z254,(R Z4768 u78 78),Z254,Z254⟩,⟨(R u96 Z1210 96),Z5699,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2214 u47 47),Z7159,(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3418⟩,⟨⟨(R u4 Z557 4),(R (R Z4902 u78 78) u127 127),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1420 u32 32),Z6269,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2689 u50 50),(R Z7402 u95 95),(R Z2689 u50 50),(R Z2689 u50 50)⟩,Z3684⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z5233,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u96 (R Z1657 u95 95) 96),Z6825,(R u96 (R Z1657 u95 95) 96),(R u96 (R Z1657 u95 95) 96)⟩,⟨(R u117 Z2845 117),Z7541,(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R (R Z4005 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4549 u103 103) u127 127),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1098,Z5530,Z1098,Z1098⟩,⟨Z1966,Z7053,Z1966,Z1966⟩,⟨(R Z3181 u64 64),Z7797,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4794 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1253 57),(R (R Z5735 u103 103) u112 112),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u111 (R u109 Z2336 109) 111),(R Z7247 u64 64),(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,Z3491⟩,⟨⟨Z607,(R Z5087 u127 127),Z607,Z607⟩,⟨Z1470,Z6726,Z1470,Z1470⟩,⟨Z2710,Z7439,Z2710,Z2710⟩,Z3789⟩,⟨⟨Z885,(R Z5280 u107 107),Z885,Z885⟩,⟨Z1765,Z6863,Z1765,Z1765⟩,⟨Z2897,Z7636,Z2897,Z2897⟩,(R Z4044 u78 78)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4666 u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1126,(R Z5568 u112 112),Z1126,Z1126⟩,⟨Z2031,Z7075,Z2031,Z2031⟩,⟨(R u96 Z3305 96),(R Z7851 u64 64),(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4842 u78 78) u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1310,(R (R Z5800 u107 107) u112 112),Z1310,Z1310⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z7298 u95 95),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,Z3566⟩,⟨⟨Z656,(R Z5145 u103 103),Z656,Z656⟩,⟨Z1517,Z6746,Z1517,Z1517⟩,⟨(R u117 Z2751 117),Z7462,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3837⟩,⟨⟨(R u91 Z952 91),Z5328,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1828 4),(R Z6900 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 Z2916 57),Z7669,(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z4211 u103 103)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4729 u127 127),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1165,(R Z5658 u103 103),Z1165,Z1165⟩,⟨(R Z2082 u112 112),Z7122,(R Z2082 u112 112),(R Z2082 u112 112)⟩,Z3372⟩,⟨⟨(R Z464 u42 42),(R (R Z4873 u78 78) u107 107),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u91 Z1376 91),(R Z5847 u112 112),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2639,(R Z7352 u64 64),Z2639,Z2639⟩,Z3613⟩,⟨⟨Z672,Z5190,Z672,Z672⟩,⟨(R (R Z1577 u15 15) u32 32),Z6780,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨(R u117 Z2787 117),(R Z7500 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3879⟩,⟨⟨(R u4 Z990 4),(R (R Z5364 u103 103) u107 107),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1864 68),Z6942,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z3000 57),Z7705,(R u57 Z3000 57),(R u57 Z3000 57)⟩,Z4294⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4309 u127 127),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1010 68),(R Z5371 u103 103),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1881 53),Z6965,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u57 Z3013 57),Z7725,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4752 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1180 u95 95),(R (R Z5673 u107 107) u112 112),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u106 Z2177 106),(R Z7128 u95 95),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3380⟩,⟨⟨Z493,(R (R Z4886 u78 78) u112 112),Z493,Z493⟩,⟨(R (R u91 Z1389 91) u95 95),(R (R Z5852 u112 112) u127 127),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨(R Z2660 u113 113),(R Z7365 u95 95),(R Z2660 u113 113),(R Z2660 u113 113)⟩,Z3641⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R Z5197 u103 103),(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨(R u96 Z1646 96),Z6787,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u53 Z2808 53),(R Z7513 u95 95),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3884⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4502,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1062 117),Z5413,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1946,Z7014,Z1946,Z1946⟩,⟨(R Z3099 u122 122),(R Z7762 u64 64),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4777 u78 78) u112 112),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u96 Z1219 96),Z5705,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2259,Z7190,Z2259,Z2259⟩,Z3428⟩,⟨⟨(R u4 Z566 4),(R Z5064 u107 107),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z6545,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R u114 Z2696 114),(R Z7414 u95 95),(R u114 Z2696 114),(R u114 Z2696 114)⟩,Z3729⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z5255,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u65 Z1698 65),Z6834,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2881 u64 64),(R Z7577 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R (R Z4016 u78 78) u107 107)⟩⟩,⟨⟨⟨(R u4 Z148 4),(R (R Z4596 u107 107) u112 112),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1110,(R Z5538 u103 103),Z1110,Z1110⟩,⟨Z1973,(R Z7059 u95 95),Z1973,Z1973⟩,⟨Z3200,Z7810,Z3200,Z3200⟩⟩,⟨⟨(R u4 Z346 4),(R Z4814 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1271 121),(R Z5745 u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2364,Z7272,Z2364,Z2364⟩,Z3505⟩,⟨⟨(R (R Z625 u15 15) u45 45),Z5112,(R (R Z625 u15 15) u45 45),(R (R Z625 u15 15) u45 45)⟩,⟨(R (R Z1496 u95 95) u125 125),Z6733,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R u53 Z2726 53),Z7447,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3803⟩,⟨⟨Z895,(R Z5293 u112 112),Z895,Z895⟩,⟨Z1787,Z6874,Z1787,Z1787⟩,⟨Z2902,(R Z7642 u64 64),Z2902,Z2902⟩,Z4142⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4694,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1134,Z5578,Z1134,Z1134⟩,⟨Z2041,(R Z7081 u64 64),Z2041,Z2041⟩,Z3321⟩,⟨⟨Z387,(R (R Z4848 u78 78) u127 127),Z387,Z387⟩,⟨Z1322,(R (R Z5810 u107 107) u127 127),Z1322,Z1322⟩,⟨(R u114 Z2598 114),(R Z7306 u64 64),(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3583⟩,⟨⟨Z661,(R Z5163 u107 107),Z661,Z661⟩,⟨(R u96 Z1528 96),Z6764,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u53 Z2757 53),Z7474,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3861⟩,⟨⟨Z966,Z5336,Z966,Z966⟩,⟨(R u4 Z1837 4),(R Z6916 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u57 Z2922 57),Z7676,(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z4238⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4386 u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1016 68),(R Z5387 u107 107),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1907 117),Z6976,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z3052,(R Z7735 u95 95),Z3052,Z3052⟩⟩,⟨⟨Z228,(R (R Z4759 u78 78) u107 107),Z228,Z228⟩,⟨Z1186,(R (R Z5679 u107 107) u127 127),Z1186,Z1186⟩,⟨(R (R u106 (R Z2185 u105 105) 106) u122 122),(R Z7136 u64 64),(R (R u106 (R Z2185 u105 105) 106) u122 122),(R (R u106 (R Z2185 u105 105) 106) u122 122)⟩,Z3386⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R Z4895 u78 78),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨Z1394,(R Z5868 u127 127),Z1394,Z1394⟩,⟨(R Z2665 u113 113),(R Z7387 u64 64),(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z3671⟩,⟨⟨(R u111 (R u79 Z744 79) 111),Z5206,(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨(R u96 Z1650 96),(R Z6792 u64 64),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u53 Z2818 53),Z7520,(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R Z3979 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4511 u127 127),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1070,(R Z5417 u127 127),Z1070,Z1070⟩,⟨Z1950,Z7023,Z1950,Z1950⟩,⟨(R Z3104 u122 122),(R Z7780 u95 95),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4782 u78 78),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1224,(R (R Z5720 u103 103) u107 107),Z1224,Z1224⟩,⟨(R Z2268 u42 42),Z7197,(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3445⟩,⟨⟨(R u68 Z586 68),Z5076,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1431 96),(R Z6669 u64 64),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2701,(R Z7425 u95 95),Z2701,Z2701⟩,Z3759⟩,⟨⟨(R u65 Z843 65),(R (R Z5261 u103 103) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1736 u42 42) u50 50),Z6844,(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,⟨Z2890,(R Z7587 u64 64),Z2890,Z2890⟩,(R Z4032 u78 78)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4613 u107 107),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1118,(R (R Z5552 u107 107) u112 112),Z1118,Z1118⟩,⟨Z1978,Z7066,Z1978,Z1978⟩,⟨(R (R Z3209 u122 122) u125 125),Z7833,(R (R Z3209 u122 122) u125 125),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4821 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1279 121),(R (R Z5749 u103 103) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u109 Z2382 109),(R Z7286 u64 64),(R u109 Z2382 109),(R u109 Z2382 109)⟩,Z3536⟩,⟨⟨(R u109 (R u79 Z640 79) 109),(R Z5131 u112 112),(R u109 (R u79 Z640 79) 109),(R u109 (R u79 Z640 79) 109)⟩,⟨Z1500,Z6738,Z1500,Z1500⟩,⟨(R u53 Z2735 53),(R Z7453 u95 95),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3826⟩,⟨⟨(R u114 Z905 114),(R (R Z5297 u112 112) u127 127),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R Z1814 u103 103),Z6886,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2906,(R Z7651 u64 64),Z2906,Z2906⟩,Z4174⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4716,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1146,Z5582,Z1146,Z1146⟩,⟨Z2053,Z7089,Z2053,Z2053⟩,Z3341⟩,⟨⟨(R u65 Z415 65),(R (R Z4855 u78 78) u103 103),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1336 u122 122),(R Z5814 u107 107),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),Z7338,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,Z3591⟩,⟨⟨Z665,(R Z5176 u112 112),Z665,Z665⟩,⟨(R u96 Z1539 96),Z6769,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u117 (R u114 Z2780 114) 117),Z7479,(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩,Z3868⟩,⟨⟨(R u4 Z978 4),(R Z5352 u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1853 68),Z6927,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z2929 57),(R Z7684 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4250 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4411,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1032 53),(R Z5400 u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1931,Z6986,Z1931,Z1931⟩,⟨(R Z3075 u64 64),(R Z7747 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z249,(R Z4765 u78 78),Z249,Z249⟩,⟨(R Z1206 u32 32),(R Z5691 u112 112),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2198,(R (R Z7144 u64 64) u95 95),Z2198,Z2198⟩,Z3413⟩,⟨⟨(R u4 Z551 4),(R Z4899 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1416 u27 27) u32 32),(R Z5872 u127 127),(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨Z2673,(R Z7397 u64 64),Z2673,Z2673⟩,Z3680⟩,⟨⟨Z758,(R Z5228 u112 112),Z758,Z758⟩,⟨(R u96 (R Z1654 u95 95) 96),Z6819,(R u96 (R Z1654 u95 95) 96),(R u96 (R Z1654 u95 95) 96)⟩,⟨(R u53 Z2822 53),(R Z7530 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R Z3988 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4539 u103 103),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1088,Z5527,Z1088,Z1088⟩,⟨Z1961,Z7042,Z1961,Z1961⟩,⟨Z3158,(R (R Z7786 u64 64) u95 95),Z3158,Z3158⟩⟩,⟨⟨(R u79 Z321 79),(R (R Z4788 u78 78) u103 103),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1235,(R (R (R Z5724 u103 103) u107 107) u127 127),Z1235,Z1235⟩,⟨(R u111 (R u109 Z2323 109) 111),Z7233,(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,Z3471⟩,⟨⟨(R u68 Z592 68),Z5084,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1447,Z6719,Z1447,Z1447⟩,⟨(R u114 Z2706 114),(R Z7433 u64 64),(R u114 Z2706 114),(R u114 Z2706 114)⟩,Z3784⟩,⟨⟨(R Z859 u113 113),(R Z5266 u103 103),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u114 Z1750 114),(R Z6852 u95 95),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2894,Z7633,Z2894,Z2894⟩,(R Z4040 u78 78)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4620 u107 107) u127 127),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1123,(R Z5557 u107 107),Z1123,Z1123⟩,⟨(R Z2001 u47 47),Z7071,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7839 u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4825 u78 78) u127 127),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1300,(R (R Z5797 u107 107) u112 112),Z1300,Z1300⟩,⟨Z2469,Z7295,Z2469,Z2469⟩,Z3548⟩,⟨⟨Z653,(R (R Z5139 u103 103) u107 107),Z653,Z653⟩,⟨Z1508,Z6742,Z1508,Z1508⟩,⟨(R u117 Z2741 117),(R Z7457 u95 95),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3830⟩,⟨⟨(R Z938 u27 27),Z5310,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1822 4),(R Z6892 u95 95),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2910,Z7665,Z2910,Z2910⟩,Z4198⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4726 u127 127),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1158,(R Z5586 u127 127),Z1158,Z1158⟩,⟨(R (R Z2078 u103 103) u112 112),Z7114,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,Z3355⟩,⟨⟨Z440,(R (R (R Z4869 u78 78) u107 107) u112 112),Z440,Z440⟩,⟨(R u91 Z1369 91),(R Z5844 u112 112),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2623,Z7347,Z2623,Z2623⟩,Z3608⟩,⟨⟨Z669,Z5187,Z669,Z669⟩,⟨Z1568,Z6775,Z1568,Z1568⟩,⟨(R u117 (R u114 Z2784 114) 117),(R Z7485 u64 64),(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩,Z3876⟩,⟨⟨(R u4 Z986 4),Z5360,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1860 68),(R Z6937 u95 95),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z2950 57),Z7695,(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R Z4277 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4478 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1053 117),Z5409,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1939,Z6997,Z1939,Z1939⟩,⟨Z3088,Z7754,Z3088,Z3088⟩⟩,⟨⟨Z257,(R Z4770 u78 78),Z257,Z257⟩,⟨Z1212,Z5700,Z1212,Z1212⟩,⟨Z2242,(R Z7162 u64 64),Z2242,Z2242⟩,Z3422⟩,⟨⟨(R u4 Z560 4),(R (R Z4903 u78 78) u127 127),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z6325,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R Z2690 u50 50),Z7403,(R Z2690 u50 50),(R Z2690 u50 50)⟩,Z3686⟩,⟨⟨(R Z780 u15 15),(R Z5234 u127 127),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u96 Z1658 96),(R Z6828 u64 64),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R Z2857 u103 103) u127 127),(R Z7556 u64 64),(R (R Z2857 u103 103) u127 127),(R (R Z2857 u103 103) u127 127)⟩,(R (R Z4007 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4550 u103 103) u127 127),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1100,(R Z5531 u127 127),Z1100,Z1100⟩,⟨Z1968,Z7055,Z1968,Z1968⟩,⟨(R Z3182 u64 64),Z7798,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4795 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1254 57),(R (R Z5736 u103 103) u112 112),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),Z7251,(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,Z3493⟩,⟨⟨(R Z620 u15 15),Z5103,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1471,Z6727,Z1471,Z1471⟩,⟨Z2717,Z7440,Z2717,Z2717⟩,Z3795⟩,⟨⟨(R Z887 u50 50),(R Z5281 u107 107),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1770,Z6865,Z1770,Z1770⟩,⟨Z2898,Z7637,Z2898,Z2898⟩,(R (R Z4045 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4669 u112 112) u127 127),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1127,(R Z5569 u112 112),Z1127,Z1127⟩,⟨Z2032,Z7076,Z2032,Z2032⟩,(R u96 Z3308 96)⟩,⟨⟨(R u68 Z377 68),(R Z4844 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1311,(R (R (R Z5801 u107 107) u112 112) u127 127),Z1311,Z1311⟩,⟨(R (R Z2478 u47 47) u64 64),Z7301,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,Z3568⟩,⟨⟨Z657,(R Z5146 u103 103),Z657,Z657⟩,⟨Z1518,(R Z6747 u64 64),Z1518,Z1518⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),Z7463,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,Z3854⟩,⟨⟨(R u91 Z954 91),(R Z5329 u103 103),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1831 4),Z6903,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 Z2917 57),Z7671,(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4218 u107 107)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4730 u127 127),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1167,(R Z5659 u103 103),Z1167,Z1167⟩,⟨(R u57 Z2097 57),Z7123,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3373⟩,⟨⟨(R Z466 u42 42),(R (R Z4874 u78 78) u107 107),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u91 Z1377 91),(R Z5848 u112 112),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2646,Z7356,Z2646,Z2646⟩,Z3620⟩,⟨⟨Z676,(R Z5191 u127 127),Z676,Z676⟩,⟨(R (R (R Z1578 u15 15) u27 27) u32 32),Z6781,(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z1578 u15 15) u27 27) u32 32)⟩,⟨(R u117 Z2788 117),Z7501,(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3880⟩,⟨⟨(R u68 Z999 68),(R (R Z5366 u103 103) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1865,(R Z6945 u64 64),Z1865,Z1865⟩,⟨(R u57 Z3001 57),Z7712,(R u57 Z3001 57),(R u57 Z3001 57)⟩,Z4298⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4310 u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1012 68),(R (R Z5372 u103 103) u127 127),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1893 u45 45),Z6966,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u121 Z3027 121),(R Z7726 u64 64),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4754 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1181 u95 95),(R Z5676 u107 107),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u106 Z2180 106),Z7131,(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3382⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R Z4887 u78 78) u112 112),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R (R u91 Z1390 91) u95 95),Z5864,(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨(R Z2661 u113 113),(R (R Z7369 u64 64) u95 95),(R Z2661 u113 113),(R Z2661 u113 113)⟩,Z3647⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R Z5199 u107 107),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨(R u96 Z1647 96),Z6788,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u53 Z2809 53),Z7516,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3885⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4503,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1064 117),(R Z5414 u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1947,Z7017,Z1947,Z1947⟩,⟨(R Z3100 u122 122),(R Z7765 u64 64),(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4779 u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1221,(R Z5706 u127 127),Z1221,Z1221⟩,⟨Z2261,Z7191,Z2261,Z2261⟩,Z3430⟩,⟨⟨(R u68 Z574 68),(R Z5066 u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z6577 u95 95),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2697,Z7418,Z2697,Z2697⟩,Z3732⟩,⟨⟨Z811,Z5256,Z811,Z811⟩,⟨(R (R Z1706 u105 105) u113 113),Z6835,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨(R Z2883 u64 64),(R Z7579 u95 95),(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R (R Z4022 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4602 u107 107),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1113,(R Z5539 u103 103),Z1113,Z1113⟩,⟨Z1974,Z7062,Z1974,Z1974⟩,⟨(R (R Z3205 u122 122) u125 125),(R Z7814 u64 64),(R (R Z3205 u122 122) u125 125),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4815 u78 78) u103 103),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5746 u103 103) u127 127),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2368,Z7273,Z2368,Z2368⟩,Z3531⟩,⟨⟨(R u79 Z637 79),Z5113,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R (R Z1497 u95 95) u125 125),Z6735,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R u53 Z2728 53),Z7448,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3806⟩,⟨⟨(R u114 Z897 114),(R Z5294 u112 112),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1788,(R Z6877 u64 64),Z1788,Z1788⟩,⟨Z2903,(R Z7643 u95 95),Z2903,Z2903⟩,(R Z4154 u107 107)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4702,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1135,Z5579,Z1135,Z1135⟩,⟨Z2044,Z7083,Z2044,Z2044⟩,Z3331⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4850 u78 78) u103 103) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1326,(R Z5811 u107 107),Z1326,Z1326⟩,⟨(R u114 Z2602 114),(R Z7323 u95 95),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3585⟩,⟨⟨Z662,(R (R Z5164 u107 107) u127 127),Z662,Z662⟩,⟨(R u96 Z1530 96),Z6766,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u53 Z2761 53),Z7475,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3862⟩,⟨⟨Z970,Z5337,Z970,Z970⟩,⟨(R u4 Z1838 4),Z6917,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 Z2926 57),(R Z7677 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z4243⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4396 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1018,(R Z5388 u107 107),Z1018,Z1018⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z6981 u64 64),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z3072,(R Z7737 u95 95),Z3072,Z3072⟩⟩,⟨⟨Z238,(R (R Z4761 u78 78) u112 112),Z238,Z238⟩,⟨Z1195,(R Z5688 u112 112),Z1195,Z1195⟩,⟨(R (R u106 (R Z2186 u105 105) 106) u122 122),(R Z7139 u95 95),(R (R u106 (R Z2186 u105 105) 106) u122 122),(R (R u106 (R Z2186 u105 105) 106) u122 122)⟩,Z3388⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R Z4896 u78 78),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨Z1409,Z5869,Z1409,Z1409⟩,⟨Z2666,Z7388,Z2666,Z2666⟩,Z3672⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R Z5207 u127 127),(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨(R u96 Z1651 96),Z6798,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u53 Z2819 53),(R Z7522 u95 95),(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z3982 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4535 u103 103),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1076,(R Z5521 u103 103),Z1076,Z1076⟩,⟨Z1954,(R Z7026 u64 64),Z1954,Z1954⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7781 u64 64) u95 95),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4783 u78 78) u127 127),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u96 Z1226 96),(R (R Z5721 u103 103) u107 107),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u106 Z2282 106),Z7198,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3456⟩,⟨⟨(R u68 Z587 68),(R Z5077 u103 103),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1433 96),Z6713,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u114 Z2703 114),Z7428,(R u114 Z2703 114),(R u114 Z2703 114)⟩,Z3761⟩,⟨⟨(R u65 Z845 65),(R Z5263 u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1743 106),(R Z6847 u64 64),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2891,Z7593,Z2891,Z2891⟩,(R Z4036 u78 78)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4614 u107 107),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1119,(R Z5554 u107 107),Z1119,Z1119⟩,⟨Z1981,(R Z7067 u64 64),Z1981,Z1981⟩,⟨(R (R Z3232 u47 47) u64 64),Z7835,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4822 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1280 121),(R Z5750 u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2391 106),(R Z7289 u64 64),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3540⟩,⟨⟨(R u109 (R u79 Z641 79) 109),Z5134,(R u109 (R u79 Z641 79) 109),(R u109 (R u79 Z641 79) 109)⟩,⟨Z1505,(R Z6739 u95 95),Z1505,Z1505⟩,⟨(R u53 Z2736 53),(R Z7454 u95 95),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3827⟩,⟨⟨(R u114 Z908 114),Z5305,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R (R Z1816 u103 103) u107 107),Z6887,(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨Z2907,(R (R Z7659 u64 64) u95 95),Z2907,Z2907⟩,Z4178⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4718 u127 127),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1151,(R Z5583 u127 127),Z1151,Z1151⟩,⟨Z2068,(R Z7098 u95 95),Z2068,Z2068⟩,Z3351⟩,⟨⟨(R u65 Z418 65),(R (R Z4856 u78 78) u103 103),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1337 u122 122),(R (R Z5815 u107 107) u127 127),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R (R u114 (R Z2611 u113 113) 114) u122 122),Z7339,(R (R u114 (R Z2611 u113 113) 114) u122 122),(R (R u114 (R Z2611 u113 113) 114) u122 122)⟩,Z3593⟩,⟨⟨Z666,(R (R Z5177 u112 112) u127 127),Z666,Z666⟩,⟨(R u96 Z1541 96),(R Z6770 u95 95),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u117 Z2781 117),Z7481,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3873⟩,⟨⟨(R u4 Z980 4),(R Z5354 u107 107),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1854 68),Z6933,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u121 Z2938 121),(R Z7687 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z4266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4414,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u53 Z1038 53),(R Z5401 u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1933,Z6987,Z1933,Z1933⟩,⟨Z3083,Z7748,Z3083,Z3083⟩⟩,⟨⟨Z250,(R Z4766 u78 78),Z250,Z250⟩,⟨(R Z1207 u32 32),(R (R Z5692 u112 112) u127 127),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2210 u47 47),(R Z7151 u64 64),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3415⟩,⟨⟨(R u4 Z554 4),(R (R Z4900 u78 78) u127 127),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1418 u27 27),Z6005,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2683,Z7399,Z2683,Z2683⟩,Z3682⟩,⟨⟨Z771,Z5230,Z771,Z771⟩,⟨(R u96 (R Z1655 u95 95) 96),Z6823,(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u117 Z2833 117),(R (R Z7538 u64 64) u95 95),(R u117 Z2833 117),(R u117 Z2833 117)⟩,(R Z3996 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4544 u103 103),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1090,Z5528,Z1090,Z1090⟩,⟨Z1963,Z7049,Z1963,Z1963⟩,⟨(R Z3179 u64 64),(R Z7787 u95 95),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z330 u103 103),(R (R Z4790 u78 78) u107 107),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R u57 Z1242 57),(R (R Z5733 u103 103) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u111 (R u109 Z2325 109) 111),(R Z7237 u64 64),(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,Z3472⟩,⟨⟨Z599,Z5085,Z599,Z599⟩,⟨Z1450,(R Z6722 u95 95),Z1450,Z1450⟩,⟨(R u114 Z2707 114),(R Z7435 u95 95),(R u114 Z2707 114),(R u114 Z2707 114)⟩,Z3786⟩,⟨⟨Z864,(R (R Z5267 u103 103) u127 127),Z864,Z864⟩,⟨(R u114 (R u106 Z1752 106) 114),(R (R Z6855 u64 64) u95 95),(R u114 (R u106 Z1752 106) 114),(R u114 (R u106 Z1752 106) 114)⟩,⟨Z2895,(R Z7634 u95 95),Z2895,Z2895⟩,(R Z4041 u78 78)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4658 u112 112),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1124,(R (R Z5558 u107 107) u127 127),Z1124,Z1124⟩,⟨(R Z2002 u47 47),Z7072,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z3301,Z7844,Z3301,Z3301⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4838 u78 78) u103 103),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1302,(R (R Z5798 u107 107) u112 112),Z1302,Z1302⟩,⟨Z2472,Z7296,Z2472,Z2472⟩,Z3550⟩,⟨⟨Z654,(R (R Z5141 u103 103) u112 112),Z654,Z654⟩,⟨Z1509,Z6743,Z1509,Z1509⟩,⟨(R u117 Z2744 117),(R Z7459 u95 95),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3831⟩,⟨⟨(R Z942 u27 27),(R Z5311 u127 127),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u4 Z1825 4),Z6896,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2911,(R Z7666 u64 64),Z2911,Z2911⟩,Z4200⟩⟩,⟨⟨⟨(R u1 Z182 1),(R Z4727 u127 127),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1161,(R (R Z5654 u103 103) u107 107),Z1161,Z1161⟩,⟨(R (R Z2080 u103 103) u112 112),(R Z7117 u64 64),(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,Z3357⟩,⟨⟨Z461,(R (R Z4871 u78 78) u107 107),Z461,Z461⟩,⟨(R u91 Z1370 91),(R Z5845 u112 112),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2634,Z7348,Z2634,Z2634⟩,Z3609⟩,⟨⟨Z670,Z5188,Z670,Z670⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),Z6777,(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨(R u117 (R u114 Z2785 114) 117),Z7490,(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩,Z3877⟩,⟨⟨(R u4 Z987 4),Z5361,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1862 68),Z6940,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 Z2953 57),(R Z7696 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R Z4278 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4480 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1056 117),Z5410,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1942,(R Z7000 u64 64),Z1942,Z1942⟩,⟨Z3095,Z7755,Z3095,Z3095⟩⟩,⟨⟨Z264,(R Z4772 u78 78),Z264,Z264⟩,⟨(R u96 Z1213 96),Z5702,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2247,(R Z7169 u64 64),Z2247,Z2247⟩,Z3424⟩,⟨⟨(R u4 Z561 4),Z5057,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1422 91),Z6377,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u114 Z2693 114),Z7405,(R u114 Z2693 114),(R u114 Z2693 114)⟩,Z3691⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z5247 u103 103),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1659,Z6829,Z1659,Z1659⟩,⟨Z2859,(R Z7566 u64 64),Z2859,Z2859⟩,(R (R Z4008 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4551 u103 103) u127 127),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1101,(R (R Z5533 u103 103) u107 107),Z1101,Z1101⟩,⟨Z1970,Z7056,Z1970,Z1970⟩,⟨Z3183,Z7803,Z3183,Z3183⟩⟩,⟨⟨(R u4 Z340 4),(R Z4796 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R (R Z5737 u103 103) u112 112) u127 127),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2348,Z7253,Z2348,Z2348⟩,Z3495⟩,⟨⟨(R (R Z621 u15 15) u45 45),(R Z5108 u112 112),(R (R Z621 u15 15) u45 45),(R (R Z621 u15 15) u45 45)⟩,⟨Z1472,(R Z6730 u64 64),Z1472,Z1472⟩,⟨(R u53 Z2721 53),(R Z7443 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3799⟩,⟨⟨(R Z888 u50 50),(R Z5282 u107 107),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨Z1771,Z6869,Z1771,Z1771⟩,⟨Z2899,Z7638,Z2899,Z2899⟩,(R (R Z4047 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4670 u112 112) u127 127),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1128,(R Z5570 u112 112),Z1128,Z1128⟩,⟨Z2033,Z7077,Z2033,Z2033⟩,(R (R Z3311 u112 112) u127 127)⟩,⟨⟨(R u68 Z378 68),(R Z4845 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1313,(R Z5807 u107 107),Z1313,Z1313⟩,⟨(R (R Z2479 u47 47) u64 64),Z7302,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3570⟩,⟨⟨Z658,(R (R Z5147 u103 103) u127 127),Z658,Z658⟩,⟨Z1519,Z6749,Z1519,Z1519⟩,⟨Z2753,(R Z7467 u64 64),Z2753,Z2753⟩,Z3858⟩,⟨⟨Z956,(R Z5331 u107 107),Z956,Z956⟩,⟨(R u4 Z1833 4),Z6907,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 Z2918 57),(R Z7672 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4220 u107 107)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4731 u127 127),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1176 u95 95),(R Z5660 u103 103),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u57 Z2099 57),Z7124,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3375⟩,⟨⟨(R u106 Z476 106),(R (R (R Z4875 u78 78) u107 107) u127 127),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u91 Z1381 91),(R (R Z5849 u112 112) u127 127),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2647,Z7358,Z2647,Z2647⟩,Z3633⟩,⟨⟨Z678,(R Z5192 u127 127),Z678,Z678⟩,⟨(R u96 Z1643 96),Z6782,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u117 Z2789 117),Z7508,(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3881⟩,⟨⟨(R u68 Z1002 68),(R Z5368 u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1871,(R Z6958 u64 64),Z1871,Z1871⟩,⟨(R u57 Z3002 57),Z7719,(R u57 Z3002 57),(R u57 Z3002 57)⟩,Z4302⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25943 ok25943)
