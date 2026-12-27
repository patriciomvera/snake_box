import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s27459 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293511) (lf 90117) (lf 90117)) (node (lf 1297054836638023696) (lf 10604216350) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1548473) (lf 119855089844314) (lf 1548473) (lf 1548473)) (node (lf 1892579) (lf 7674539171474529533974) (lf 1892579) (lf 1892579))) (node (node (lf 7379454317793767374980) (lf 3473789) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3154485291) (lf 119860592590926) (lf 3154485291) (lf 3154485291)) (node (lf 14564270279) (lf 1022425976996937748) (lf 14564270279) (lf 14564270279)) (node (lf 2056431) (lf 8560226106682844512324) (lf 2056431) (lf 2056431))) (node (node (lf 1543675923) (lf 981871589111578654) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959783715618958) (lf 927828392979054622) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1712209) (lf 1044959919260631078) (lf 1712209) (lf 1712209)) (lf 1728691)) (node (node (lf 50031738707979) (lf 125353251864660) (lf 50031738707979) (lf 50031738707979)) (node (lf 1515577) (lf 981886979388637242) (lf 1515577) (lf 1515577)) (node (lf 66526426882073) (lf 8560172032700990390284) (lf 66526426882073) (lf 66526426882073)) (lf 3293455))) (node (node (node (lf 1335435) (lf 3277145) (lf 1335435) (lf 1335435)) (node (lf 55528894341157) (lf 98967723868206) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624729795) (lf 1022395190134030348) (lf 13624729795) (lf 13624729795)) (node (lf 9003056068993060733092) (lf 8191183113528157863958) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1155085) (lf 11543085063) (lf 1155085) (lf 1155085)) (node (lf 26941055131685) (lf 125358687682646) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758980235) (lf 1022439171270885398) (lf 13758980235) (lf 13758980235)) (lf 7315693613)) (node (node (lf 10182836929063844724740) (lf 981879285692973100) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11879686289) (lf 1035914784036143134) (lf 11879686289) (lf 11879686289)) (node (lf 6107619411) (lf 1022421581634715708) (lf 6107619411) (lf 6107619411)) (lf 8121147495)) (node (node (lf 1302559) (lf 117655797940229) (lf 1302559) (lf 1302559)) (node (lf 94905178124558541550665770) (lf 963882477960216652) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1126021967331868874) (lf 8559964868217642598414) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3490079))) (node (node (node (lf 122887) (lf 3408231) (lf 122887) (lf 122887)) (node (lf 88859811084653856798556166) (lf 12080283700) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1026932878448541828) (lf 1022439170599796748) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 57731273498697) (lf 8191075029336124031002) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 81605370723245044590043142) (lf 1089620) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 6936768500368374268044) (lf 15301853284) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724033677) (lf 1022407286104293408) (lf 114912724033677) (lf 114912724033677)) (lf 7449731119)) (node (node (lf 118207768879251) (lf 1026922978548154426) (lf 118207768879251) (lf 118207768879251)) (node (lf 33538930286629) (lf 8043618181331607306286) (lf 33538930286629) (lf 33538930286629)) (node (lf 1761367) (lf 1022439173955239998) (lf 1761367) (lf 1761367)) (lf 1007675)) (node (node (lf 52231030431771) (lf 1035953267547095140) (lf 52231030431771) (lf 52231030431771)) (node (lf 68723570810925) (lf 1026933972792016974) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825364418639) (lf 7969714093854136991758) (lf 69825364418639) (lf 69825364418639)) (lf 3326247))) (node (node (node (lf 598057) (lf 3359091) (lf 598057) (lf 598057)) (node (lf 3825541157) (lf 12483166266) (lf 3825541157) (lf 3825541157)) (node (lf 8486430125394151096454) (lf 1022425976594284558) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108407095464) (lf 8191237162221244547104) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 3288473613) (lf 1106040) (lf 3288473613) (lf 3288473613)) (node (lf 91277957943850287122169870) (lf 783713202218582046) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364644900102929432590) (lf 1044959918857977888) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 811059)) (node (node (lf 3825475609) (lf 112159246762060) (lf 3825475609) (lf 3825475609)) (node (lf 9002857885867424645268) (lf 8486484154289517969454) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415303) (lf 1044959922616074328) (lf 135804250415303) (lf 135804250415303)) (lf 3416479)) (node (node (lf 122606218076311) (lf 8926511216) (lf 122606218076311) (lf 122606218076311)) (node (lf 1564831) (lf 126451891093588) (lf 1564831) (lf 1564831)) (node (lf 1827033) (lf 5903633724897170210836) (lf 1827033) (lf 1827033)) (lf 3391803)))) (node (node (node (node (lf 155659) (lf 3457359) (lf 155659) (lf 155659)) (node (lf 158331889188880) (lf 102266124582956) (lf 158331889188880) (lf 158331889188880)) (node (lf 12416589985) (lf 1035953267077333092) (lf 12416589985) (lf 12416589985)) (node (lf 57731139018789) (lf 6789122477532624715798) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1812062219) (lf 3408255) (lf 1812062219) (lf 1812062219)) (node (lf 3154468875) (lf 13825409102) (lf 3154468875) (lf 3154468875)) (node (lf 15638012101) (lf 1022439171136667668) (lf 15638012101) (lf 15638012101)) (lf 1859755)) (node (node (lf 10134659219) (lf 86870479274014) (lf 10134659219) (lf 10134659219)) (node (lf 62125695688745) (lf 86869740781598) (lf 62125695688745) (lf 62125695688745)) (node (lf 12396576851988690042896) (lf 1022425978875985968) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 8121131109)) (node (node (lf 102815008776339) (lf 8926494804) (lf 102815008776339) (lf 102815008776339)) (node (lf 11511308765289616048152) (lf 8043744288718243676218) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 12691900403601495359512) (lf 8191020979543525720078) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3227925))) (node (node (node (lf 1597603) (lf 3440987) (lf 1597603) (lf 1597603)) (node (lf 99517413499043) (lf 11677630510) (lf 99517413499043) (lf 99517413499043)) (node (lf 1613893) (lf 1022405085738827788) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798918) (lf 8560145016600784257046) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9887797121270329483268) (lf 12080685108) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 33538393350157) (lf 14362312790) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698504387) (lf 1022407285701640218) (lf 14698504387) (lf 14698504387)) (lf 15906676909)) (node (node (lf 83572884127876) (lf 837765197128482862) (lf 83572884127876) (lf 83572884127876)) (node (lf 3959840787) (lf 810742499382820908) (lf 3959840787) (lf 3959840787)) (node (lf 14430134419) (lf 936852083230507068) (lf 14430134419) (lf 14430134419)) (lf 7986798679)) (node (node (lf 52229017165851) (lf 117656804900950) (lf 52229017165851) (lf 52229017165851)) (node (lf 94905178124557991190806554) (lf 1035940071998275660) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9224371956382669815962) (lf 7010456380421731205134) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3277089))) (node (node (node (lf 1171591) (lf 3260777) (lf 1171591) (lf 1171591)) (node (lf 11745435815) (lf 126455917625396) (lf 11745435815) (lf 11745435815)) (node (lf 47834057990211) (lf 1022401787338113038) (lf 47834057990211) (lf 47834057990211)) (node (lf 66527500738633) (lf 8191210137324945391642) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 113811198828687) (lf 14362001415) (lf 113811198828687) (lf 113811198828687)) (node (lf 8707709974640019669132) (lf 15436071014) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062963875027697804) (lf 846764697520144416) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 62129454063665)) (node (node (lf 118208171532435) (lf 927853682484691020) (lf 118208171532435) (lf 118208171532435)) (node (lf 93091568025198314593337380) (lf 927837186387722286) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232775720983) (lf 1022431477776384068) (lf 52232775720983) (lf 52232775720983)) (lf 69826975096895)) (node (node (lf 52231030431759) (lf 125353386246244) (lf 52231030431759) (lf 52231030431759)) (node (lf 103916399665325) (lf 1035945568885194836) (lf 103916399665325) (lf 103916399665325)) (node (lf 14967070935) (lf 7010555459613533536270) (lf 14967070935) (lf 14967070935)) (lf 3457327))) (node (node (node (lf 1384583) (lf 3252619) (lf 1384583) (lf 1384583)) (node (lf 7046897705) (lf 113263388508236) (lf 7046897705) (lf 7046897705)) (node (lf 4899528773) (lf 1130525561790906382) (lf 4899528773) (lf 4899528773)) (node (lf 909387) (lf 8191291205416773091360) (lf 909387) (lf 909387))) (node (node (lf 5436219409) (lf 1106044) (lf 5436219409) (lf 5436219409)) (node (lf 105015240155307) (lf 8486285987109820284958) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912858267791) (lf 1022420480512458788) (lf 114912858267791) (lf 114912858267791)) (lf 2056437)) (node (node (lf 10805780631) (lf 981897977390645326) (lf 10805780631) (lf 10805780631)) (node (lf 12416508055) (lf 1026916380069101614) (lf 12416508055) (lf 12416508055)) (node (lf 135804116066455) (lf 6493893502061884063756) (lf 135804116066455) (lf 135804116066455)) (lf 3211529)) (node (node (lf 105014031999119) (lf 95668115193886) (lf 105014031999119) (lf 105014031999119)) (node (lf 105015911243935) (lf 8322482260) (lf 105015911243935) (lf 105015911243935)) (node (lf 1826977) (lf 8191075026037589147668) (lf 1826977) (lf 1826977)) (lf 3350935)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260753) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 117659287601196) (lf 2885984291) (lf 2885984291)) (node (lf 855787295642878112) (lf 126452159610982) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 107598678076771388835266596) (lf 7305631311597431685142) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 10403029131) (lf 3539327) (lf 10403029131) (lf 10403029131)) (node (lf 11611234443) (lf 14630469716) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 1022407285433204758) (lf 1663051) (lf 1663051)) (lf 9224444023323630321834)) (node (node (lf 10403111059) (lf 86870345105438) (lf 10403111059) (lf 10403111059)) (node (lf 11215841098488869093392) (lf 8412697169198452523038) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14027448521) (lf 1044959919931719728) (lf 14027448521) (lf 14027448521)) (lf 8389566549)) (node (node (lf 120409073901723) (lf 9060728916) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515689) (lf 981886981670387770) (lf 1515689) (lf 1515689)) (node (lf 119311374549144) (lf 6789077437138304417806) (lf 119311374549144) (lf 119311374549144)) (lf 3162391))) (node (node (node (lf 172037) (lf 3318163) (lf 172037) (lf 172037)) (node (lf 125905692598437) (lf 126455514972206) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681079912863791333380) (lf 1022418279878557708) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608413863) (lf 8560289131788860375062) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7527046280383705464964) (lf 12483338298) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90673421238059478307651596) (lf 14630649946) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535388921925) (lf 1022421579353014298) (lf 44535388921925) (lf 44535388921925)) (lf 8523751535)) (node (node (lf 1237015) (lf 95666438078510) (lf 1237015) (lf 1237015)) (node (lf 12148170899) (lf 7896134299634698403884) (lf 12148170899) (lf 12148170899)) (node (lf 5973385299) (lf 1044938474623098940) (lf 5973385299) (lf 5973385299)) (lf 66527500640313)) (node (node (lf 34636831121423) (lf 119855693824090) (lf 34636831121423) (lf 34636831121423)) (node (lf 9224227824150620029082) (lf 963883575726997582) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389304397) (lf 8191048001141289992206) (lf 8389304397) (lf 8389304397)) (lf 3227941))) (node (node (node (lf 139271) (lf 3391851) (lf 139271) (lf 139271)) (node (lf 15503581351) (lf 12080627764) (lf 15503581351) (lf 15503581351)) (node (lf 98531217821732469624815622) (lf 1022407284896333838) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807456308923179341512744) (lf 7674638256163890004000) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7600842271574581174406) (lf 14630838362) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 26941189349391) (lf 1015928) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535523139655) (lf 1130507970812559392) (lf 44535523139655) (lf 44535523139655)) (lf 13577312605488510795824)) (node (node (lf 1253401) (lf 1026932874287022156) (lf 1253401) (lf 1253401)) (node (lf 101716973625493) (lf 981880382318870574) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151174) (lf 1022431477910601798) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 14093884496544902398014)) (node (node (lf 88521357615247) (lf 126452897808486) (lf 88521357615247) (lf 88521357615247)) (node (lf 34638576082975) (lf 1026940568519524436) (lf 34638576082975) (lf 34638576082975)) (node (lf 14967038111) (lf 8191201123528620867598) (lf 14967038111) (lf 14967038111)) (lf 3424565))) (node (node (node (lf 1384581) (lf 3449251) (lf 1384581) (lf 1384581)) (node (lf 15637749927) (lf 125358016593996) (lf 15637749927) (lf 15637749927)) (node (lf 5436416069) (lf 1022407285298987028) (lf 5436416069) (lf 5436416069)) (node (lf 614443) (lf 8191147092427720228900) (lf 614443) (lf 614443))) (node (node (lf 14026940559) (lf 1106046) (lf 14026940559) (lf 14026940559)) (node (lf 131403519221927) (lf 8412553054010376405022) (lf 131403519221927) (lf 131403519221927)) (node (lf 131406606491847) (lf 1022439172210409508) (lf 131406606491847) (lf 131406606491847)) (lf 2023651)) (node (node (lf 12416393365) (lf 113258624057422) (lf 12416393365) (lf 12416393365)) (node (lf 12819161239) (lf 918836584202731578) (lf 12819161239) (lf 12819161239)) (node (lf 9076770979996205891734) (lf 5903633720499123699724) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3326217)) (node (node (lf 7010483411371519295630) (lf 113260301500446) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1564861) (lf 1026938370838528086) (lf 1564861) (lf 1564861)) (node (lf 1712289) (lf 8560181044298291658772) (lf 1712289) (lf 1712289)) (lf 3227973)))) (node (node (node (node (lf 1138823) (lf 3424599) (lf 1138823) (lf 1138823)) (node (lf 11476983971) (lf 11543642156) (lf 11476983971) (lf 11476983971)) (node (lf 5570617411) (lf 8456732784) (lf 5570617411) (lf 5570617411)) (node (lf 134705543946405) (lf 8560009908611962896406) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 13624270987) (lf 10603446279) (lf 13624270987) (lf 13624270987)) (node (lf 12550758563) (lf 983124) (lf 12550758563) (lf 12550758563)) (node (lf 99739700883462732043010058) (lf 1022424877619511318) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7584194637)) (node (node (lf 14161240211) (lf 837764097616855084) (lf 14161240211) (lf 14161240211)) (node (lf 97318524526761) (lf 8486529181489698734110) (lf 97318524526761) (lf 97318524526761)) (node (lf 941365585509941392) (lf 1022424879901212728) (lf 941365585509941392) (lf 941365585509941392)) (lf 7852433461)) (node (node (lf 981871590588432522) (lf 1026938371845161046) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 34638710399003) (lf 927853681746493516) (lf 34638710399003) (lf 34638710399003)) (node (lf 6107521051) (lf 7305586271203111387150) (lf 6107521051) (lf 6107521051)) (lf 3293463))) (node (node (node (lf 1220741) (lf 3424613) (lf 1220741) (lf 1220741)) (node (lf 8412526037914533249156) (lf 11677974574) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125907840344261) (lf 1022424876948422668) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870067985174806694) (lf 7010483408616565243930) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 43433863553039) (lf 13691297868) (lf 43433863553039) (lf 43433863553039)) (node (lf 97318390243469) (lf 126459138850916) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436448837) (lf 1022431474957811738) (lf 5436448837) (lf 5436448837)) (lf 7449927759)) (node (node (lf 84023517438318590189256710) (lf 98964972896308) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550824099) (lf 8412679162496524402732) (lf 12550824099) (lf 12550824099)) (node (lf 5973385237) (lf 1022431477373730878) (lf 5973385237) (lf 5973385237)) (lf 113643491687329514818043960)) (node (node (lf 34636696870935) (lf 119855693922394) (lf 34636696870935) (lf 34636696870935)) (node (lf 1548349) (lf 113258019848270) (lf 1548349) (lf 1548349)) (node (lf 52232909938719) (lf 7010483402019495477262) (lf 52232909938719) (lf 52232909938719)) (lf 3211559))) (node (node (node (lf 335889) (lf 3408241) (lf 335889) (lf 335889)) (node (lf 3288670247) (lf 117660227125306) (lf 3288670247) (lf 3288670247)) (node (lf 127007486173379) (lf 846754801915494414) (lf 127007486173379) (lf 127007486173379)) (node (lf 128108541542568) (lf 8191201133424225517600) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 2214731791) (lf 1089648) (lf 2214731791) (lf 2214731791)) (node (lf 34637770711055) (lf 774706002963824670) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232238784527) (lf 1022431475360464928) (lf 52232238784527) (lf 52232238784527)) (lf 974947)) (node (node (lf 5972893719) (lf 112159246712908) (lf 5972893719) (lf 5972893719)) (node (lf 9002857885867424759972) (lf 8043744282121173909550) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748167) (lf 1022435876628267088) (lf 119311441748167) (lf 119311441748167)) (lf 3195139)) (node (node (lf 105014166282391) (lf 8322416645) (lf 105014166282391) (lf 105014166282391)) (node (lf 1564859) (lf 1035953265466703956) (lf 1564859) (lf 1564859)) (node (lf 122610245034143) (lf 8560145012202737745934) (lf 122610245034143) (lf 122610245034143)) (lf 3277113))) (node (node (node (lf 1646737) (lf 3375485) (lf 1646737) (lf 1646737)) (node (lf 12416589993) (lf 13691224140) (lf 12416589993) (lf 12416589993)) (node (lf 7047094345) (lf 846758100450377748) (lf 7047094345) (lf 7047094345)) (node (lf 2056429) (lf 8191210149419573297200) (lf 2056429) (lf 2056429))) (node (node (lf 11879587985) (lf 927828393717252126) (lf 11879587985) (lf 11879587985)) (node (lf 7010555477762724118670) (lf 918821191039942686) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8781587041621250719886) (lf 1022424878693253158) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 2056403)) (node (node (lf 14564139161) (lf 113258758389838) (lf 14564139161) (lf 14564139161)) (node (lf 1107989974287270038) (lf 8412643141396086767674) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 48934106603593) (lf 6493974566855176880140) (lf 48934106603593) (lf 48934106603593)) (lf 3162383)) (node (node (lf 8191210140627843072142) (lf 125354929586206) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1564849) (lf 117656200806486) (lf 1564849) (lf 1564849)) (node (lf 843875) (lf 6789095455934860443670) (lf 843875) (lf 843875)) (lf 3162439))))) (node (node (node (node (node (lf 90119) (lf 3342663) (lf 90119) (lf 90119)) (node (lf 158331889238040) (lf 10604232734) (lf 158331889238040) (lf 158331889238040)) (node (lf 12685025441) (lf 119855224062042) (lf 12685025441) (lf 12685025441)) (node (lf 1859779) (lf 7969687076654419230742) (lf 1859779) (lf 1859779))) (node (node (lf 1138699) (lf 3539325) (lf 1138699) (lf 1138699)) (node (lf 3959791659) (lf 125358150811726) (lf 3959791659) (lf 3959791659)) (node (lf 15638012103) (lf 1022431474555158548) (lf 15638012103) (lf 15638012103)) (node (lf 1958091) (lf 8560289163674697580624) (lf 1958091) (lf 1958091))) (node (node (lf 1812111379) (lf 981871589245796382) (lf 1812111379) (lf 1812111379)) (node (lf 8781505959233624260750) (lf 963857187447930910) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843434573) (lf 846773493613166640) (lf 62127843434573) (lf 62127843434573)) (lf 9224480056518695862450)) (node (node (lf 10404368998033136959498) (lf 8926396500) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 66524279119913) (lf 102262098264122) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526426865737) (lf 5534689832924518449166) (lf 66526426865737) (lf 66526426865737)) (lf 3326223))) (node (node (node (lf 1597579) (lf 3342681) (lf 1597579) (lf 1597579)) (node (lf 88253503491431971867082756) (lf 102266258800686) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161600707) (lf 1022398488668962828) (lf 14161600707) (lf 14161600707)) (node (lf 9003074083391570215076) (lf 8191201127926667378710) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 9887652990688889487364) (lf 11678031918) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 33538393350187) (lf 126458199326806) (lf 33538393350187) (lf 33538393350187)) (node (lf 13893198019) (lf 1044959918186889238) (lf 13893198019) (lf 13893198019)) (lf 8389501005)) (node (node (lf 10182981044251920580612) (lf 94566926385196) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 797232803100295312) (lf 86869741010974) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 5839151171) (lf 882808887701962812) (lf 5839151171) (lf 5839151171)) (lf 8121147479)) (node (node (lf 18144022454295) (lf 117656670634070) (lf 18144022454295) (lf 18144022454295)) (node (lf 94905178124558541550665754) (lf 963882478765523020) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1126021967331868826) (lf 5903651735997144842254) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3178785))) (node (node (node (lf 188423) (lf 3424615) (lf 188423) (lf 188423)) (node (lf 10847144904496058220550) (lf 117659824472116) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1026932878649892996) (lf 1044959917515800588) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 66528037642343) (lf 8560009910810986151962) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 113811198713999) (lf 1106004) (lf 113811198713999) (lf 113811198713999)) (node (lf 8707709976289488486564) (lf 15435956326) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062963875027697860) (lf 1022408385615937568) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 16040911055)) (node (node (lf 10671562903) (lf 102262098051077) (lf 10671562903) (lf 10671562903)) (node (lf 33538930286613) (lf 8412553062806469427246) (lf 33538930286613) (lf 33538930286613)) (node (lf 52232775721043) (lf 1130525565012131902) (lf 52232775721043) (lf 52232775721043)) (lf 2056411)) (node (node (lf 34636696838159) (lf 1035953267681312868) (lf 34636696838159) (lf 34636696838159)) (node (lf 1423171021246464044) (lf 113258020077646) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 52232641437727) (lf 8191075022739054264334) (lf 52232641437727) (lf 52232641437727)) (lf 3457325))) (node (node (node (lf 79791760605869320014184452) (lf 3391859) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 7046766629) (lf 12483231802) (lf 7046766629) (lf 7046766629)) (node (lf 8486466154191170060422) (lf 1022431474152505358) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909421) (lf 7674737335355692335136) (lf 909421) (lf 909421))) (node (node (lf 5435957261) (lf 1015813) (lf 5435957261) (lf 5435957261)) (node (lf 91277957943850287122137102) (lf 7895990176750040891422) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100949364644899552838074382) (lf 1022408385884373028) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 679987)) (node (node (lf 5972959257) (lf 113258623828046) (lf 5972959257) (lf 5972959257)) (node (lf 12416606359) (lf 981880383795314734) (lf 12416606359) (lf 12416606359)) (node (lf 119311441649815) (lf 1044959923018727518) (lf 119311441649815) (lf 119311441649815)) (lf 3514795)) (node (node (lf 105014032031887) (lf 8926511224) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819226783) (lf 126452159529044) (lf 12819226783) (lf 12819226783)) (node (lf 14967054497) (lf 8191029990041315360788) (lf 14967054497) (lf 14967054497)) (lf 3473723)))) (node (node (node (node (lf 286731) (lf 3490127) (lf 286731) (lf 286731)) (node (lf 10805829785) (lf 112161729380396) (lf 10805829785) (lf 10805829785)) (node (lf 1515697) (lf 125352647983204) (lf 1515697) (lf 1515697)) (node (lf 64328208785445) (lf 6936696430122569564182) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 2885902347) (lf 3441023) (lf 2885902347) (lf 2885902347)) (node (lf 11745468587) (lf 13825441870) (lf 11745468587) (lf 11745468587)) (node (lf 14564335817) (lf 1044959918052671508) (lf 14564335817) (lf 14564335817)) (lf 2056395)) (node (node (lf 10403094675) (lf 86869740339205) (lf 10403094675) (lf 10403094675)) (node (lf 62125695688721) (lf 8412679154799943008286) (lf 62125695688721) (lf 62125695688721)) (node (lf 12396716465226540187664) (lf 1022431476434206768) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 8121131093)) (node (node (lf 120407194820755) (lf 8322187271) (lf 120407194820755) (lf 120407194820755)) (node (lf 1405189058262794264) (lf 8412679170193105797178) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 12691900403601361141784) (lf 5682272792713718054926) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3277077))) (node (node (node (lf 7158066364012550996100) (lf 3473755) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125905692565667) (lf 117659421818926) (lf 125905692565667) (lf 125905692565667)) (node (lf 55531042054213) (lf 1022407284762116108) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798886) (lf 8191237156723686408214) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 112711552835723) (lf 12080021511) (lf 112711552835723) (lf 112711552835723)) (node (lf 33538124849165) (lf 14362329174) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698504331) (lf 1022408385213284378) (lf 14698504331) (lf 14698504331)) (lf 15906480301)) (node (node (lf 810731505810817156) (lf 95666437783598) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1482931) (lf 837764094328520748) (lf 1482931) (lf 1482931)) (node (lf 14698569923) (lf 1022431477239513148) (lf 14698569923) (lf 14698569923)) (lf 16577781975)) (node (node (lf 18144022421519) (lf 1026940570734198874) (lf 18144022421519) (lf 18144022421519)) (node (lf 105016045559963) (lf 1035940072535146572) (lf 105016045559963) (lf 105016045559963)) (node (lf 6107603021) (lf 7305604285601620901902) (lf 6107603021) (lf 6107603021)) (lf 3326241))) (node (node (node (lf 1237127) (lf 3309929) (lf 1237127) (lf 1237127)) (node (lf 11745419427) (lf 12080513076) (lf 11745419427) (lf 11745419427)) (node (lf 56630687948871) (lf 1130488178395004942) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500738601) (lf 8191093047033168429088) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 6420178585566483398790) (lf 14362402902) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8707709976289488437388) (lf 983152) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062962225558880396) (lf 1022420480244023328) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 13577312605488510992464)) (node (node (lf 14429642899) (lf 963882479369502796) (lf 14429642899) (lf 14429642899)) (node (lf 93091568025196665124454420) (lf 8043708253324154880046) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48934106488855) (lf 1022435875822960708) (lf 48934106488855) (lf 48934106488855)) (lf 69826438225983)) (node (node (lf 86441664369572614550798350) (lf 125353252077668) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12685058221) (lf 117655261069396) (lf 12685058221) (lf 12685058221)) (node (lf 14967070927) (lf 7674638246268285353998) (lf 14967070927) (lf 14967070927)) (lf 3244337))) (node (node (node (lf 1646727) (lf 3375481) (lf 1646727) (lf 1646727)) (node (lf 11342766245) (lf 13690896460) (lf 11342766245) (lf 11342766245)) (node (lf 5436416071) (lf 1044959917650018318) (lf 5436416071) (lf 5436416071)) (node (lf 909355) (lf 8560226086891635212320) (lf 909355) (lf 909355))) (node (node (lf 9731956877) (lf 1032197) (lf 9731956877) (lf 9731956877)) (node (lf 97318524510351) (lf 783713204902936606) (lf 97318524510351) (lf 97318524510351)) (node (lf 122609573945487) (lf 1022424878559035428) (lf 122609573945487) (lf 122609573945487)) (lf 2007267)) (node (node (lf 12416393367) (lf 981897977524863054) (lf 12416393367) (lf 12416393367)) (node (lf 16577405095) (lf 95665834033198) (lf 16577405095) (lf 16577405095)) (node (lf 9076798002144061571270) (lf 8190993956846249820172) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3227913)) (node (node (lf 122606218043535) (lf 98966650126366) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819226783) (lf 981902374027870294) (lf 12819226783) (lf 12819226783)) (node (lf 1777873) (lf 8560027921910960783380) (lf 1777873) (lf 1777873)) (lf 3547567)))) (node (node (node (node (lf 1138821) (lf 3342673) (lf 1138821) (lf 1138821)) (node (lf 2886000675) (lf 119858310889516) (lf 2886000675) (lf 2886000675)) (node (lf 4765294659) (lf 126452159676518) (lf 4765294659) (lf 4765294659)) (node (lf 130307766132901) (lf 7674566193072293806102) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 11476770955) (lf 1105925) (lf 11476770955) (lf 11476770955)) (node (lf 11745452195) (lf 15301640276) (lf 11745452195) (lf 11745452195)) (node (lf 5302231115) (lf 1022408384944848918) (lf 5302231115) (lf 5302231115)) (lf 1941613)) (node (node (lf 12013723795) (lf 86870479323166) (lf 12013723795) (lf 12013723795)) (node (lf 91882494582086001678942224) (lf 8486484145493424947230) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14027448465) (lf 846777891659677752) (lf 14027448465) (lf 14027448465)) (lf 8389566517)) (node (node (lf 120409073868947) (lf 981902375437156438) (lf 120409073868947) (lf 120409073868947)) (node (lf 1515673) (lf 8486529196882861523002) (lf 1515673) (lf 1515673)) (node (lf 1794139) (lf 6936651389728249266190) (lf 1794139) (lf 1794139)) (lf 3211543))) (node (node (node (lf 303109) (lf 3514795) (lf 303109) (lf 303109)) (node (lf 125906229502117) (lf 11677859886) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115941660810297348) (lf 846753702403866636) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870068535266394310) (lf 6493974574551758274586) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 918828891648401540) (lf 12482723847) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 90673421238057828838834188) (lf 14630715482) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5436448843) (lf 1130507970409906202) (lf 5436448843) (lf 5436448843)) (lf 7584211023)) (node (node (lf 47830836387863) (lf 837768495663366196) (lf 47830836387863) (lf 47830836387863)) (node (lf 1532083) (lf 8412643133699505373228) (lf 1532083) (lf 1532083)) (node (lf 48933972369477) (lf 1044959920737026108) (lf 48933972369477) (lf 48933972369477)) (lf 13872496543863466164312)) (node (node (lf 52229017165839) (lf 119855828041818) (lf 52229017165839) (lf 52229017165839)) (node (lf 9224227824150619963546) (lf 981897974504915022) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1826911) (lf 6493974567954688507918) (lf 1826911) (lf 1826911)) (lf 3260709))) (node (node (node (lf 204807) (lf 3457387) (lf 204807) (lf 204807)) (node (lf 8486285992611741450374) (lf 112162668904506) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821735768159698950) (lf 1022408384407977998) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108807751456828358694338600) (lf 8191147090228696973344) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7600842271574514024582) (lf 15301640197) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 34637904994343) (lf 1032312) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535523139599) (lf 1022424878290599968) (lf 44535523139599) (lf 44535523139599)) (lf 974965)) (node (node (lf 1677910037) (lf 1035940073541779532) (lf 1677910037) (lf 1677910037)) (node (lf 134702591025317) (lf 95665028497454) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151126) (lf 1022435875957178438) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 14093884496544365527102)) (node (node (lf 105014166282395) (lf 126452763656294) (lf 105014166282395) (lf 105014166282395)) (node (lf 69823216705583) (lf 1035947767908483156) (lf 69823216705583) (lf 69823216705583)) (node (lf 14966972575) (lf 7674701296663068655630) (lf 14966972575) (lf 14966972575)) (lf 3178809))) (node (node (node (lf 1646725) (lf 3473785) (lf 1646725) (lf 1646725)) (node (lf 11879653541) (lf 126457528238156) (lf 11879653541) (lf 11879653541)) (node (lf 5973286981) (lf 1022408384810631188) (lf 5973286981) (lf 5973286981)) (node (lf 109412288176133264657432618) (lf 8191210142822503530532) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10805715085) (lf 783713205506916382) (lf 10805715085) (lf 10805715085)) (node (lf 105015240155279) (lf 837756399626174494) (lf 105015240155279) (lf 105015240155279)) (node (lf 122609439662223) (lf 1044959919126413348) (lf 122609439662223) (lf 122609439662223)) (lf 2023635)) (node (node (lf 14563877013) (lf 113258624122958) (lf 14563877013) (lf 14563877013)) (node (lf 16577257623) (lf 918836586081779770) (lf 16577257623) (lf 16577257623)) (node (lf 9076798002144061472918) (lf 8191029985643268849676) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3195149)) (node (node (lf 8191075032088930599054) (lf 10603888670) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819308721) (lf 1035945569556414550) (lf 12819308721) (lf 12819308721)) (node (lf 122060287901856) (lf 8191327227616722354196) (lf 122060287901856) (lf 122060287901856)) (lf 3260741)))) (node (node (node (node (lf 1204359) (lf 3178841) (lf 1204359) (lf 1204359)) (node (lf 8338730055520019054755) (lf 11543707692) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13356277955) (lf 124806381920304) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041039229124) (lf 7010555464011580047382) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 11476885643) (lf 10604306462) (lf 11476885643) (lf 11476885643)) (node (lf 12550758539) (lf 1015892) (lf 12550758539) (lf 12550758539)) (node (lf 13893214411) (lf 1022425977131155478) (lf 13893214411) (lf 13893214411)) (lf 7584194605)) (node (node (lf 7748434236364146507923) (lf 927836090164428844) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702701) (lf 1026907584512950302) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 1022435875017654328) (lf 1728595) (lf 1728595)) (lf 16443547829)) (node (node (lf 981886983952621714) (lf 1035945570965700694) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 33539064487979) (lf 963882476215369804) (lf 33539064487979) (lf 33539064487979)) (node (lf 52232909840411) (lf 7674521152677973508110) (lf 52232909840411) (lf 52232909840411)) (lf 3326231))) (node (node (node (lf 1351813) (lf 3457381) (lf 1351813) (lf 1351813)) (node (lf 8412526040113556504708) (lf 102266661453876) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 918844288368394372) (lf 1022425976460066828) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1908841) (lf 7305631313796454940698) (lf 1908841) (lf 1908841))) (node (node (lf 43433863667727) (lf 13690830855) (lf 43433863667727) (lf 43433863667727)) (node (lf 130304007577765) (lf 15301738596) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388872717) (lf 1022439171539320858) (lf 44535388872717) (lf 44535388872717)) (lf 7449927727)) (node (node (lf 10256777027746147745798) (lf 98964972961844) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12550824083) (lf 981879284283686956) (lf 12550824083) (lf 12550824083)) (node (lf 48933972254741) (lf 1130517868430622782) (lf 48933972254741) (lf 48933972254741)) (lf 1024123)) (node (node (lf 52228882915351) (lf 119855828140122) (lf 52228882915351) (lf 52228882915351)) (node (lf 33539064504365) (lf 963883578277150798) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364451407) (lf 7231844330904412749838) (lf 69825364451407) (lf 69825364451407)) (lf 3227943))) (node (node (node (lf 598033) (lf 3441009) (lf 598033) (lf 598033)) (node (lf 3825541159) (lf 119859250413626) (lf 3825541159) (lf 3825541159)) (node (lf 127008023044291) (lf 1022420479036063758) (lf 127008023044291) (lf 127008023044291)) (node (lf 1049465172316979368) (lf 7674701306558673305632) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3288473615) (lf 1106032) (lf 3288473615) (lf 3288473615)) (node (lf 91276186993368266130636814) (lf 7895981169550786134046) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 52232104501263) (lf 1022435873407041568) (lf 52232104501263) (lf 52232104501263)) (lf 974931)) (node (node (lf 2214797333) (lf 112159112527948) (lf 2214797333) (lf 2214797333)) (node (lf 9002857885867424759956) (lf 8412679163596036030510) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748119) (lf 1022439175163199568) (lf 119311441748119) (lf 119311441748119)) (lf 3260675)) (node (node (lf 105014166282383) (lf 8926494832) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819325103) (lf 125352379449428) (lf 12819325103) (lf 12819325103)) (node (lf 122609976598687) (lf 8191237152325639897102) (lf 122609976598687) (lf 122609976598687)) (lf 3309881))) (node (node (node (lf 1384601) (lf 3391869) (lf 1384601) (lf 1384601)) (node (lf 15637815465) (lf 13691240524) (lf 15637815465) (lf 15637815465)) (node (lf 7047159881) (lf 1022420479438716948) (lf 7047159881) (lf 7047159881)) (node (lf 1941707) (lf 8191210153817619808312) (lf 1941707) (lf 1941707))) (node (node (lf 14027071633) (lf 86870344761374) (lf 14027071633) (lf 14027071633)) (node (lf 8781505959783715651750) (lf 7896125284738862252062) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8781650092566125297806) (lf 1022431475763118118) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2056371)) (node (node (lf 1269787) (lf 117656670355540) (lf 1269787) (lf 1269787)) (node (lf 1107986675349635222) (lf 927843785336537146) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 66526426882133) (lf 8191075021639542636556) (lf 66526426882133) (lf 66526426882133)) (lf 3211535)) (node (node (lf 8191210140077751713934) (lf 126454441230366) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564833) (lf 8486529214475047567450) (lf 1564833) (lf 1564833)) (node (lf 811075) (lf 6936669408524805292054) (lf 811075) (lf 811075)) (lf 3211591))))) (node (node (node (node (node (lf 155655) (lf 3162443) (lf 155655) (lf 155655)) (node (lf 158331889238032) (lf 95669054717996) (lf 158331889238032) (lf 158331889238032)) (node (lf 1548465) (lf 1035953266674679908) (lf 1548465) (lf 1548465)) (node (lf 1859747) (lf 8191048005539336503318) (lf 1859747) (lf 1859747))) (node (node (lf 1006739467) (lf 3359103) (lf 1006739467) (lf 1006739467)) (node (lf 3154468899) (lf 126457662455886) (lf 3154468899) (lf 3154468899)) (node (lf 14027399365) (lf 1022435872601735188) (lf 14027399365) (lf 14027399365)) (lf 1958059)) (node (node (lf 1812127763) (lf 1026907585519583262) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 981871586225848350) (lf 1450033) (lf 1450033)) (node (lf 62127843434569) (lf 1022421580829409328) (lf 62127843434569) (lf 62127843434569)) (lf 2007157)) (node (node (lf 10404369013426501148690) (lf 8926462036) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 66524279119897) (lf 102262903570490) (lf 66524279119897) (lf 66524279119897)) (node (lf 66526426865689) (lf 5682263785514463297550) (lf 66526426865689) (lf 66526426865689)) (lf 3178773))) (node (node (node (lf 1335443) (lf 3359067) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 112161863598126) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161633475) (lf 1022399588180606988) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 7674701301061115166742) (lf 1892455) (lf 1892455))) (node (node (lf 9887797105876965343236) (lf 11678048302) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 33538393350181) (lf 14362214486) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698537163) (lf 1022405086678351898) (lf 14698537163) (lf 14698537163)) (lf 8389500973)) (node (node (lf 10182981059645284720644) (lf 94566926450732) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1466419) (lf 86869875228702) (lf 1466419) (lf 1466419)) (node (lf 14698602707) (lf 1022424880169648188) (lf 14698602707) (lf 14698602707)) (lf 8523800679)) (node (node (lf 18144022454287) (lf 117656670666838) (lf 18144022454287) (lf 18144022454287)) (node (lf 94905178124558541550600218) (lf 8412697194487219961932) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1126021967331803290) (lf 6493947546356924235790) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3211553))) (node (node (node (lf 319495) (lf 3457383) (lf 319495) (lf 319495)) (node (lf 10847144907794660253702) (lf 119858847760436) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1630279) (lf 1022398488803180558) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 8191147086930162090010) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 96217938911371) (lf 14362001413) (lf 96217938911371) (lf 96217938911371)) (node (lf 8707655931444491223180) (lf 15436021862) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 936861435992506508) (lf 1022413883174158368) (lf 936861435992506508) (lf 936861435992506508)) (lf 16040911023)) (node (node (lf 14429659287) (lf 102263507779642) (lf 14429659287) (lf 14429659287)) (node (lf 31339638464533) (lf 8412634127599762243630) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106587207) (lf 1044959920871243838) (lf 48934106587207) (lf 48934106587207)) (lf 2056379)) (node (node (lf 52228882882575) (lf 125351842578437) (lf 52228882882575) (lf 52228882882575)) (node (lf 12685107381) (lf 981902372551442516) (lf 12685107381) (lf 12685107381)) (node (lf 69825364418591) (lf 8560009904213916385294) (lf 69825364418591) (lf 69825364418591)) (lf 3522861))) (node (node (node (lf 1187975) (lf 3424627) (lf 1187975) (lf 1187975)) (node (lf 3825606697) (lf 12483264570) (lf 3825606697) (lf 3825606697)) (node (lf 8486466157489704943750) (lf 1022435872199081998) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 892971) (lf 7969885240535582031904) (lf 892971) (lf 892971))) (node (node (lf 3288604689) (lf 1089660) (lf 3288604689) (lf 3288604689)) (node (lf 91277957943849737030778894) (lf 8043564129339985739806) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912858300559) (lf 1022418281489170468) (lf 114912858300559) (lf 114912858300559)) (lf 111830139851395718072385586)) (node (node (lf 5973155865) (lf 963883578881130574) (lf 5973155865) (lf 5973155865)) (node (lf 12819308711) (lf 981880384600621102) (lf 12819308711) (lf 12819308711)) (node (lf 122609976631447) (lf 5534662810227242549260) (lf 122609976631447) (lf 122609976631447)) (lf 3383707)) (node (node (lf 122606218076303) (lf 8926511228) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819325103) (lf 8053981268) (lf 12819325103) (lf 12819325103)) (node (lf 1827025) (lf 5903651739295679725588) (lf 1827025) (lf 1827025)) (lf 3522875)))) (node (node (node (node (lf 548875) (lf 3178833) (lf 548875) (lf 548875)) (node (lf 1319071) (lf 113261241024556) (lf 1319071) (lf 1319071)) (node (lf 1515681) (lf 125352648048740) (lf 1515681) (lf 1515681)) (node (lf 107598678076773038304280644) (lf 7010483406417541988374) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 5033385995) (lf 3473791) (lf 5033385995) (lf 5033385995)) (node (lf 11611234467) (lf 13825458254) (lf 11611234467) (lf 11611234467)) (node (lf 15638077641) (lf 1022401787874983958) (lf 15638077641) (lf 15638077641)) (lf 2056363)) (node (node (lf 12013707411) (lf 86870345089054) (lf 12013707411) (lf 12013707411)) (node (lf 62125695672361) (lf 963857189192777758) (lf 62125695672361) (lf 62125695672361)) (node (lf 12396716465226405969936) (lf 1022435874480783408) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 8121131061)) (node (node (lf 102815008776331) (lf 9060712532) (lf 102815008776331) (lf 102815008776331)) (node (lf 1515701) (lf 963872583160873018) (lf 1515701) (lf 1515701)) (node (lf 14564384969) (lf 5903633721598635327502) (lf 14564384969) (lf 14564384969)) (lf 3293461))) (node (node (node (lf 1089541) (lf 3490139) (lf 1089541) (lf 1089541)) (node (lf 125906229436579) (lf 119858445107246) (lf 125906229436579) (lf 125906229436579)) (node (lf 55531042086981) (lf 1022408384273760268) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563297027211302) (lf 8560172038198548529174) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 774698310208405636) (lf 12080701492) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 90673421238059478307651620) (lf 125358956118106) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8043708269824413548682) (lf 1022413882771505178) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1957999)) (node (node (lf 98966046916740) (lf 963865986695086126) (lf 98966046916740) (lf 98966046916740)) (node (lf 12550840499) (lf 837764097147093036) (lf 12550840499) (lf 12550840499)) (node (lf 14698569875) (lf 972880880249536572) (lf 14698569875) (lf 14698569875)) (lf 2023655)) (node (node (lf 34636831121431) (lf 1026940570868416602) (lf 34636831121431) (lf 34636831121431)) (node (lf 103916399648923) (lf 112158240014412) (lf 103916399648923) (lf 103916399648923)) (node (lf 8389353557) (lf 7674539167076483022862) (lf 8389353557) (lf 8389353557)) (lf 3178789))) (node (node (node (lf 1368199) (lf 3342697) (lf 1368199) (lf 1368199)) (node (lf 127005338427555) (lf 12080578612) (lf 127005338427555) (lf 127005338427555)) (node (lf 98530627489893313900199942) (lf 1022405085873045518) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642313) (lf 8560027928508030550048) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7600770206283894702214) (lf 14630469637) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1433647) (lf 1015920) (lf 1433647) (lf 1433647)) (node (lf 1062963875027648652) (lf 855771896774901792) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 13577312605488510992432)) (node (node (lf 14429708439) (lf 963882479503720524) (lf 14429708439) (lf 14429708439)) (node (lf 101716973740197) (lf 8412643134799017001006) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232641470535) (lf 1022439174357893188) (lf 52232641470535) (lf 52232641470535)) (lf 14093884496544902529118)) (node (node (lf 86441664369572064459407374) (lf 125353386295396) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 103916332548268) (lf 117655797940308) (lf 103916332548268) (lf 103916332548268)) (node (lf 14967070879) (lf 8191147080333092323342) (lf 14967070879) (lf 14967070879)) (lf 3260721))) (node (node (node (lf 1187973) (lf 3408249) (lf 1187973) (lf 1187973)) (node (lf 11879653543) (lf 117661435084876) (lf 11879653543) (lf 11879653543)) (node (lf 5973286983) (lf 1022399588717477908) (lf 5973286983) (lf 5973286983)) (node (lf 811083) (lf 8191327234213792120864) (lf 811083) (lf 811083))) (node (node (lf 10805715087) (lf 1089662) (lf 10805715087) (lf 10805715087)) (node (lf 105015240155303) (lf 8412526032412612132894) (lf 105015240155303) (lf 105015240155303)) (node (lf 122609439695047) (lf 1022425978070679588) (lf 122609439695047) (lf 122609439695047)) (lf 2007251)) (node (node (lf 14563877015) (lf 1026933973664432206) (lf 14563877015) (lf 14563877015)) (node (lf 16577405079) (lf 98964100251700) (lf 16577405079) (lf 16577405079)) (node (lf 8191327264458147414166) (lf 8191020978444014092300) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3260681)) (node (node (lf 122608365592727) (lf 102265185058846) (lf 122608365592727) (lf 122608365592727)) (node (lf 12819341489) (lf 981902374833176662) (lf 12819341489) (lf 12819341489)) (node (lf 14564335777) (lf 8191147083631627206676) (lf 14564335777) (lf 14564335777)) (lf 3178821)))) (node (node (node (node (lf 1204357) (lf 3424597) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 125355869110316) (lf 11208532131) (lf 11208532131)) (node (lf 5033730115) (lf 126452293894246) (lf 5033730115) (lf 5033730115)) (node (lf 134705812644005) (lf 7969714098252183502870) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 10403045515) (lf 95666437472263) (lf 10403045515) (lf 10403045515)) (node (lf 12550791339) (lf 15435874388) (lf 12550791339) (lf 12550791339)) (node (lf 6107537483) (lf 1022413882503069718) (lf 6107537483) (lf 6107537483)) (lf 7584194661)) (node (node (lf 14161207443) (lf 783720902088310828) (lf 14161207443) (lf 14161207443)) (node (lf 11216124826914795094032) (lf 981871587702292510) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14027432137) (lf 1022420481854636088) (lf 14027432137) (lf 14027432137)) (lf 7852564565)) (node (node (lf 120409073868939) (lf 981902375571374166) (lf 120409073868939) (lf 120409073868939)) (node (lf 1531963) (lf 102262903799866) (lf 1531963) (lf 1531963)) (node (lf 6376087627) (lf 7010438366023221690382) (lf 6376087627) (lf 6376087627)) (lf 3227927))) (node (node (node (lf 565253) (lf 3375461) (lf 565253) (lf 565253)) (node (lf 6641602578041397330052) (lf 11677925422) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681115943860034904068) (lf 1022420478901846028) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9076870068535266394278) (lf 6789122479731647971354) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1171471) (lf 12483354682) (lf 1171471) (lf 1171471)) (node (lf 97318390292645) (lf 14630748250) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921869) (lf 1022424877887946778) (lf 44535388921869) (lf 44535388921869)) (lf 7584210991)) (node (node (lf 47830836371475) (lf 98964972666932) (lf 47830836371475) (lf 47830836371475)) (node (lf 1466531) (lf 94565516869676) (lf 1466531) (lf 1466531)) (node (lf 5704933445) (lf 1022424880303865918) (lf 5704933445) (lf 5704933445)) (lf 13872496543863466164280)) (node (node (lf 52231030448159) (lf 119855693889626) (lf 52231030448159) (lf 52231030448159)) (node (lf 9224218816401005428890) (lf 1035941170838667342) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 52232909938767) (lf 6789122473134578204686) (lf 52232909938767) (lf 52232909938767)) (lf 3309861))) (node (node (node (lf 204805) (lf 3285391) (lf 204805) (lf 204805)) (node (lf 1384489) (lf 113262180548666) (lf 1384489) (lf 1384489)) (node (lf 118211393167559) (lf 1022413881966198798) (lf 118211393167559) (lf 118211393167559)) (node (lf 128108608659657) (lf 7969822190140798730272) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1187857) (lf 15301640199) (lf 1187857) (lf 1187857)) (node (lf 26941189316623) (lf 1032316) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232238784583) (lf 1022425977802244128) (lf 52232238784583) (lf 52232238784583)) (lf 958563)) (node (node (lf 2214797335) (lf 112159112429644) (lf 2214797335) (lf 2214797335)) (node (lf 134702591025301) (lf 95665833803822) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511405016791359471638) (lf 1022439174492110918) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 115457101795695841518534718)) (node (node (lf 122606352326811) (lf 126452897874022) (lf 122606352326811) (lf 122606352326811)) (node (lf 69823216705567) (lf 119854284357716) (lf 69823216705567) (lf 69823216705567)) (node (lf 122610245099727) (lf 7969849201842958352398) (lf 122610245099727) (lf 122610245099727)) (lf 3211577))) (node (node (node (lf 1253521) (lf 3187075) (lf 1253521) (lf 1253521)) (node (lf 12416524453) (lf 13691125836) (lf 12416524453) (lf 12416524453)) (node (lf 7047028805) (lf 1022413882368851988) (lf 7047028805) (lf 7047028805)) (node (lf 1958125) (lf 8560181053094384680996) (lf 1958125) (lf 1958125))) (node (node (lf 11879456909) (lf 918821194328277022) (lf 11879456909) (lf 11879456909)) (node (lf 96218744414351) (lf 837756400431480862) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781650092566125297862) (lf 1022413883576811558) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2023603)) (node (node (lf 12416458905) (lf 113258624155726) (lf 12416458905) (lf 12416458905)) (node (lf 855785096216887446) (lf 918836586887086138) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 9076798001593970114710) (lf 5903651734897633214476) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244301)) (node (node (lf 8191210140627843104918) (lf 117658348077086) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819308705) (lf 1035945570361720918) (lf 12819308705) (lf 12819308705)) (node (lf 1859683) (lf 5903651740395191353366) (lf 1859683) (lf 1859683)) (lf 3293509)))) (node (node (node (node (lf 1335431) (lf 3211609) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 11543740460) (lf 1351717) (lf 1351717)) (node (lf 13624713411) (lf 138001326563388) (lf 13624713411) (lf 13624713411)) (node (lf 9003074085041039229092) (lf 8191147084731138834454) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 13624369291) (lf 11543085061) (lf 13624369291) (lf 13624369291)) (node (lf 6862972516324592599178) (lf 1032276) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13758980291) (lf 1022431474689376278) (lf 13758980291) (lf 13758980291)) (lf 8389501029)) (node (node (lf 1220629) (lf 94566926155820) (lf 1220629) (lf 1220629)) (node (lf 11879702697) (lf 1026907584781385758) (lf 11879702697) (lf 11879702697)) (node (lf 5839167571) (lf 1044959920468590648) (lf 5839167571) (lf 5839167571)) (lf 16443539636)) (node (node (lf 981886983952621706) (lf 117656670568534) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 34638576115739) (lf 112158508220492) (lf 34638576115739) (lf 34638576115739)) (node (lf 104576584825607806998102042) (lf 7969669057857863204878) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3162395))) (node (node (node (lf 1613957) (lf 3539301) (lf 1613957) (lf 1613957)) (node (lf 1368103) (lf 112162266251316) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 1022431474018287628) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454243941) (lf 7674566195271317061658) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 81604190059559036492267526) (lf 13825515598) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 103915728511117) (lf 15301804132) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436448781) (lf 1130525562596212762) (lf 5436448781) (lf 5436448781)) (lf 8523735119)) (node (node (lf 10256777031044749778950) (lf 102263507550266) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1482805) (lf 7600896323561772761134) (lf 1482805) (lf 1482805)) (node (lf 5704818709) (lf 972881979761164350) (lf 5704818709) (lf 5704818709)) (lf 1040507)) (node (node (lf 34636696870927) (lf 119855693938778) (lf 34636696870927) (lf 34636696870927)) (node (lf 68723570860085) (lf 981897975981359182) (lf 68723570860085) (lf 68723570860085)) (node (lf 52232909873183) (lf 7305631307199385174030) (lf 52232909873183) (lf 52232909873183)) (lf 3260711))) (node (node (node (lf 335897) (lf 3457393) (lf 335897) (lf 335897)) (node (lf 7046766631) (lf 125356808634426) (lf 7046766631) (lf 7046766631)) (node (lf 127008023109831) (lf 1022421578547707918) (lf 127008023109831) (lf 127008023109831)) (node (lf 1049465172316979368) (lf 8191210140623480274976) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5435957263) (lf 983045) (lf 5435957263) (lf 5435957263)) (node (lf 91277957943850287122169894) (lf 8412490003615593103390) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100949364644900102929465414) (lf 1022439171941974048) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 974899)) (node (node (lf 3825410069) (lf 112159246745676) (lf 3825410069) (lf 3825410069)) (node (lf 9002839869819446395028) (lf 963865986091106350) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110881991) (lf 1044959922079203408) (lf 122610110881991) (lf 122610110881991)) (lf 3293443)) (node (node (lf 122606352326799) (lf 8322416647) (lf 122606352326799) (lf 122606352326799)) (node (lf 12819325087) (lf 125352647884884) (lf 12819325087) (lf 12819325087)) (node (lf 1004422578034032798) (lf 8191327224318187470862) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3326265))) (node (node (node (lf 1646745) (lf 3416479) (lf 1646745) (lf 1646745)) (node (lf 15637881001) (lf 13825114190) (lf 15637881001) (lf 15637881001)) (node (lf 13490512069) (lf 855765299705135124) (lf 13490512069) (lf 13490512069)) (node (lf 1941675) (lf 8560289153779092930622) (lf 1941675) (lf 1941675))) (node (node (lf 14027202705) (lf 963857190602063902) (lf 14027202705) (lf 14027202705)) (node (lf 8781442908838841073806) (lf 918821193455861790) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8781650092566125265038) (lf 1022435873809694758) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1859795)) (node (node (lf 32437673615371) (lf 117656804573268) (lf 32437673615371) (lf 32437673615371)) (node (lf 1107989974287171734) (lf 927843786141843514) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 48934106603545) (lf 8191093036038052151308) (lf 48934106603545) (lf 48934106603545)) (lf 3244303)) (node (node (lf 1318945) (lf 10604118046) (lf 1318945) (lf 1318945)) (node (lf 12685090993) (lf 1035947768579670106) (lf 12685090993) (lf 12685090993)) (node (lf 811043) (lf 7010456384819777716246) (lf 811043) (lf 811043)) (lf 3227975))))) (node (node (node (node (node (lf 548871) (lf 3440975) (lf 548871) (lf 548871)) (node (lf 1297054836638023696) (lf 98967589650476) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1548449) (lf 1035953266943115364) (lf 1548449) (lf 1548449)) (node (lf 1876069) (lf 6493974572352735019030) (lf 1876069) (lf 1876069))) (node (node (lf 1812045835) (lf 3383707) (lf 1812045835) (lf 1812045835)) (node (lf 3959808043) (lf 13825343566) (lf 3959808043) (lf 3959808043)) (node (lf 14564270277) (lf 999880487781253140) (lf 14564270277) (lf 14564270277)) (lf 1859787)) (node (node (lf 3422740499) (lf 86870479208478) (lf 3422740499) (lf 3422740499)) (node (lf 62125695688749) (lf 1035914782559600670) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843434513) (lf 1022424879364341808) (lf 62127843434513) (lf 62127843434513)) (lf 8389599349)) (node (node (lf 10404369013426501148682) (lf 8322187269) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1405154423310975000) (lf 102263037788218) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 12691760790363645214744) (lf 5903624714399380570126) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3195157))) (node (node (node (lf 1597587) (lf 3391835) (lf 1597587) (lf 1597587)) (node (lf 88255274414891845003001860) (lf 113261375242286) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8338874188302428700867) (lf 1022401787203895308) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273252903) (lf 8191210135125922136086) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81000834017446539126980612) (lf 12080021509) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 14362280022) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893197963) (lf 1130491477735243802) (lf 13893197963) (lf 13893197963)) (lf 15906676941)) (node (node (lf 810731505810817156) (lf 810743599364210734) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3959857203) (lf 8412499018511429255212) (lf 3959857203) (lf 3959857203)) (node (lf 14430134467) (lf 891816086956720188) (lf 14430134467) (lf 14430134467)) (lf 8523800663)) (node (node (lf 34636831121435) (lf 117656670683222) (lf 34636831121435) (lf 34636831121435)) (node (lf 94905178115550791936065562) (lf 981896876469731404) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1126020317460381850) (lf 6789095451536813932558) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3244321))) (node (node (node (lf 581639) (lf 3211625) (lf 581639) (lf 581639)) (node (lf 10847144907794593103878) (lf 125356405981236) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630687899719) (lf 1022399588314824718) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454227529) (lf 8191201130125690634266) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 113810124955787) (lf 14362386518) (lf 113810124955787) (lf 113810124955787)) (node (lf 8707709976289488486540) (lf 15436054630) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707800064226900869260) (lf 1022418281220735008) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16040714415)) (node (node (lf 10671546515) (lf 927853682350473292) (lf 10671546515) (lf 10671546515)) (node (lf 33538661720085) (lf 918829989817319470) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232775721031) (lf 1022425980218163268) (lf 52232775721031) (lf 52232775721031)) (lf 14020088513050675347516)) (node (node (lf 52231030431767) (lf 125353386180708) (lf 52231030431767) (lf 52231030431767)) (node (lf 12685107373) (lf 1026938369496236116) (lf 12685107373) (lf 12685107373)) (node (lf 69825364353055) (lf 8191093037137563779086) (lf 69825364353055) (lf 69825364353055)) (lf 3359023))) (node (node (node (lf 1253511) (lf 3473779) (lf 1253511) (lf 1253511)) (node (lf 7046832169) (lf 12483280954) (lf 7046832169) (lf 7046832169)) (node (lf 1646665) (lf 1022439170734014478) (lf 1646665) (lf 1646665)) (node (lf 909411) (lf 7969930276531855818784) (lf 909411) (lf 909411))) (node (node (lf 5436088337) (lf 1015815) (lf 5436088337) (lf 5436088337)) (node (lf 97318524510375) (lf 8412499010814847860766) (lf 97318524510375) (lf 97318524510375)) (node (lf 122609573945543) (lf 846766896543399972) (lf 122609573945543) (lf 122609573945543)) (lf 2023669)) (node (node (lf 10268893333) (lf 963883579015348302) (lf 10268893333) (lf 10268893333)) (node (lf 12819308695) (lf 8486529190285791756334) (lf 12819308695) (lf 12819308695)) (node (lf 118211661586583) (lf 5903597691702104670220) (lf 118211661586583) (lf 118211661586583)) (lf 3178761)) (node (node (lf 122608365592731) (lf 94568603549726) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819325087) (lf 8322416724) (lf 12819325087) (lf 12819325087)) (node (lf 14966988961) (lf 8191048004439824875540) (lf 14966988961) (lf 14966988961)) (lf 3309885)))) (node (node (node (node (lf 286739) (lf 3244369) (lf 286739) (lf 286739)) (node (lf 2617548835) (lf 11543412780) (lf 2617548835) (lf 2617548835)) (node (lf 1450145) (lf 125352782266468) (lf 1450145) (lf 1450145)) (node (lf 107598678076773038304280612) (lf 7231844335302459260950) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 9597722763) (lf 3506559) (lf 9597722763) (lf 9597722763)) (node (lf 12550774955) (lf 14362001492) (lf 12550774955) (lf 12550774955)) (node (lf 15638143177) (lf 1022405086409916438) (lf 15638143177) (lf 15638143177)) (lf 1663147)) (node (node (lf 14161191059) (lf 86869740339207) (lf 14161191059) (lf 14161191059)) (node (lf 62125695672337) (lf 963857189998084126) (lf 62125695672337) (lf 62125695672337)) (node (lf 14027448525) (lf 1022439173015715888) (lf 14027448525) (lf 14027448525)) (lf 8389566565)) (node (node (lf 120407194820747) (lf 8926511188) (lf 120407194820747) (lf 120407194820747)) (node (lf 12416622761) (lf 981886980865081402) (lf 12416622761) (lf 12416622761)) (node (lf 14564384921) (lf 6493929531958414721038) (lf 14564384921) (lf 14564384921)) (lf 3326229))) (node (node (node (lf 106501) (lf 3539291) (lf 106501) (lf 106501)) (node (lf 99517413531813) (lf 125356003328046) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926090784102505085681668) (lf 1022413881831981068) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407277777063) (lf 8191327228716233981974) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 918813498284261508) (lf 12482723845) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 90673421184014633310388236) (lf 126458467762266) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1679437) (lf 846761398985261082) (lf 1679437) (lf 1679437)) (lf 7584211047)) (node (node (lf 98966248267908) (lf 1026916381478387758) (lf 98966248267908) (lf 98966248267908)) (node (lf 12148170915) (lf 7896125292435443646508) (lf 12148170915) (lf 12148170915)) (node (lf 981902380672499858) (lf 999902478013808700) (lf 981902380672499858) (lf 981902380672499858)) (lf 2023639)) (node (node (lf 52229017165847) (lf 1035947769988956250) (lf 52229017165847) (lf 52229017165847)) (node (lf 9224227824150620029098) (lf 112158508449868) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389353549) (lf 7969687072256372719630) (lf 8389353549) (lf 8389353549)) (lf 3195173))) (node (node (node (lf 1630343) (lf 3359083) (lf 1630343) (lf 1630343)) (node (lf 15503515811) (lf 12080611380) (lf 15503515811) (lf 15503515811)) (node (lf 98531217785703672605851654) (lf 1130491476929937422) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642281) (lf 7010555469509138186272) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7600842263877932630150) (lf 14630469639) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 26941189349415) (lf 1032304) (lf 26941189349415) (lf 26941189349415)) (node (lf 1695823) (lf 1022421579755667488) (lf 1695823) (lf 1695823)) (lf 111225344864161882050265136)) (node (node (lf 7895918115861830975622) (lf 981896877879017548) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 99517816152213) (lf 963865983540953134) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232641372183) (lf 1044959921273897028) (lf 52232641372183) (lf 52232641372183)) (lf 14093884496544902529086)) (node (node (lf 88521357615255) (lf 126452763590758) (lf 88521357615255) (lf 88521357615255)) (node (lf 1564735) (lf 117656066375764) (lf 1564735) (lf 1564735)) (node (lf 14967038159) (lf 8191183109130111352846) (lf 14967038159) (lf 14967038159)) (lf 3309873))) (node (node (node (lf 1253509) (lf 3424633) (lf 1253509) (lf 1253509)) (node (lf 12416524455) (lf 119860458373196) (lf 12416524455) (lf 12416524455)) (node (lf 7047028807) (lf 1022405086275698708) (lf 7047028807) (lf 7047028807)) (node (lf 811051) (lf 8560289137286418513952) (lf 811051) (lf 811051))) (node (node (lf 11879456911) (lf 1032199) (lf 11879456911) (lf 11879456911)) (node (lf 97318524477583) (lf 837756397747126302) (lf 97318524477583) (lf 97318524477583)) (node (lf 113813078204559) (lf 1022431475628900388) (lf 113813078204559) (lf 113813078204559)) (lf 2007219)) (node (node (lf 10805780629) (lf 1035941172919189582) (lf 10805780629) (lf 10805780629)) (node (lf 12013854871) (lf 98964502904884) (lf 12013854871) (lf 12013854871)) (node (lf 9076798002144061571222) (lf 5682272791614206427148) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3293449)) (node (node (lf 122608365592719) (lf 112160789856286) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819341473) (lf 8486529212276024311894) (lf 12819341473) (lf 12819341473)) (node (lf 1777825) (lf 8191210134026410508308) (lf 1777825) (lf 1777825)) (lf 3195205)))) (node (node (node (node (lf 1597573) (lf 3359063) (lf 1597573) (lf 1597573)) (node (lf 12013838499) (lf 126455380754476) (lf 12013838499) (lf 12013838499)) (node (lf 5033746499) (lf 8322482288) (lf 5033746499) (lf 5033746499)) (node (lf 128108474179749) (lf 8191075027137100775446) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 11476787339) (lf 10603446277) (lf 11476787339) (lf 11476787339)) (node (lf 11745452171) (lf 917588) (lf 11745452171) (lf 11745452171)) (node (lf 6107553867) (lf 846759199962005526) (lf 6107553867) (lf 6107553867)) (lf 8389533805)) (node (node (lf 12013756563) (lf 810742499852582956) (lf 12013756563) (lf 12013756563)) (node (lf 11216124826914660876304) (lf 981871588507598878) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14027432081) (lf 1130507972423172152) (lf 14027432081) (lf 14027432081)) (lf 7852564533)) (node (node (lf 837756402512576650) (lf 1026938371710943318) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 34638710399027) (lf 927853681478058060) (lf 34638710399027) (lf 34638710399027)) (node (lf 6376087579) (lf 7231799294908138962958) (lf 6376087579) (lf 6376087579)) (lf 3277079))) (node (node (node (lf 1155205) (lf 3391845) (lf 1155205) (lf 1155205)) (node (lf 8412490009117514285188) (lf 11677958190) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125907840311491) (lf 1022421578413490188) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076843046387410583718) (lf 6936696432321592819738) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 25840603766799) (lf 13690830853) (lf 25840603766799) (lf 25840603766799)) (node (lf 103915728511141) (lf 14630764634) (lf 103915728511141) (lf 103915728511141)) (node (lf 5167996997) (lf 1022425977399590938) (lf 5167996997) (lf 5167996997)) (lf 8523735143)) (node (node (lf 10256524826167014998022) (lf 981883683739484212) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1466515) (lf 94566322176044) (lf 1466515) (lf 1466515)) (node (lf 5973385285) (lf 936853182742134846) (lf 5973385285) (lf 5973385285)) (lf 13872496543863466033208)) (node (node (lf 17044242358287) (lf 119855828107354) (lf 17044242358287) (lf 17044242358287)) (node (lf 9224227823600260169882) (lf 113257214541902) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364451415) (lf 6936696425724523053070) (lf 69825364451415) (lf 69825364451415)) (lf 3162407))) (node (node (node (lf 204817) (lf 3375473) (lf 204817) (lf 204817)) (node (lf 2751782949) (lf 12482936890) (lf 2751782949) (lf 2751782949)) (node (lf 118211393151171) (lf 1022418280012775438) (lf 118211393151171) (lf 118211393151171)) (node (lf 128108541542600) (lf 8191183119025716002848) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1140973581) (lf 15435874309) (lf 1140973581) (lf 1140973581)) (node (lf 34637904994319) (lf 7600833264370896437278) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535523106831) (lf 936836690067718176) (lf 44535523106831) (lf 44535523106831)) (lf 958515)) (node (node (lf 3825410071) (lf 112159112495180) (lf 3825410071) (lf 3825410071)) (node (lf 6936804533563976614036) (lf 95665968021550) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038389123694614) (lf 1044959921408114758) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3162371)) (node (node (lf 88521357582479) (lf 126452763705446) (lf 88521357582479) (lf 88521357582479)) (node (lf 69823216607263) (lf 119855089664084) (lf 69823216607263) (lf 69823216607263)) (node (lf 122610245099679) (lf 8191210130727875624974) (lf 122610245099679) (lf 122610245099679)) (lf 3227961))) (node (node (node (lf 1384593) (lf 3219847) (lf 1384593) (lf 1384593)) (node (lf 15637749925) (lf 13691191372) (lf 15637749925) (lf 15637749925)) (node (lf 5973352521) (lf 1022418280415428628) (lf 5973352521) (lf 5973352521)) (node (lf 1941731) (lf 8191183127821809025072) (lf 1941731) (lf 1941731))) (node (node (lf 14026940557) (lf 927828393583034398) (lf 14026940557) (lf 14026940557)) (node (lf 105015105872015) (lf 7600977379558972555294) (lf 105015105872015) (lf 105015105872015)) (node (lf 8191291231262545068174) (lf 846767996055027750) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2056419)) (node (node (lf 14563942553) (lf 113258624172110) (lf 14563942553) (lf 14563942553)) (node (lf 1107989974287270054) (lf 927843783457488954) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1777753) (lf 8191048000041778364428) (lf 1777753) (lf 1777753)) (lf 3326221)) (node (node (lf 8191210140627843104910) (lf 119857371365406) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564857) (lf 117656066588758) (lf 1564857) (lf 1564857)) (node (lf 827491) (lf 6493947550754970746902) (lf 827491) (lf 827491)) (lf 3342661)))) (node (node (node (node (lf 1204363) (lf 3227993) (lf 1204363) (lf 1204363)) (node (lf 29140078370853) (lf 11543756844) (lf 29140078370853) (lf 29140078370853)) (node (lf 14161584323) (lf 127558583541864) (lf 14161584323) (lf 14161584323)) (node (lf 8707908163813707907236) (lf 7969822184643240591382) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 7453250302387237781643) (lf 11543814188) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1417261) (lf 119861129461846) (lf 1417261) (lf 1417261)) (node (lf 14698520779) (lf 1022435872735952918) (lf 14698520779) (lf 14698520779)) (lf 7315693645)) (node (node (lf 46732801155093) (lf 963864887183458348) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702673) (lf 1035914783230836766) (lf 11879702673) (lf 11879702673)) (node (lf 6107603027) (lf 855787289937690684) (lf 6107603027) (lf 6107603027)) (lf 8523817079)) (node (node (lf 981886983751221386) (lf 117656804786262) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 34638576050203) (lf 8486466156383682871372) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066907) (lf 8191029986742780477454) (lf 122610245066907) (lf 122610245066907)) (lf 3277083))) (node (node (node (lf 1105927) (lf 3359079) (lf 1105927) (lf 1105927)) (node (lf 10846892702916925472774) (lf 113261777895476) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1026930679425286276) (lf 1022435872064864268) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500755045) (lf 7969714100451206758426) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 81605370651179753903570950) (lf 13825531982) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 103915460010125) (lf 15301836900) (lf 103915460010125) (lf 103915460010125)) (node (lf 5167947789) (lf 1044959918455324698) (lf 5167947789) (lf 5167947789)) (lf 8523735087)) (node (node (lf 10256777031044682629126) (lf 981886982274367546) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 33538930286643) (lf 837765193840148526) (lf 33538930286643) (lf 33538930286643)) (node (lf 102762974708232082422267924) (lf 1130522266477199422) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1007707)) (node (node (lf 52228882915343) (lf 119855828156506) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723570860077) (lf 981897976786665550) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364451359) (lf 7674566188674247294990) (lf 69825364451359) (lf 69825364451359)) (lf 3309863))) (node (node (node (lf 598041) (lf 3482023) (lf 598041) (lf 598041)) (node (lf 3288670245) (lf 126456320278586) (lf 3288670245) (lf 3288670245)) (node (lf 7896134315035445444742) (lf 1022424877082640398) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108541313192) (lf 8560145022098342395936) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 2214731789) (lf 983047) (lf 2214731789) (lf 2214731789)) (node (lf 91277957880799342247591950) (lf 7600842271570151194654) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 100949364644900102929465358) (lf 1130525562998865952) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 811091)) (node (node (lf 5972893717) (lf 112159112544332) (lf 5972893717) (lf 5972893717)) (node (lf 9002857884217955877012) (lf 8412697177994545545262) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881943) (lf 1022439175700070488) (lf 122610110881943) (lf 122610110881943)) (lf 3326211)) (node (node (lf 87421577519247) (lf 9060712560) (lf 87421577519247) (lf 87421577519247)) (node (lf 1564847) (lf 126451354222676) (lf 1564847) (lf 1564847)) (node (lf 14967054545) (lf 8560289127390813863950) (lf 14967054545) (lf 14967054545)) (lf 3359035))) (node (node (node (lf 1646761) (lf 3441021) (lf 1646761) (lf 1646761)) (node (lf 1400875) (lf 117661569302606) (lf 1400875) (lf 1400875)) (node (lf 14027399367) (lf 1022424877485293588) (lf 14027399367) (lf 14027399367)) (node (lf 1958115) (lf 8560181070686570725444) (lf 1958115) (lf 1958115))) (node (node (lf 1204243) (lf 963857190736281630) (lf 1204243) (lf 1204243)) (node (lf 8781505959783715651726) (lf 918821193724297246) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8781650092016033906830) (lf 1022439172344627238) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1859763)) (node (node (lf 50031738740763) (lf 119855693643860) (lf 50031738740763) (lf 50031738740763)) (node (lf 1107989973884518550) (lf 963872580610719802) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 66526426882121) (lf 8191183108030599725068) (lf 66526426882121) (lf 66526426882121)) (lf 3260687)) (node (node (lf 1297054836638023696) (lf 10604183582) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 12685090977) (lf 1035947769384976474) (lf 12685090977) (lf 12685090977)) (node (lf 1876195) (lf 7305604289999667413014) (lf 1876195) (lf 1876195)) (lf 3260743))))))
set_option maxRecDepth 524288 in
private def p27459 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x188e2ff862285d30124174401d807600727acc7431eb13ca60268f288eaf1d5c0084f7388d63dca04cc0cb012e0264348442388c6180c2118702813f1c0c08d809e9f571a2414d82990e063a2629385290055027e3448687013e3c720f6c1ed06ed12b621284ad003e14ba405c6b70c55139639e86bd09be1d54744880a85d303c4272809901990b9e17482e706ed3ea614a83e505fd3e9e024804d05f93e96350822105593e8e19983e70ae53e8602784a69d5b17447564f9f9f3629e2725ce4b1bd20d1472b401d80d2007411c4f9d8032006c0cc4f9b953616ac55a47658e761d927ccce8b10693e5e1438f9587a61afc3a7c73b0e9d3bc6387869d0e8f1cec3a347c390be1f0a749c2871d251d3e3a38ef10e9d202642f88088fbf16dc3a647658eca1f7a7c3c2571a013bae7c3806285d70bac17983b68153018c7c380a8823f047c7754f9387b20de2421c84310e2201a7c8c33306ed20ee42f883a9f1f1adc314476b90d21dac03147ab902608043f487aa9ee7142c7b980629eef018c7bb82229f1b1c3c34e85f706ba0d6c10e83b90c1e1d1c7c5c83910e221fa7c4c16b01010bb617682529ef7206c3c8c8750f212efe0ba8f7a90c721f443186e4965b08045df8794903b20743c3c8770f0d2ca659483bd16593e1e7bf87689f0b1e9c1044ee3820204e23b9cee30ee53e0e025804d06fd219643888650dc93e063d1877990ea1de240fc81f177f21a43d34bbb977e2eec5f64bbf8b6e17045df4f7f90ee1dca0f6c1ed06f53df60bb8f7b81f2020248bc3bf077a245a7bcc0fb01013dde3d787689eeb16b4556476d80c61db44104f738ed621a440747b190d21ec24e6c9cb139a02027b8c0f101013dbe11e837a833b05e4040419b833a007c0cd4bbb8b762eea7b6c15702ca154a7b2c3a51eca16727b5c5250846117a7b4c37f06ee04440b5814e9ecf097c1114f658fca1fac417481990e220627b1c0fd010122163f587e4908b217c422474f910a1f7c39e874f0dba0e827b0ceb310f13d7e366830505f53bf62fc8efc9ebb1c9435b874c9eb703bc0664f598d0e1bf42d34f57852a3c6a7aac44b0c513d4e24d84c29ea31224040479d90ea1e727a7c76d00c53a1e3a2868f05320a6c7434f4d8f4e1f5e43487d68fb720c43ed48538d621d32339c8530ce53c8e3a2870106720cec79185a89e9714ac015487b8e8a168c38083b68ec31d8443d4f498a061b427a3c3331e0d1d963b288790e8d3d163a2829507b60eca7a1c49d0d213d0606484fa904b221c41247538e7a1d4a79fc745053606541da4f3d88ba196279dc6bd0ea53a463a28e909e730a6c0c68f3787ce3c6277dc74506663bea79ac3dd1d1f1d147474f33829a07d2798c72f0ae93c5e3a281911e2d15ce397814d06fd15b60a684a78ae61bcc2b644a3894e128c0154f2f8e7a1c9435b874e8c5b17e43164f2d8c021b0c22e872b0c712db63888b6c9e5709c4135861c9e5318043028252909f1d944278672905b19cc43c8887109d1d8e3b1882c9e4f21f44134f25813a064c791c4a900553c861478ea18e8a0ccc750449d894212740154eb19d62209a269c4d30da13c7e780888a9e3b180c302802a9e370f6478cc74506660eda78bc5250bae16a278ac7270b821d32789c87b10fa2162788ce8b10ad1f1e34d8eff0d9a1f1c44388569e1f1aac76a4f0d8d623c2e39e874e9e13032414a83e905fd3c1e397814d06f13c1677888849e071c042ba4f0190e2210a77fc281060e0b72428c8510ce53bf6225862c9ddb1d5477682dc9df70f9c1d742d18cca19c436882d109bd3be628e85509def149439785d7029a15d23a6c73d0e993bd628086ca9de70ee42084ef1910e21e23e4c85f0f913bbe39e828707a60b943aa8eed8f92217c4464eeb8716018c3ec876d90aa1db2774c3370e0604541bc4ee788361182178c04d0c5e0bc41294361807609ac10a823886af0d5c3778360815b00dc15e80ac9dcb056c081812104061e1c771c8770f49061e29285a2830b061c0048184821b043c08687029dc30cb41d74edf8e5e053a732c32b06f1196639686589cc7398c732846b1ccd398e23684771cc53b7601c817101013b6e10a8237046a1c6c1ad4ed9842a08da210c04f0842126c22f44ed84da09ac161429d89da108422f421984320a7276bc47d08fe130a76ac745051e1a42769c179091e3b3a768c00b00020a941114ecf809a09bc04041278216049a766c265070d3b2e14586ab093e1a42764c04f09060202763c0371d853b1615f8ebe9d87042c1a881269d83123432f4ebf806e02b23d7c8770f5d3af6005800104461a8411347f990ea1fe275dc51501013ae624680809d6f04240964e9f8e86172c74f4eb58d8e13fa0c7c18b031e00aa759c8870fbd082e105814303f13ac63b088889d5f05340fd4e859d0a16a2756c14d0add3aae196835e8c3717fc30d4ea98e5e1c0a753c743093e169a752c17f07513a8e19987029d430f641d74e958e863a5274fc4a50b413a7638986a507821d1a74dc74506660eba74cc73d0ea21d4c36986630e8d3a5e44487e190fa1f8274ac525094a17542d04e93864e0e82748c333052a0eba747c3330761214643e88509d1b1c1c35187469d17221c4424e898ec6223a743c5a71d0b14ac296802a8cb3180436282510c71195e32b807f0cb1) (q (ReplayFast.packedGroup 6 0x1b741d05061820a04da728c0db01b2394282fc089017d417607380dd1b65416e12c8244a0b31cb431c505788ee357282ac20f048533f66a98cfd0c4e3582829c6a50e221d1a828ce890add413e3928f2f1e3e2172826c7010add412e14382e09d8711f47615049851a1a42823c831111541161078222a0870ae411b5041888a155a81fc74506663aa281ec173025d40ee361824f0c7140e609090378f0e1e4a81ac6c30d2140ce0488198816703ac05950318d7e1d52817c1b71b7140b638f8750a05709441bf50298222053a811c28120011d8e4178763110a223c81148878d7e221a813c6c30e561174319471784421c5c307502587ae1d42811c3d50ea61d4433586dd075140761eb901ca0431b743aa501f877a218280ec6bf0ea53fce1e38ff2a0371c84432501987a20a1c434501785160bfa80ac28b0d21404e20683789f5f1c6c7d750119e0a1d427f5c6c31fd5403e047802aa0070f6c801500d8af6154a805c2330c39402620282fea00f0a6c1d950058c7618d2801c2951fd1400605d86c105c13ffe3b788789ffb199c3a64ffb88b200aa717c32d06b5377671781ab1bb93f3e28e8fce9ff308cc35486229fef1a9c21f4ff58d8e1a427f9c28f075d3fc6196870281a7025c0694fef851e3fa2049c0931d7d3fb624f85a09fd7117427a4fe9878a3b827f3c41f08753ed61ed8fb49fcb1c6443247eb8fd6203a7f1c83b0c193f8631d84450c653f7e31d8fdd8aee1cca7edcf050e8d3f663628632842f085c11a4fd78836117a7eac6390c6609c43304fd3888a13d27e8c42f0fd2018a7e7c57b0aa13f364388fcb8e6620ce419886a9f931a9c21c861a9f8f1cf41ea83270eaa3f1643188889f870e041ac4fc1812a032a7dfc76110d93ef613e865a9f771c2431f87349f7309f432f4fb78f9e1da27dac295075d3ece04a80d2862b1da43e783149f6318fc771c69f1dc53ebe11983589f5b1edc2174f8f84d2096c4054f8d8eb21dea7b9c09501993da6287849b09e93d9e18f831d01013d9619383a89eab03c40684eff84f6196a18bc0e90ed21f3c18b4eef8b923bb629285a09dc710b43064edb850e0ea2768c27b0cbd13de34184f69d87106c2314ead826604d4752c7570ebd3a4e2bd87329d0b011c7b940a9805e02a25dfc73b1f1922463a08f6485a31b0416848878e7a3bb204cc049013121f67c18f688f8f0c1c3e348778e863a1243ac03b1db521c63948f5490df1afc77748698e823a92405c5f91015219e3978eac85d71d1417548618e823a4a42fc0431dc521762fc8f8e85db0134176485584f22efa426c0331ecd212e35a8efe9093097c768483f82e23b0a105c3e104150e963a083a48c1b17dc306412180620482314c5f90c5108960198224844f00cc11342238066088a218c035086110be01a842e886700d421940a7805e029a051c02f0145029601780a48277010c09d4139808604e209fc043027d04f6021813c826f010c09b40bd808202f205fc041017d030602080c0848301141204243808a090a11fc045047d091e0228246824b00c40924435806a10d2122c0450489048e0188122889f011c2274451808e1142226c0470899114e02384528ea31cf43a8462b8bf218aa41bc87d106d1dbe443876e9067221c41f4817910e205a3adc8550eb51fce42a87f28f7b21543de47b390aa1eca408c85510911f3642a87cc8eff21543bf47ff90aa20423fec8550ffd1fc643487f08f7721a43dd479590d21e523c4c8690f111fae43487fc8f8b1fac3e247a190661e82339c85f0ce520e642f885c906321c443747d190e21f4240ac87110291fde43888388fd31fa43fb48238fd22132409c7e9104520163f4881290071fa440147ef9062212a3f3c8310fcd1f3e41887ce8f7f20c43df47b590621ed23acc8770eb11ede43b87ee893321d424c475790ea1d5a3b8c8750f6d1b9643386e48edf21843724499900a1262031c77100c51da63b780628ecf1da4031475f8ece018a008c75f00211d6e3ad80108ebb1d7400847598eb200423f2c7e50fd622443aa43a38b7e0f540bf83a30dc61cf41d286710dba19ac3aa8827911221f4413859c9e771cf479d43a18e820e821d4c74107510e8e3a083a2874f1d041d34e8d8e763a323aac73d0ea9167639f859c8c1f17dc30746118bee18427adc0491eb53dae0278f6a9dbf012c76f42f184da0bc2056c0f501593cae2ff8f2a9dcf013c7734f098d8e3c2278ac6bd1e29061e3a181869dc31d14770429d809e0a7276cc26b1db1049e01c81269d8f05c47634ec184fa3b02762c0911d89094e026825288c7013c2314465809e1192230c04f08c1117e027845e846f00ec11b45a58e8616922d1c7430b450ede3a283b68b531d0c2d445a18e8616822d3c7430b4d02be01b80ae8437181410d44278c06109a096c039025904a601c8128819f012406740d38092034a31cc6010c713ade01c8eb6829f012c0a740d180920342065c0490195033602480cc816300dc05840b3806e02ca095c039025504be01c812e8c3b17fc30e46218bfe188231bc6010c6d18d630086348c6718043194235807608d211cc03b047108ee01d823a887b00f421e443b807a10ea220c03d088110fe01e843e888700f422143af8e8a0eba1d8c74507610ece3a283b2876b1d141da4e9d8e763a7230fc5ff0c3d) (ReplayFast.packedGroup 6 0x460e3c58122a30303ac04780caa2ff00ec01b82c8a2e73d3c3989172a2fb037c8bdc087014541b62ff860520d945e6094835aa2ef121c21f517586b60de4674c167021204a263dcce918f60d046384ce986860d1467451738fb20e228b8c26304ba338a8b7c47908ea35228b6c20f1eed45ae06f80e7187942263c39088a2d3006403280aea2cf450465f516586a244e28b1c38d2271458604780ce86271b241894cf599ea344412c8d0099eb099c12e8cf48abb12042ae515f85aa31aa86cc69521b145062ff860122812f9626a854717612f860e981cf06f12f6e2ff860117ca2f6c31e8be09ef704e47bd8586a297042c0965141a282452c8aec6430c8a2ae289cc5ff0c0a44e28adc01f015d45662748460a2af1824669515586c241ca8a9c155027145463f98796a29f007c0954bc78bfe18045e4863f178d453637886fd0c02180c2b8856f09ce11828a5c5ff0c024526561863f1575451e2ff860504ee08e28a2c4eb20e922b62ff8603087d157630086030aba118a189c2d5062522a645488ad010144d601c9134a28733cc64583451a3945062ff8601227f2af4565863d158944f60b8812ea27717fc3008a97152a18f454951238ed6448a7dbcfb7062144e613a8238a26f331c660834518dd357e6aa8d5f0a96328289ac10b2267024478e513180fa01ec32d512f8d621c7c785500b8e36402a3b6c76d0b0d1fae22687eb0a111f763b487db1d990e2e32988230fba0e2a896c6a90c353cd61e28f34a25705b42b184810b2144a620d843ea24f1fcc4105125894a13ea891c7a7040d448610a8234a23f03d475f511d86661cb41bc511b86720a641d751198c4609dc30d51178d560b22865c709219507ee025804903f5444e0c88a3122253d2e34782991e96168288ac49f0b49444e0c89111076d28c63808a30a2231a3c14c829b10ed430e861886aa1cb1734872510f9fb61d32438c5f910e1229651988a5147144360b4814e8b3f1c042cf8e87076d44167df8732a1e318a439984450aee15aa86bc4450a0213d27e6c6b30bf2190c7e64f23910220e43654a318b5212ac79148a58d6228dc34b8a311f0a28b42e58a29220a229438090d69e7f14942b548a59452172c51b90db1e7e0ee43a388791d161d3478583cf21ae228c45285250a5614b451585c513d206441db8299053600aa79fca290b963cfc45188a521ae14ac296802b05323a82790c45d0e5615aa3efc7270fbd28c651b8697144e28c479090e5945a3e168768a289e431c0451b90db11462294292852b0a5a28ac78a88890ec21d1c1dc8f3f00560a641ec83ae9463289c8868a29146a28c487890e49d471dac7c24a319e421ac486d871f0e9a222c41887330c8628c4300872d1d45443651b85b30b8216ec5158a2d0a4a3fb451285b114513c865148f210b661bb486b4f179e2e064434783b6a1af28dc2d890ed21ae2892790ca370d2e1ac486d91050e9a222c44488310ec21d1c1dc9107145628a47908a210e3628d4517857b221719143994f218ec23c8451b51098682183a883d0f3146d43c651b85ad0b6243c451650f3a1e628b42d68a28a20b1c7c51a510383220ec2880c24f005543fe1dc8ea09d471d1475150fd911620c439950fb851e0f1c75050f98e3608cc87bc3cb06b143d62e48186a193432430750f38a4a28a42d890f1944a43be2e48feca1db16b451b456d8bb615b2875c1911e6943a68648732a1cf1cd4418885aa1cb15ec51550e3a08e3c2a870c2830741436e86d8a34a1bf18ec86ec3050d99436e3858a28a1b31ac438f8645217a3c2a190c2c305920c8405750d79fda28b27a9c50f1ea53f0e446888b107620c43078735043a3f0a863d0c7111943562e4856aa1a70cb4755835902e204a2868c2330d520b0a867c83710b1419e833888aa19b191430790c90e69432e322860ca19320dc4364fe39fc621ca790ce9d1e422812863c8390d9943160988e64a1873a2c3a650c18e260ef43a350bf9e221d32805c6a9201542f678886caa177118c22f84212069044e08a81130e0542e604780eb1d7e02bc83a80cb202b126c36390148f07200c3c150b78526093485ac6c505f542ce852875ea16305b42b1814e899b133433d84c48f57039c3d58508a15f0484856c3870fb61e32752c4690826048c752842ea15705bc09450a98c4e0902853c22b0d521872001c003014942963c88771026e08fc0d082cd0195428e01780e30ebd428633e868f0991427e1a8812a8f9f1c6c31144fd90061e6a27bc4f709f90c4e3b487cf0625427609b800f047d426e33a86830991405635590149d4b1fa43c7428988de1daa142c4790d920b741718285051203747524f038e5e05347818572a1331cb436282510c691bd633d868f05850df613080330086055c7a7437586fa1bd41ba509782be04042a5813aa12b258c2dd897ea1271b0c3968634a1230404091508f824640dc42f508d86561c0a2b0c5610b21422e30b8660a113048400480a2a10f042c09450858c2e10fa841c1030245420604880aea0ff089c83ec2430ee21eb283dc79102751dee04280bf014a3dfc3bd5079824240dc09c5077866e00aa122c7bf048941d604780eb019941ce37f86f106f541c6785906f9d2e0e82836c273047141ae13a82369ea300f47a850698c2e110a833c8310e6941963b7886aa0c7))) (q (q (ReplayFast.packedGroup 6 0x191441d8839219612e43655287a18e44bc184830b111a4a1c3e4804500820b92944c3bf141d4a1e897888d1076432c4458831218e191438f92850e6605948c987d91d994a163229283a0ce44ba863c6b10d2a44bc32290c69ebf1b1484c82510c763d7a940c28f1d3522462df817f0ea61d4433586690db6224293fc6592132120c22f50ef9d3a3c1480e50e78a4a43ba190d0e70d990a36010828d064149f6823912ea4f70f0414083071d3a3e94441c7c511053f6e7ed8f0aa4f343047b0901ea1c30c9c1dd90e097b319145ec4ead80863ab2893c473224d207e0b1881e9e970a6c7a550af82ba42ba7d5c7451f55108e0278422a3d304148f4520981ba48228a8c46d22a1487e38f921ea37315ec8dc47c78d6a1f1a772c0311dc921d61358874a4c705649314f7980963de287bc38d21ed46c60ae91b0a39f03748e751c588ea4712053c0dd014d48a62549228a30f095c8c34c7b806e31ea3bdc0d70ef542a612e90a88ac3123c2b04fbb8e423eea93bc4870b214976275925ca4ab120c92a524d84ee4932768c48d1da1467e0b3919ea11709dc84551b5894a46d2822c2572089432e34a90ca859319dc164519b83ca466a84fc171213d21c635c8870a0771cb481d504384e6410a728c0dd1ca14176074905c9f1f1c947c7480b8e4a202a42fc15310bd2176392885c85db09b4176483f807220fa511c8a5144549860759260a37b023c8de527582de421a894c47d225145860759160a4e7121c4564ff98e363fe27ebc47d1fad3b9e23e8ee69db300ec76c52718d8e0324181523d835606bc6e74331866248f240ec15f103949be11e83768cc7198c3329070a1f30cac1c690f8a4db02ec36083d70b8e1d5444687c910120b9433884e2833b09e40ce526b84e608d2934c48d04f619828c7c171231d499e23b80e90ebd49962458590a31f463c08652638a96041409d5261811e41d436380caa4bf1b1c7e0525d83d63d5292dc04302b21daa92cc25d0c12495e1078224a203013488052558c621182929c0f109d649460f28f72a49f1b1c27c5069891241a2926c6170471492e0b2876a885f04a4097801f002a08bc75f4007806a1fc43b58007085d492607a9222a48f03bc7e052458d0a1a3c27f52439efe4842920c7bb047d46460d29190a47f13048f740b181ee02c275cc27b1d71027604e809b0d2148f6197802aa47721dc91cc19300553de60b48f78a46f11c429b84b9224f449c2174ff18e8a3fc287bc32b21ed0c0623f846085f30c0434282f8a46b1ad417052338bf21abc427523187f60de27fbcff70991131626284c90d4e44a2917c6030bfe01f421f522d81da3dca915c38d1cc9043e0b78129210e043c2d352298046009c29581970b4d489e05d83d71ba94896079922381223afa7e6c7290af63f32910c6972181487e383910ea43b3a2c78a4eed8bae3bb25d6c1011759486e238841309aa4762848c153212148667a7921790421622210c4f71d8647bc21086c309f502c626080b0848b091440052158b2e2a7a909c45f23aa118a908c08501ae0292907c4d523d54836107823ea417120404051cf8112473a904c1bd239d45160f59144a40f11fc274845ea34313cc0ee9074a0f741ec3c242cb868a4682160c2c10cfa0b2a902c5410275480e29e8432a40313f422851ff8e5a19728a8c53b0826425c8a88432a3fb074485c5127a24e161a8fdc489087d47e62418462a3ef08d4896823882f305e48fac48f0b2147ce07980aea3e303cc75f51ef883611f421d51ed810e02928f5c46b089947a60aa81a3165a04e28ccc27d01012eb60a991991759479e33d84fea3cb073c81451e3810a035c05f51e18226053a8efc1e52171477604780eb015d476e0ef91c0a3b3153c226519f821207a40a7491384ee3b22488c913122202021a9c10b233d0a260238288802b005400d80808027004c00c8080821b0434094434d86a60d3438150899efe42228ebc4bf0149107620e843ca3ab1b0c31a51d382b6420a842c4892109474616c80bca24309ac89051cf89ae02fa8e6c07700fe02c4011843aa39706dc82f51c983ae42e28e3ca5d148e0ef455f51c58826189c22751c383c63f02053c0850976029a8e0c16d205146fe4f889f70b76280a8dec0eb1d7d46ee2348413089a10bc3db87faa3731c8c28e870b0e6e21ac40b8554a36f1c1c3a34f9f9f3e46dc8dc85b114dd46e654891b78b5a16bc53551b58bb216828d9c1e1205146c60818345024146be03d807d0c62197a845c4892115207e29c8201103e161a8d6c61506c146ae3b491a98fb60e1a8d3c7bf048546960aa810503462cb409b51a38206057c29c881d824620742c351a184c20e1a8cfc1730251467612b820f044d466e2798f72a11f054c08081bb211d466681b8122a32f0394891519588fa13cc7eb4eb981fa3ae28c9c03508e63d3a8c8c0890179463e1aa913ca267280c4f683d313d134562a58ca299cb025478e4c7ba2d244ca164c689059131de63d8ce51a2a0d1c63b518d81b2318a164c2c920da0b1a8c5c6c919b14626637815f19b52f663218bd8a2e30d0c0ae812097b7054c5d6c101026d2eae37886ff03b6075c1bf4ba98c022ea45ed842d175a18f45d54ba98c8a18fc5d4842d17bd45be8b78d4f08e235727c3d1711f0e33ca8c3c347208946160b1815b1909) (ReplayFast.packedGroup 6 0x80c02b8204849b0a4c126538587823f6a9c1d07524a61322868c28b21a114ce38586450a6543a632290e921954e068a5812d06760ec269ec51d0af634f44324fb18e163ec29bfc6430c514df638f88529d633ac43ef537b8d621f7a9bcc49f09854dde19393378e16147499b53758e5a4c728f9c09123e54dce193834a9d570f64755537187a644ba9b7c3d71e1543861ea90e08c3715ec28e870b102a20c430d853ea0e30f4c35f828720e1186e30d8e92a6db149481f409d813a065a9b5c7ff0fb14da63ff8508a6cf0f8478353658c8a17dc38f873d0e162234445883b106214cc432536381921b1c9b0cf410d1e0bfa9afc32b071a0dda9aec29706053cae44487e121c11b0624b86c09d573fbc19992ed078a0e348018fe90dce1cb488d83b11d5619f41ad8f2b19d20dd29add2a7086e109a9acc70b0b0a0e1439b528d9d764a342d053578d7a171c3a653558c7e202a7efd0271fbe3c82316c6b70c593e561df82830d4a3e5298bd2af2236094a976d0fb06660f141c6922b06ee33a4976439180f60e4498b47dd84ca1f727f0c7230af6147440c88310aa23f847495053877e414a7ffc3271ffe43029a9c28b063642d29a8c3d124f14d3e07680cca69b09b4191534b8dd617fc76c8358a6930a0c1e883072001175e3978525029a175c2b75077866a41da8bfc68f095212ac8bf802aa5c706442eb8186845b1f3c1165293807600e41af4e1b82ce4a4a6e4ce4f1c3606ac6e44f99a25e3e649714eaf87d63aba9a3c6bf1e154a5e1f59296a68b3a2c897534384d6094a9a0c6b10d2e3f6a99fc645219614dc399476382fe1d8c962533d832a064c78e52e78fc24b9a7b7c1311edd431628e8723106220642bd92a9070243142a9533982624ce299dc23d26054ce61c08e64a07304040a99038a66715ec99951b982620e048dc53378e46419474947cf807a00ec311422d845a1f3a99ac0ed01314cce22585508a2b147428a5331a232092c792532f84960bea996c49f09914cae2d88a7aa6531ccc993c5370c194c960a585290235406e2fc901a9e6f1bc419983e71e6e06347c181891e393eae3978faaa6471e2440751238b061614891443f899210fc26553218d0e1c0a518c3e714614c7e0c892e8a56b174c95a531d8d8618ca98dc66f0dc20e8298cc4a50b49437e28085f2849b093486f43b38c1210c21d6c295076e0ecc19c833b075a1a0c25584a9223201340155317829e0de298ac5ad156d186e31d84290c354c4e23c8508a56b143c95a46c18d8219ca988c4d50c5114ce399853321954c3e31d9098a61b013402786388f7b08fc3de8796a5831abc960530b94ea439c55253098b5a2ac2983cec309e94c1610a8252a6071abc32187210c554c062d88a529f033e0410052ff8d4e186a81cd039026d4bf640787f108614bee32187210e694be6353861ea58b05fc96247c7847a1f1a97bc7bf0eb94bd625285cb0b494bce2528f40a56f1c5434c92b71dc54bc61f5902aa5df1c8431452ed90ea0d5a975c5250e054ba62e691149e6717447994235805210dc11a52e782f60e9a749c70b1d254b961e792968c6f1cb431b52a98e164aa2971c42d21954b86048819ea5bf09441bb52dd8e5a09441bd47c58c8a1f1294ed099253a1962749c7231d254b6e07391e8907b01f403d86608f8b1a6c307883d0fee1f1442d82ad0cd61b3296cd2290b9a3aea96bc5cd222a3aec0c750cf8a061b2a802c6b30c8a1a5421685032196221686786ca905f1f2441c82dd0d9a08f48024829847a0e041bb43a98e8220a44178865110a19bc1d452d582620dea737ce6f1b8a071470c52bf89364afa969c4cd08fa1312160c03b006e0b02965c17f156912d625a86d08f9f1f3c965861ca5a3008c0138196a59f06cc6e4500d883e4b2a28ac723201910fe28a843ea59b3fe480592cb891210ea964c50f247b126c2644e5787724aba707ce531c6606ec7034dbb9b7607147074dd19c2a07146e04db79b6e382c0e28e589b27374471181b31b2537460d781ab1ba138867108e571c1207146da4e21a47a38840d98d909bc337846f481c51b0d4b1e6bd8d67038a35c2962c51f0b7a125c2ce4f498d663d22961c1b31b1d4b0632186cca57f143c27d52bd8b461694380868f0769305e60b8c0b981618fc6084c138c8a304a95dc8390da1433634a90cca5731a5432290cb256f433c36652b589363d02959c6750d06130a958c6b50d9908b6116802aa55f0f9474852ad80c64aae4028508a5531c8c2bd8736a54f013c22d802aa54b03dc91152a38bd2168285ac251216940ae396902a9813190c60452a1858e477480b529f809601240fc4425884a14ba43dc87b0d1e16921d6c701075a169a88cc2fb1eb60c0a888d1190cbe186a795cf2b04a520ce39086af0c8618ac41987349f9b1c2c7e64a31832217348888a31076d45e62e980c903ed08d631191190469434e1998f570a4a0654295887d049600aa7a0c6c71e813aae19690d302163aac835835aa1a70cb4869823700f609d48bc529d84fa120c330529b907620e430782a50d994a660b5814ea52f0944396909906ee18ec1c08734a1bf1b1417d90df0c694a5631d86cc9dc30a5477052938212053a948c69d0e1e183a947c5a30b4a14b4946c4ab0055086e127821a9d7714ac25485a08a2f145c75d528b8d2a)) (q (ReplayFast.packedGroup 6 0x2d7e9728750968f061c5a2c38d07be257637786e725bd256e815912b0cb11ba605d86bb847a21ba0c3c71b030e2ae2316c047008a18b20c3c187079e2574374871b15821aec39087eb0e361bb4785888b103216c44ad495d8e3625745564ae987ba440a55dc3d925d9256e3908a7121ce3fb455085b30b9614742bd855108962a0a374c6e9119f1c6c56046e9919e1c6c4ad86e920062972374c7eb0e36257457488890ec2414c2d886eb0dd22d145388aad142a439c80a8aa115763f345414b458e362ae2574cf2f157125762d687ea92b7233c3f5871b0dda16c42d6900312b629741ea89f892b72ab42e68fed14e1233e3f5871b16ce233c2d68b5e919f1bb438d87eb119e16cc7f685b11689233e38f85ad1eba2d7c44588190b622d147f690e70b962d6c5a6851d266523363908fcb101521261c693668aa71c1437388191062154c99c87368fd71c6c55f44998d7a16ec3a642cf87020dea0c3c0010e362aea000c001030e126456a871b0e3e0b3c7cd8abf272240142bd8ae915510b3e38d8abf0d621c7c1ca86ef0dda1a54167830509a64df489785b307aa0f4c3f58f9f109216ec8768a8b256a2802424cb1716ca0e3495a8f0717751fae96c8fed0b42168c57f895d12b62d1c3478683265e063a269c88d111620ec418933e893300047558a64869b1a54167c645059d061e568800180020d3434b85b10e761c6c38286ed0dce2b4c53b8abd0d623fb48738ea70bee16cc2f485cd0b962a9c0bd89ff1512147478a8727111a222c444888f221e20e443287a107721ac4755838d2456298c208813107aa0e6c18281cd09a62142000c34d0b621c6c37686e7000229c45608fed21ce16cc550937d218a222a000c38d000219141a686970b621c1437681870fd616cc2f285e90b96212424f8ea7119a29fc55586bd0932487c1828ef2919b191434b857b1d261c8c874886d08521d8426184cd0e8e1aac1dc9249082121262d893b314da4df48238e928fd73fb42d093b314da12947498a69243a21aa0c3c6e70b92439c7778ebb14e622e4255935f2456052c88040018c8a0d3434b86ef0dda1b9c357872100020b3c18287eb0b92061c777868f09563fa49158f070296065a3f5c5b10fd63fb42d08a6d094a3f3453447eb8d5e1a5c2d985e90b9610441dc921f15563f3454640018e0a000229ac71f20ce4df224cc71f0d620b3a1a6c5ad0e360d3420b86451559105e2d68ab2869b16b455987050e364c54358871f0d2e16b419e88cf155a2334167834d0e6a1ccc99f81650b061fdc42d86cb06ab03a43ee434d8d2e1c7c35882cf0b5a1cec439886d10d620ec3b08e8b21964a443a3912f0a6a14dc152906514260e5c7f78a5a859f1b3495c885b0a6e20c488542a397ce2fa43228bdc842749bc9814001870220cc32187210e36189432b86970d5e0cf438286ed0dd61ba4373838106aa0d3420692fb064221cc436825910721d8400086cb0e8e084c15182cf01d20c4492087ca80031c8434b86430d5e0c8497d887310721b2c074886d0ec21d1c42286290bf21cec33984171066096402287eb0b6216b47e684470a12203c40688050f621264000884900c639340ad8dea8fd71a5c35785f90e761c8497d8643064221cc2d88845107219cc31486cb082e11ac26880e90fd53036321863d18194cfe38f933ea78b1ac42e287270e994f0e2408462a78302540cb53bf862a099413387349e77171c79d5199891a46629dec4a527614d8639388528727050c1c9837890ab17347f6456d8e3e1d3222bc14d0e5e176c36380c907d63abc0fc936108ae092c12493bd20a215b42b7809b08aa1c0417f885506f14ef60bb80810902122c27b445787d6176c781857324e2115c14b9076a6c3032436380fb01f24d828b6c25722d942763ca87bb21394eee04280bc857b0af492453b9890e00f402480ef03393f8e7dd863f1fc54d4e0b781269feb0a547fa4eeb9dd645f21d1c3d507454d2e37f934a876711d41d942358d4e08d2904c089241143461e590d09e6f0f7c9a9462d8e4a18b2771c6891e6d1c5638a8ee2a5e71764979421b866a086a38bc6a10e2d0a1635a8284a16701148594fc38e123f0a80bc31b202d2e9e2d685b1174d4ede51e85b1149d4ed655485b114d94ece9958ad4963b2c8c9c88b1ca763032475a53af8c8a2b023aec7ef0eb941962fb9065221541e608090789e931a647a4539d8e564e729d6c6b10d953b2e3a186010d8a3b2a7bdc1591ef54eae10a924ca75317dc34f93a4a74f172c2d453a58e821afc1438672a2171c2488553a38e124a6a9d0c7090d3e183a80bc28b0585224606483e306361b1c80b43a387463a5c4485179841a45e2334c6690b394e7e2818bb8a73b11742ba42bb8d7a16ec3aa42b5856a0aec348539b8b6229d29ccc7cb06212ba674a8a8a95bf2b7c8138ae8a72f16b452d50df8e661b2c2bb90dea6b73a2424e935b0055408e1839022886f1a9c24e8437005545e61f19178a72b02ec2e38dd6886f10dc261422d8e3608b2299c8310e1617dc29953938cc63f6a299c53310c90abe1408307055d4cfe385933e825704ac03d8238a7231c2c21690e8a537191494d4639a54e18e29c7c2791db94e3603a8322a717012c02481f0a71300f401b84caa1a30c6c8684f2b9e5644ba9c3d365225d081601281968407) (ReplayFast.packedGroup 6 0x2b8c0e68415016e161448581870dd21bd4447873911161e8440c8bf70266145205bc90b030e073420a86e90dea1c7c38d833d0e0a1bbc37381cb016e0e6c1c6888f111a222c41d88190e722d143d08b6b17ee145428e8551026211141bd823d10de02d405d8bc30d863f5431985110c7613e438a849b175d1ce6447888b1062073438f871b0e0a302c39940b78396242c0c381cd082a1ba437a871f0e361c1437786e7218e27641c6888f111a222c41d87c9108a206441887630cae304460593551f621adc3148739047a2ebc12d935f06f60f7c0988b6b0a2a0a1c8258bf7200202dc5e18e850b9e143c74147638dd2061c0e684150dea242c863888f111620641c6871f0dde1b9c5a287a116d62fdc14388871ede14520e5c90b030e073420a86e90dea1c7c38d86ed0dce15dc2bd81cb218e2fdc447888d0f4220ec4228c1118161c5435b8629175e1114873856b1802173c3b18bc2911f073438f8755204a1adc5b58b451821072e37481cd082a15ec382833d030e1bd41cd8bf712161c7c3a8888d1116211441887a118223eec7c781ca8f432224793888d030e2d145a38b6b17864b1460090e7175e124c9d441cb911e1e84446883b0af62fdc4ee89d90b061cc476687150fb22ebc7a790e701ca036c600817f03950e6e38f937d0d2a1ac49c3928521b222341cd82651d9a03a494d92870fb21f34188490b830e073420a86e90dea1c7c19e87051216243c56c8b228deb0e5c1ea86f516451ba60e68415030e1ba41cb83d50dea27f2374c415039a1c7c0c3875109a627f40e684150e3e061c3a884d32612073420a871f030e1d44269838d111620642d886ef0dda1b9c74f930b150e14542a9813107be0dec3748a3295b32b8c863928521b2160c2c283548aa707342bd851d0aa51bd69b2937c882b07340c3833d0e0a3b2c77986f5167e2b6459a83d50d62105259fc705030e073438f8ecb1de61bd419e8b2b0ea2223459f8b53152e105638f8751111a20ec34e85f715c6431c94290d92516432c0b2826501d211dc003841527312cfe42281cd030e1bbc373838d1e6e0f7c1bb823d26aa2a52595c3d513e51bd677981cd1d96061c7558b2b167e0ee45c1869d26fa1ac4322888d107620e486592910d961b3421484b9043a14041828b710dea2d7e35584c2967f07340c3869d0e3e1c143778ef1221e21fc43c86b70d7e20c47458a5f16be2cfa779c1cd1d96061c34e8eab0e3e1c14782910f0d7e3bca782c3bf14ad3bce7558a57039a3b2c0c3869d0e3e1c1437383bf1de2443c43c86b71d161d441e783d526be2b841288b069d972c247558b8507aa07344c3898b0e3e061c19e870517ce2b8c863928521b2059423b83549c9b08f4128935517c52d4e35886bf16a5229680188a495c71c7c9be9047221510569d28387082a3eb43ea4adf95be2b8a5f4c727154d2e5e782875297170f441d24b7987a61d4a578caf115312da622e939d1fd640ec0a584a296b71d4c3a8866b20c513be34784ef06052d0e18282fe95fb0a1c36043a9875216721e4c28f07923bea574c88d20390ca608183291db51aee37686e70ba215d22bec73d0d7a124c33987e3111a40841d044e18f661f620e6ca99039a2d0c55941cd839a16cc3768fed09c115e61e28ae889c32b442d884e10dda3a7c5cb44e1839a16cc37685a115a607342e386ed093e15e42708afc8af316c456841cd9686073455942d18dde21220e6cad315962b442d881cd154e439c53b41cd8b6229dc3938b5b1e2a22243b085b105a2112c56286e70dda13844ff888f0f4222343e486ef1d4e05ec2bc8a1b1d9628d41eb80bb039a04c487d838d14c61aec1bd4579a0a6298c80188a507ae408a168c6ed16b63c542d8818709c2222c40c888d10761c1434a87270a3a154429b860d0c7a27fc1688ac489c3215453b42d1830e1a545ad8f15111a20ec382888b10321c9c28e85510a6e183431d86110af215f42ab804310121f2484c833d146a00cc358926d07ae02ec811916d0a0e1382142c0bb050a0b441724b5b8dda3a7c5444b4d8dda3a7a5a3c6c30e361bb437385cf1e4211742c68fd496872a6459cc5ad15a11d8e2dd876296671ac43a94b278c7a3a02578c5b114ed2b9e0559116919f1c6c1f5929d12b91fae98886ca859f1b0c12784fb09ea031c7fd4187830e1c6c55e41878e362a4c16788791d162d1c467871b15e21fac5a3871b15e2061c7558b42830f0f3c167887f106220645a388cf0e3e061c38d86ef0dce0f54573838d24563c1c0988b5b0a3a15ec74985150b82155431d8b2716992bc616788791d1621fc4188819119e1c7c0c3871b0dde1b9c35f874d1e160f3c1eb83d31d562bc41c6922b1e0e04c45c5851d0af63a4c2e085550c762de4593c44526392b7638286ed1fbd1fae8978b68859f0b3c3f585b10e3629c438d87eb0b5a2ab45a386ed1fda439c2d985cd0b962b747558a5c859f1fac38d8f751d561fac2d8871b0dda29c43558fed0b9a1c6c3f588cf168e16c453890e70dda3fb42e58a5d1d4e16cc24f9229087e02440cb81110b621c7c37786e713f228bc5418aa107ae02ec5f4886f255208f41674add919e1c7c3f5871b0dde1b9c8298b2715ba2ccc59c80bb203a21bc445823d10320e3496a85149bd70f849154be98dda21ac74585ad0ea229c455685b31fd9)))) (q (q (q (ReplayFast.packedGroup 6 0xe6c08344b7800216dc25b8b4516b912de00085b7039a12dc0c3833d0e0a0a1c1e9928717ed12de3588bf6859f073408380010dde07844248bed07c21b9c1c68377047a15ec9158147177626ec4dc85b3030e1c142588bff12ba093c5b284a307a60b3c28090d9180112c631f88cc87374ad42d58ba283cf1a7438f86b10c8a16c486586cd0d96442c94887350856097c07485850a124dac1c341e19d56000437781e103ce21245c441e7820e1bbc42485ad171907862db8a5a820f00042d981cd0e3e061c2fb86ed020e078434e81e7073612c425b86bf07a63c2c44693a50922168225bcae10b8a171c5a78e95169112c61cd81e700021b9c55d882887373aac52b81e70dda00042d981cd03c2061c0838a290e3e1afc25883d31e15079e0e68187020e000419e87050dde079c1cd86bf096e3aac5c0828707a64a1c5ea44b783ce000437785b710921bbc000810703ce0e6c35f81cd030e0cf43828eab16fe0a1c1e9928717950e6e5a888490b6e2d3a0f3c1070002079c5a885bf15c1079e00081cd0e3e1afc0f3839b1e160f4c755857c873700042df81e1030e1a742fb888d1d5616549d28aee83cf00040f38541039a07840c3869d0e3e17dc3828b050b8e1ce41eb83a5111a222c41d883107363aac5e98b810c7e413c9d2860d096e46ea2becaef0b7e2e02258c69d0bee22342d185a1032212449d28a56874b1afc9b741e180021bbc0f08bd70b7e16dc3d08b0883c300040f08b090b8a171c5e78e9517710846325904e83c3000437786ed10922f3c2e091b51771041e00085b30e7a07340c385f70e0a1bbc37686e703c2400c5c2838d07be2d14732837717c6393431f86b710823c0441b885b020e2f5c7f68ce9173a1a7c9d0860d043a0d5c1e58b370506214425886cb17cd041e4c689890b7616fc2db8bb9020e2c220f0c00103c2400c1ef8b4504220e9431985bf082a0f545c043a5960e2bbc595841484231bbc1ef86e7071a0ddc11e81cd030e1a7416680010b661c7c382820d0afa08445ea863f0d6e0e949aa885b108a21cc86f457d8dde212400085bb0b6e2ec495a85af173507860f083df168a2a5420ac57d1e5d07861e7900314ae219c0f08881107221fc000874b039a061c34e82cd168a0e9420a85c117be2ed43228ef525e5078600085b3030e1bb477883b90b42078433d868f0d064a2418d92a090cf400c5958a5690532bbc2e285c716fe3a545bb47638c8a433a39cc5bf0b8e2eca38ad04f1e5e192e222888b0ad620c47ee463397a616fc58341e783ce2c142db8b0283cf16fc2e28bc4820f115c5e74001820e00047558a568003079c083800114520f845a286331529079e0e68107030e0cf438286bf07a60a1c9438a9683c31bb4373849f0b423a9c0f081e7245510563778849071a2f244ae8b4e85670acc07082ac84232d445a28bd2820f1bb4000841510aa073438f8211020e1d3435f86bd0b5a2a0495a8a2c820f08440e6871f030e1a7400081a10e7a17dc19e8705111a222c41d881910624ca432587390e2a147428a8f6d10ca041c09b91a90f311c560008415039a061c10886f50b5a1bb442a87148e731bb40008415039a061c10888550dea222c41885ad25521c56377884917d515e62f585ef1cd10a8e38286ef0dda15e2150c7050dde4a5a108c73d039a061c2fb871b067a1c1438a898b130e1ce45dc86bd0ec62f5c24b82a317ce4df434a8ae30a6a2234444885102ca20ec41c90cb0c1e1b2c366847304c20a8410885071eed1e864248bce8ec7105400086ed10a91ce62678715130e262c20a84af039a061c38d870505462f9c9be86950d622b8c29a888d02ca20ec41c90cb0c1e1b2c366847304c203a49564715839a061c37a8acc8af33c1c1c087370aee219a20acf9f082a2b3420a86ef000215e40e6818726fa1a543588645111a20ec41c90cb0d96140438a8b9d170a1ce425893a925e62d5238ac1cd26fa223441d818715c6191420a86ef00021c542bd884917451ce69cf8b9c882b07340c3869d082a140405b937d0d62191485e4415830e073400084150b9a08342f944158aee2b8c05bd39b152d000600080b7039a10540c386e70dea2aec5ca46f589a64df2374d0e713dd000605b84150dce00043748abb14bd1ba60e681870d3a1c7c382863f0aa63d72319cf5d0afb0e944454553911a222c41d8831265100060e68187016e105438f86ed0dce2d140008abb1d3e154c3a684d314c1154e35e86bf1679000620a85ad0aa6000405b8eab171d154e20a85ad016e0f6452d45518dda1b9c86a43a590623c040e681870dde1b9c9aa88291f750e6e2e78adc816f073438f81870dce0e6c1d280b715d60f7c5a2935f164208f431f86b70c563c04445937d164502de1d2839b016e073420a871f030e1a74778921f110221fc43c86b70d621af441d8e8b0ea20f3c41881cd030e1c142a9855115be2d1458f45518d3a18ec99443a5816e073438f818707aa0e948088ef0874b0e6c1ea81cd0e3e061c3738a3707be2d149af8ac7047a18fc35b862b1e3e1d521cdc0b7039a1c7c0c385f70dda1afc14383d30eaa223444487e10ec20e940bd8ef107364b2c7538a790d3e4ea42be8491274e2a2a1cdc187039a02dc38f83d30d7e1d5444487611de228020e5c16104123d341c340b7830e073420a80b70b0a) (ReplayFast.packedGroup 6 0x2b3a4c3c0df121f056c0ff46bb9e720ccc1f38f470d760ec41ff8f328d77243c0c4890b1dc63e8c127872f06660f9c7c18e89207e053495386ba9227122c7b8490f9f460f9c7a3826f08024c5a485c3e71e8e10041f38037007a0ccc78b8efb0cfa1a3c2658f9e919f41dc754488f8dce1bb443746758cea479a443c5251e6115b635e856c90cf019c035859090933d0438d93b0831f3aec0c7928e905b00ec48946a994c220b43548c1917ee276c4ef85c514622c8a354c849159d0a36354822b0519212642492e313f921262e385251d3e2a1a416cacf1092439c41685c710cd21be025804f0ae9219e9cd8e95176d20b641689fc909320b45528acf0b8a27f241bc50f099920b6530882d0b6606440fd88d9222520b61f38a6090573e3405f48298d563d4a412c439237a10823bdc4d90ef5176e2ed81f4902f013c90547e58d1e19f49c4466b81ea03f485042e3822e066216dc2e30cd60b6a3f1c3bf05060f4c3d0c6bf0cd11d9628885f28ec71a949c247558de61c041c9c3e107251d3e0d28dd68e733cbc78f880a8e3711fc23147158e4e17143aa46d78dae1d1a2d1c7290b451ba63a193210b5114ae1279058845b14ac296867b04591b8e28f8fe48db70c1c7a446d38bee1a744168ef0874f1d941d3469f850e2e2a32ec6010bfe1972334c74f0cd21b5c83746699e161b4c3a7464b8d2e1d1a324c277046d0ce619c8299076d18ce1998001071a0f141ac460d9d16209429085b70cd21f7a2d1c6b91df91656048802a8b0b1d0c975457d8dc61b6c1e987e51db5154e0fa809503f112de000803b00720d72258c00106b2463c1af422d8956127c116445586562122215cdc1038638520c3c741030d109e21586490c19061e2de817f092e2bf43f1882b20321b8c2ce4001830e000454e435787023eea0f0c6b30ec507362418460830f000456a8001262a00049958eab0002299c0e690e70dda3a7c0c3835700022a345558fcd1d26078456444158e4243c20c3c1cd030e19141abc001159d0b463918fce8423074491641e1830e00040e6887310da21ac41d8761102e3bc482983b903c2191456741e1871a061c34e87050dce18349488429043a0d5c0f08ce91bd507861c683570a8200040e686ef0dda1b9c70d837b009a093c98a80390e463fb424f8ea70b66042c7e78445084e00ac50f809b15cd041e7df91b680030b4408385b103c2105425280010b661bb41088fed0b8e29a2168c0010422171c0f08107039a061c1688eab08aa129420a445596fa2f0c1ea8f98882b1bb40f080010b661682168c0010b66078437682111fda171c2e28b991d2a2e8a167c71f0b29084610881e1020e00042d986ed05a20b3c2e08414859f073416781e1020e00042d9871f030e1bb422a857b1fda12c45cc9391178512c60f086ed020e00042d98fed059e16c4534445585a2078408380010b661bb420acfed27690d561aa86cc859f1bb48da81e085433bd47a04211859e0a840f08211020d0b3e16782a1020e07340c38aff082a4014591441583c23a5458042cf800216cc3768fed03c10a860f080010b661bb416782a1059e2c3c2d88106859f078408380010b66073438d86ed0b823fb41678e9f15ed0b3e2bd871f0b622c72150cfed15f508462d886e883cf0f541df8fda83c308440e6800103ce16dc2df85bb03c216cc38f81870e0a1bb437382a116022bac5878b471d562c8457a863f07a61c52150c1070b5a079a108c1070002079c2df81e1168a08442d68b2084231b9c1ef935f049208f491586ef1f06061c08381cd26aa210441b8fb1000216dc2df85bb0b661c1437686e7096215dc2d68b01121a2bfc58786c7257e05142b580c308aa02020f3c1e1020e07340c387050dce0844150869d03ce2b941ef8b4526be2c4c11e863f09624d544208837264d079e75581e7039a041c10881870dce2d041ef8b4526be297c11e9355108221145c7883710e64cfa0f3c1cd020e00042e385c5030e0a8434e82110e3e1c141ea82cf07be2d645a58b4703cd0b3e1ea80010b8e17141088415059e2d645a58b4716c10b3e1ea8415168a2aba150c21103c22c5c5b2900307be2d145c88bff07aa1052108c211020e00042d981cd0e3e061c15085c50b8e0e94445883109a62ef456e8bea854307844fb421183c2041c0e681870e0a08444fb869d0e3e0e94446888b107620c426993290c7e2ff2108c1e1000216cc0e6871f030e1c1437686e7162e2ffc2e283d7074a18fc1088bec83cf2d8431f85531e5d07863778849059e041c2d681e1153e00042db85c11501078625b84cf039a0b3c0f08107030e0cf438292b5054215f4778888110fe20ec41c883103ce07340c38ba1119e3ec45f9457d877e16c44488b2e85434ad426781cd059e078408380010e3e061c19e87050af616dc2be82a1077e16142cad27d221516164488b3a8543073416781870d3a1c7c3828ef11fb621fc35b86b110620a845fe457d8e7a1c7c2be83971de2220443f883b107220c40f38ba68afb14742bd9065174d12de0e682cf03c2041c000871f0e7a061c19e8705096e15ec2db851d0afa2d8c358910b20ca21b443587611d163bc41cb8f0a8afb1afc14383d3250e2ac225bc2cf020e0e6e2d68a9e859f078400082cf0b6e0b445dd84b717ea0e6c5ae83d307c210521cdc0010b6e)) (q (ReplayFast.packedGroup 6 0x56c090833d227233ac1a38d25039a09be1fe8d06839b334c0ad8cb5006203943b5877d039a317c8c882d505ae33e41b28d34839b00c4669815b01ca1dac3d38cb5006e030408e86fd0dfe18143018049011e00ac08d91451a9a06a410040c182761ebc08e80310dfa1bfc30286031a9207340608cf9008a08fc1378d0704b21034669815b16a234d418a82cd05aa317c024850b13b600dc075808f00562c5c06549db8a1610340608cf904de341c12c8045039a00c461c83f313b5142e1378d07018233e4018804502761ebc11f8259081a334c0ad8d49039a2d4469a831505aa317c1668b470ed6203c0f18fb3099e142a18acd49168e073418a4b5184b201141698b4706292cde1ff8d2487e717fc302829f054e41ac675426f969209bc62f8b511872021409d87af018233e411f8045039a3dfc018815b166e33ac12b876b0f4e08040d883f31a692d461fe86050bfe410c67580c119f204ec3d787871a4a0d1c8c3829f223e024465a81030242056c5a4c40919a509be09d87af018233e411f8787009209e4675840919a6056c1378037011e3c7407f8b3b1a4a2cf61a3812084df030467c813b0f5e08fc13c8ceb187209bc1fac3fd1a4909e6024827902763dfc2ff8605007644e411b9043067a0a7c61c908922f6054c65a89d9193109be1559186847f35242ff860501d203740718d0718be30e459d9043167a3494675829f230d03060e68d4904de3ca406080e901ba341c1778c5e839b119c5a440c181820da464c815306ca34d45a580311e9e1e5c5ed81ad081a334a060c26f1e520b341b28d3506d232642ff8605047e1e5c3bf83f51a0e0bbc62f81c32776030461c84cf09ae410c6a38ceb039a098c6a743f58bfe180413383f4847f0d9469a8369193209bc794867f0d122d445ed8d0705fe071c0d681b904be099c6a68cd3196a33ac6a780ed233600ec6a38ed3212e352a09dc0310cfe1a243c9823f04de0da41b28b5116963ca464c8b551a6a341c5ed82ff02a604040e381ad037204ec6a68cd3196a15040769253233635246a380e9212e1d9c6a5826702f2353a5aacc990c02180c2338b4915d6353c2378d4708c2118c27384e90a82353462f81c510bd2cd623386f10dfe1bdc30086eb1a9611b48a68b34969317fc3008fbd22dd2d1e2ff86010d920fd632b8d4e847f33e43dc83f506ce0b0c6a7825d168e08fc107916319d52d1e69a82d30816341a223c1df1f810fd667c80450f721e4c01886f10dfe1bdc30086eb19320dfc0a9810117b604ec2a083f31a0e09645a98d4d07ea01e406a8b4908461d9c62f8d4705aa111c82d43f5968e0fd462f81ab19a52d2637886ff0dee1804375807901aa03c42118b490ecd2d1e1fa8cd301ca068c3b38cb524a635248cd8b4696a7150430086030a92153c6a593c31a8d2d4613c83651e520da41778d351932317c0e18bda969f011412e8766969701140218cf906d232625a4cd49168f11ac6a34b458c7e353a57bc46715ee11bc5a0c9bb1a8d2cfe37f86eb056e0d6c83647d38fa60e1a59ec08f223d2cee04780ac966f28c414f80a2966b108c6a34b2f84b608fa595c0d901ca3152594c63f0c7a2b2a58fcb1f034606946234b23992a042463a4b218d9a3c4c3254b1f991e06dc6264b1d807218143018095021600aa58bc1e902352c4e5288b0f95aa0ef45334b099926328c3138c9a95cf2b9c50f4aff95fe354257ecafd19a92c1e583847b08f23562583d0571ac12c0615380a895ff35743138cfa95fb330c3138ce095ef11d423d8d4a95eb351c3048cec95df30e461f853b184510062008ce095d717fc300848d1f792b9e53383bf15a928c62ff860514612b9661c84bd1a912b8e6148cc5054e3302083c1070e692b86138825295bf130421e49bb8c02180c2b184629317338c3048cf889db1bc437f86010c0a0de417690728803455c660412f825e2b52161c6010bfe195a097cacf15be04bc30085ff0cae35841618d1d15a62b2456086af15c226ec2f785eb1316096c6708d5d01ce072a161cacf0bfe18041c6865715be29444c58400825f2b3c1618429025e0e0434b85ff0c022b4c5648ac10e0e3f8a097c4ed05862b8c2ff86050c0647ec456807d00fe04bc11c914314a113b616186ff0bfe181437584ed19d222b41ae835b00fe0f2c11b42c395c61bfc37582c3071a2b945df8ce909db0e3437886890dfe19dc300860506f241cc1ef83f1269613b41294ae58bfe2b02570c5ff0c02195c38386f10dfe192c699888107e221141094401880234ca161c5ff15822b8c16186f10dfe17fc302821d228e44e411d83612522353c68e90fb06ee0dec41a8ae1079e0f7c75b8eb319162dbc5c38b5706862182571cadf159d0b0e34485ff0cee180432b8cf315c610042058ea11a66344416182a516512b8e6a78ae11a3a33cc37886ff16de450c1a08eb71a660fc41bc4ae18de21bfc29d8c8b1d6e04bc89e837920e601ec1ef8f28839b180430181cc95bf180456f86450c7a305256fc5ff0c0230246074add8c7a4ada56cc6f10dfe0bcc177837695771bc437e85e90bde15aa15bc5ff0c0a0adc518c273046d277e670918b19892776264844093b7334c61c8cb501be056c77549d9822233924ddc7210e1218fc7e5862a931b457c680498b87820ef450f90fb14cd26265648ad30c86) (ReplayFast.packedGroup 6 0x17ac1118c5f1a9a165c37e868702f6169c33f8d4909f613645404223803a088c2f08d4c844701240028c7f163a32d42cb86770d0e088c26186fd0b4e47745728a6e844717ac00ecd4b0dfa001463f8ce919320afc00e86870476042c2d38cb50de2088c66985e71a9a15bc90a401d8a82152c00e42238c0247a40728d071da2088a11dc6fd000a31fc67482bf1932352c343812900fa45340078d470a9608ec65a85a7153e165c2f28d4c8477352c0028c7f19d2326415f812900fa45340078d470a9605c468c82672156334c11d8b3502b2010c04f8c5f151e231406c826e857f352c0028c7f19d232640ac86870cee352426182bf19a608ec07382c30216027c63d8c5f040230e457292430f490b0e37e86770d0e130c2d38f9e857f19dc34384c3000a31fc0878f9e85571bc437e804b009e15c211fc049201d08ee0028c7f034606ac65a809f18bd08e60848f1c844745046a741df867a3ada0e6c6f10dfe404a060c1550401027e0248b1c803b351c007c6010c061c6a002c0050182346408e826504c2341c59f8cea800b00746a480c11a3205740028c990202027c61c81cd0242003c07484ed1a0d07360608d190bfe181419e8345068633ac69282bf0475027e0028c99020200746a480c11a3205742ff80e3001e048419e834522aa33aa007c101008635240608d1902ba00c430086030f0a1e2c3c88f4f08ce11ac6a3920508c5001600e8d49018234640ae811d00621bfc30086eb047207343ec878b047e001462f80410ece1ebc04f8ceb06ba0d14090800f044e29241c482c31689028e3028603006e165204fc01d1a9208fc0188239018234640ae800518be01043b38f7f039a1e2c025811d0cfe1a242ff86050c0600ec59f8d07013e0cf409080ff0012040c0158cb5012230e4051829f0c923b646a78cf905fa1b2416a8a32813f030408e8b3f1a0e010468c815d006217fc3028361228e08ec67c8d4f053e0c4a002c01d1a9208fc0e6878b0472012c0608d1902ba00c42ff860503be341c0028ceb0076276465a810302420cf41a18361228e08ec6928cf91a9e0a7c15f8b4f18723dfc04f4005839a1e2c0ef8d07003a352411f82390096030468c815d00620d148d88121196a001400789d90ece00dc3d78c39054e088a0efc0c11a32047459f8ceb236232d40ef8ad9248d08fe07480e71a0e103c66941cd803a35243d981cd01d2037411f8d0718be33e4144c26d05de3ca20e6c031003a352411c80c11a3205747a7804519f200140608d190bfe07341b08ceb068a22aa11cc46708ee11ac5a08d4a839b0cf4857401d839a32d408180c11a32007419e8267215d00760e68cb50206030468c815d003a04843c687db04ce0e1a04fc08701c2028a00ec1cd196a030468c826702ba047401886f10dfa1bfc37b85ff0c02181430186eb068a0d0c6758d2500762cfc11c9147003a08ec1b082bf1a0e01fc6a7829f19f230e4070804522f61dd43b5828915ee351c8ac809e839b030468c81cd19a60aac1a184071a490aae060811d0dfe1bac1658c39062a33ac1ae83ef1a4a0b241558a0687df030408e86ff0dd60c541ae82cb039a334c2018ceb18721a2433b8d07058a0a9c5034315839a334c1658c39062a030468c826702ba00c42ff86010c0a0fbc8a3823b06c2353c14f8cf9211201143b38a490c82291a1f7c1cd19a6030437886ff17c20fcc62f80c10dfe0474375835b039a334c34383f519320fbc81c43f5822244341e28eef03350fbe0e183ef1a690fce060803b1a3205740249253012a276478e8d4d193203fc5a9907b02410b2e0e68cd301f6030408e86ff0dd60b2c1ae8ec506b50c56070840f1a0d0b2e0e68cd3148214e42f68d4a839b030468c815d023a073407280df01b2341c61c8c5f167e00dc15e804924a6276463b8d4d19322d4c0d7907884cf17fc300825504d2353c246865a839b030468c815d0412030468c87a70f521f340e68ceb05960cf413342cb8182346408e8b3f1a0e09940ae80310bfe18043028603228e08ec1b082391a9e0a7c67c807f05120c446a382d508c213a462f42678182346408e81cd19d62cfc68382650f4e1f5c0ae838683ff21b439941cd8f4e1f5c09dc15d0595030630080c1039a04ec683840d19a6056c0ff87a704ce3b046a741ff81ca07fc1fb8d35036a06c46a6925318bd09e6267844c84cf04ec6838267081a334c072815b169600c43ca876b15ee2d5209dc1cd02761e1c2ff860504f230e401b809120860af46758d25068e1024669815b024203fc0808f1d0096326213cc13b1efe0fcc13c8c5f010a028c14f8a3107ea33aa13cc3f3062a04ec13c8ceb0812334c0ad908907eb0aac1fa43f381be2d2218ac33d227233ac1a383f4854b0bcc8e1426fa24648620e6c26f19a604ec7bf8cb5039a30e415284091a0d0a9607083f322f509be65a81cd187204ec7bf815b22fa0c541f9826f1a49073665a81031696030409d8787054a334c0ad8121067a44e467583ff039a098c5758d4e87ff0304300860308ce016c5758d4f15ee11bc64c8b551a8e1e5c230877f099e13a48e58c5e854b102468382a5166e0c56081813b0f0e048419e8347227233aa152c175018203dc01b813b0f5e057c0a98d4b1932122c7678f7919f209d467583ff1a4a0a948c341cd996a040c09d878719a6))) (q (q (ReplayFast.packedGroup 6 0xb0e1618138873f03fc02b81370f221e8c101435f88261132189c7bd026d0b0e3cb87fd08990afe07280e71a16001415f85370bd6343215fc0e50b162cac0738d0b057e0b0c0d081af20ea13ac68742c3857e012401b808f1e3a03fc60d86870dfa1a2437f860113e60b0c687925303de13ac65683b71a0a2a5453e8a570d720e7c1cc83130b4e2a42189ca9b0bfe2a4c2cc86d28587080c3d1879122a615042a7800f1a110afe0248037011e3c7437886fd0dfe1bac64a823b228a32b43748d0f03520afc2cb814716090afe0248037011e3c74591853d0009094e65f8c6b24a6358a104c0e5041100762378f4e800b0014939801c844717fc3028cf520863e1a056c0ef0549007600282230039029613e8f50803b00142ff86030cee007434389dc803b029400286ff0bfe181437582bf04a6039c07282f71ab2342c0479043015a33bc695801d0586320c1af8539068e2902161c2bf05121a1c37e85ff0c02027c2d3912915fe1902129c0a5000a0afc2ff860106262c1c12982c3095e22b4894806b228235846ae8d57191614e454a86f701d6112c11d8509197e203c3c491d28def14e440e91a301fe028c65f464996722aca320cac7152a16b455744fb95263dd455f4441978e2f32129c641210e094a201c5ff0c02191432189c284a70c4c8b3840322ca0c4c8a082528473012c11c4253800a0afc58380a5007a18143018d6104a6058c0258109088200ac0478c6a8807001415f8313160e029401e85ff0c02181430184fb0c9245040258109197e00ac0478c6b0806110416690431a224d0c4c64649a2ce4504129c0a5000a1804651825323d215047614641a45e00122c5c0e501be30ba285c54b0ed913ee0b181611a35110602080a5000a18040d2840304020b343d187a90ef2417c2678ee708823d3c0198cef239e33b2220c2551e523e1a201c1a51f02464217bc0e723190b2e33f868722c2032c0f784f484a732fc6ae8ca301d64b6a0e6c6f10dfe1804302825305ee0de2075cd611a2a355a052c00501d6073405241db84ca42ba0e6c67f0d0e17fc0e685f10bd2076c89484f483b71a1c33b9075059507360ed81d70399043e1448baa814b0c4c07580a5000a043c1618c450cfe17fc2f885ef0bd2318c6328c67257e14e48948c6115762f92087cc6b24e6319423d83fb18ba49cc632816f0de21a1c37e85ff225204a46749275021e318407f8c470ae231242a581b91ef60e6e1cd8aa88627007400240eb814a00142ff8603189a47ec1118ce1080633041318033009200f466c847901d649cc66d8313198a277c27d80e908821ec492d8c8f02123c740478ae306d2330c0ef9044888303a4407850d095e12f48ee8c28862703ac66c8049007a1814301831301c630a4047802b0212102c276431388060a240758cc3008a338466c84791982098c01983130ed21efc6618ce104c617fc8948afd20a90c4e9398cdb02b233a464740eb99c2336423c8c6f01d630a40718441062605740af8cc72772336a189c40319820a24661820f008a33841318033007a17fc30187671efe142c652831323d9142e1448cc301de01243028603012a27640158c8f01fe42ca220c0eb08061a2433b89df15c60b1450c4313895e1102075cc6f01d6057c28540eb8092180c302803d011e00ac07f8c6f19b233842018cc10bfe162c0748cc50512330c10780eb059a190409087850ee242a41894641881644da2cac2890de21bfc1bf40eb851201243018605007a023c01580eb0de21bf437f91610196165408d91c306fd165633f86870c0207ac0a493068b17477467084031982098c0198cd908f216547a788210ed6203c257927318de11e42ff860119b614e42868bd90b1516562ff80470625142e9398cda89f7331c670873109f5100e6708403198e09a41118cd908f217fc302860324e6336c0b2873109f6410c5188c29053e110489480e3095e335402380a889f7277c5654403a2ca49cc1ffccdb18de338429c913a87eb09f476e40a5814a001445684850c02133c77386030bfe47ec8a083f39aba135c6ab42c99876136c62040a5814a0b22189d12919a90b260028223000a17fc30191fb016a19fc34382c909f2355c2ff86010625029605a80050cfe1a1c2ff8601088a029400e822309f23574189ca8506262a0a1f7c7bf0f010c562ff86011dfd0bf6236924a8597132416140a5888a11ac00282cb014a1a1c222867f016a140427c80050bfe19dc300860315062a1417e84c9087a29a424484bd18860c4e31e8a8685fb1a1c222867f016a140427c82fd0dfa1a1c2d38a8114fa16b454542fd8d0e111433f80b509f21bc437e823b05fa15c453f85e904cd0bf69398004814b1a1c33f80b50a0213e465280a5117e44d49398c6f19b614e453e40a581ba30a404284bd014a4aac3bb42cb8dfa1a1c0bd85a7088a19fc05a850109f20b2c54585af15010b2e37e868702f6169c222867f016a140427c846b01ba1a2437f8509101a1de48e7920905960ee41da8a5502fe2a02165c2cb080e0fc466742cb99960fec69042c98bfe44a2161c5ff0c06110215fc5ff0c06121456f426f87a604ba133cd5f04ce151c2a48c9a84cf354c2a78c9e82d305a48f2423b809604440514223890a22b200ec5ff0c0647ea002c01d044632d4002835318fd088e00e85e1003a) (ReplayFast.packedGroup 6 0x9bc5b3414981be022c61382bf01b230841448c2d22d60c54621808d1876189c02480d5000a17fc3008149056e30ac304818313821b4c78e8c37034e051c58c41838116037c15f80d918420a246168c2b041e00148b58315188618246118103011a30ec313841300a2016c01a85ff0c02020c0c28c37034e00443ad8b1910061e7c0f591c508a2060c2da8c40830b001418a8c431856182461186ff0bfe1bac17981e924ba0d9c6208c3106ba06a41a28aec8293309c1448c2d062a310c34486ff0dd630d41da8149030a30dc17981e924ba0d9c6208b3f06b231dc0d489ea830b18041cc81a714be27b431380c7016630ea0a4c289185a0c5462180490c021b4c61b8399034e22c452f89ed1e3a189c0a4800f1875022e15f80e701aa17fc30280372086022c17b8b3b19de012404782891a5633ec0ce823b1972061411c86d3190634e41a381a71dc908ee30285ff208633bc89a8c83230e0a7c924418581ce022c15f80050c0a17fc8218cef030a18246ae82f70512012401b808f1e3a035437886fd0dfe046c1bf827b011e00dc37886fd0c02180c17980cb059607bc8fc8ec902e615ba0cec0e70116181415f85ff208633bc17b828919f6083c0248037011e3c7407f8b3b00ae016406a87ad0f661e2c0ce90a5193906766958037047506160738605057e17fc821808b19de0bdc1448cfb041e012401b808f1e3a03fc59d8d2b00ae06143d687b30f16067464e823b84722cf4641419d80ae016406a90a4830b083c02c8225053e447a0a0c7af0faa0e1a045c605057e17fc82180d9000a180418a808b18d63144304814118c206740c28c6504a601341768c5d057a08ec1b48c4918ae09140d3873117822c6c225814d17e10af662e8c6518c207f400286f10dfa17fc62385710a9645440d68c45161644d40f8425381b2022c0c2814118c2001415f831518d618142ff904318a218246298627081609166328c6b0bfe180462b87311809061606c808b0282318400282bf062a31ac30285ff20863144304803701aa18042458245030a314c31389c3025d0916245819d000a0364045814118c2104c15f831518d618142ff904318a200dc06a804b02da02041368c530c4e078c3fa83b3095e14620f1c20f00b2469a0cec08b028219fc34384ff0bbe00dc0458605057e17fc82180d918a205040ce823b099e3184002831518d6182434486ff0c02078c1b483fd18a6316c1da91c50c4e1fec52f87af233a0eec92c41e381b2022c6328005057e0c5463586050bfe410c628860918ae1cc455e419d899e03646308005057e0c5463586090de21bf42ff8c47033a122c63285710a962a820cec0d9188e001420982bf062a31ac304805b01aa17fc300819d18ca45342a5844d17de26643fd86270f6e314c219826d0a7613b404081711889067606c8005057e016406a818518a6471431388010f7e41520c2c04d025d060602b805b0585050600282bf062a03640458c6b0c0a17fc8218c510c120354007847f0166139c633804f000a17fc74a8141047626ec6248c650b2e14dc5e84141806e1bc437e856f025f0674276408b8116023627480b281170afc04582bd000a012489a86fd0d0e494c2d0823b02f600dc0478f1d01fe0a2418a86050bfe410c06c80570de218042ba808d099e04bc0a08c6d191231c46398c810c12189c2a78bee8283015c02d80050bfe14f409187850f161fe43f9814117a22f742d78434828300142148af5238a262a097cca319e6094c6458d331aae06bc2a7834720f10236378823b057e1bfc04782891eb6078c1bf408b809200dc0478f1d057e0a2418a86050bfe410c02880d50dfe0e7c0458f5b019e0b34175808d0166051c07f80050d0e1bf43008c8d1922324c64d8b09041e104c8548a5f0b4e06043dc40b38c02180c180408d857e023c06a808b019e0b341cf8049006e3c7407f8289062a18142ff904300ae01646518d0119e608e4645814102421e143b8920c81170e7c0248037011e3c7407f82bf05120c5430285ff2086014402b805b00b2035400280350bea133c27584e90b1602cc6ab8ca31a0232fc6798c1f082608e436981a9041e322c6a2812f0e921d2c0a081210f0a1e2c3fc879d0eae1ecc226808d01163af48ce854d0b6e19cc3058185073a1b920a0cc8b0c0a17fc8218cf3068e450c1fe8d328167181415f85ff20860c540478049006e3c7407f839f099e13ac274858b01aa05040d480b282830a2400286890dfe18046558ca9191a32dc8e2820f0da6189c40083b71962297c3df812f07a642a2059c605057e17fc8218315011e012401b8f1d01fe0e7c26784eb09d2162c37f86eb0de21bf4374828900b2035400284290d721b4c2cc812f01960b34059898b15ea47143138244816713a42758049006e023c78e86f10dfa17fc58885b7161615ac0a0850f12260c6405946d383d20bcc06546b9800a17fc3008c91161218242cb8bfa8b33023c02480371e3a13ac0fe814703e9060600280350bfe180410786090eb206045fd458b8dfe1bac37886fd0dd20afc144805101aa001401a86890bfe180467f8cf1197632846aa8d63041e162c20986090c4e471458c8bfb0ff607a43ac83b703022e4a18ac48d0629162e0d081a701960bcc6a0439f873e06840d181af20ea13ac65d439f811e012401b839f1e39)) (q (ReplayFast.packedGroup 6 0x259a0a4c04f009a012c2d9872f0aea1c04292837f07d605242df85c712d5052647c85bb120504d60278659009a012402585b30d8e3ad4252849b248a3e9c33d8303060a0f3c1f581350e5e15d44478fe7029244444838909218e24120a4c5b3111e16fc88889b3136e431c4d64135826a17142df8994826b23fc2db8902825f013c02585b30b7a170c4df88871351046e077934c821f01dc03d914f1d7d034681e8001021902e635281e680a3299c531805114ad028e32286b10d3a1c7c429888d243e14d441d9108813f16b452d90e72601014602886ed14ca16b452d8fed2601014638f8001147622bc45986ef0dce16cc0288a5914ca16b452d85cd0b9627b452a93570d7a223444587c9101220e440c88311f9e145495493591d26112c2248131026a0e041c18a5f06f20dec96e83cf047a288c1428a6080a3172452d85ad14c900460458011191e1bc437f840d2461004602880110de21bfc9184051881a004604f808b0dfa1bfc2ff86050146329408281490116028c6528105013e035434386fd0dfe004400d801f023602bc2d38051198a036c62680d1017212341fa810f059a143c8b0410f8116027c0518ca5020a004437e86ff0236035400f8ebf0d0e169c0288cc501b631340688cc1003602e40878cc3041e023466a829f00ae01646638b2f214a1efc3d68799208a498c19e903d19b502e604580050852100405c410f891a09c476e81cc81a3023437886ff22ca0344275907503de0de2068ccd50de21bf466e85750a9e485205cc6fd0d0e169c2ff84fa80a31bf434385a7000a10a42ff860520860c5420084fa8023022c652809f006e03542ff8605021e313406d8089198a410c18a8cc100a20044027800f08fe04bc06840518c0a17fc821800508520c542008ca5021e2c7c30082ed03e227e2008c005011633542098ce100a2016401a8cc315fa083c008875910061ee48e280b90481028e04f808b000a10a42ff86010c0a060466c81830146043c026804f189a036c6629043062a100457e89c28307022c0c08cd9013e17fc302810b033a313406d8cc52086060a0cec0050116027c0c08cd9021631bc29e80ff01aa42042578057011a3a9466a4183800a31bc29e84290bfe0c542008a928303022c06a80dd01d2313466282a50b29052666c80dd01d23134662808f021e46f4821811b053e05240458cc10512330c107805700b2035419e9045214a1eb20a4d13d09d9043e01b86050c0608fa068c6f10dfa06042b8409f81a2038406b80e30116001421486870cee180404f8149021e17b400785df191e31346628cd519ba0c54144854f097e2bf42658b9e821f038c045810e8293043c37886fd0bda177c626808d0ae9043e2f78cd8813f0344071808b0de21bf404f85710ade173c05985e919b1027e06880e101ae022c002809f029206740f48183191e179c133810e83d300143008cdb18ca34342f383150512099c67e84bf173d06760028429030b1a1c33b84ca8307038406b808b00ae016c00285ff0c0217c46268cc519aa0c5414484130a962bf42288b9f17de1fe4216881b0b0d052604f80d101c6001421486870cee131c64e8d511ab2152c6ac8005021f12fc29b8b9a813f034407080d701c6022c02d800508521a1c33b86010c06003c8fc8465098e336464e8c631a1635646ae84f31ab6152408781851972027c641853b088103460458c29029230ec0c18c3d01ba03a46108c2f021e03420c1c5ed030503466128149187603440458c2900b617bc00284290d0e19dc04684c71882309437886fd0c02180c61f856f0a9247e46218185184e027c5778440830b152400285ff020a06ec7bd8b0b085a2bea068c08b1852035400284290d0e19dc2ae85e7187e132c61e84b90a6e037461081dd23362be40688c268307003c0c0c47f2299034606a81b9036e30dc610808d09e630f406880e905e630ba0a4cc250de21bf42228149030616cc2ba854f0b66308c0808005082611140458c29085206140d0818109aa0b2461e8c210bda0744577908f184d06160458c290bde153c002841300ae016c06a842915de30fc58185870376071440d8c2718421fe413c8f72830705240028413184a022c6148057085231040c18c3d0bc62bbc61f84b90a96449a0c1cc410116179c6144149984a022c61481490a9e152c62085e3187d05260a48c3d01d230bc045840f185105260458c290292308406d8c2f081213b20a4c08b1852111437886fd0dfe1bac04f8c270bce31042ba86e9000a17b42cb8c3f0a6e2f12045c05b000a037c06c82bf011645ac61083150512310c616808d1876104c3138149184a060c61381050346061422884fd22a506160468c3b0a9e152c62085df187d060e002808d1876104c04f9253184631040d7854f2402217a0a4c0df01160afc8b58315188603646108289185a023461d8627030601244ec8148830700142ff8601007606144e041498116037c15f80d918420a24616916b062a310c0468c3b0c4e012400286f10dfa1a2437f85ff0c02309c0a4803902ce060c61a83b514be0e6461b82f303d2467c92e856b1882244c0d48273163206163048c2a8307052401c82390116037c15f80d918420a24616916b062a310c0468c3b0c4e001415b8c2b0c120fb461386890dfe17fc3008c37076e069c52f8b19018a) (ReplayFast.packedGroup 6 0xc143688501099900ee355803700761f94162402d854a0adc46c86970d620054016823b112a24ac49483bf0506414c334888110fe0f3c1ea883b0f8620e43e88831030223cc4938327057a0c3418781eb125e02e411087170c8e0d2408f834a83d7005449582a5007600f435381eb0c3e24c431d871f05463a4c49642bd802a00ec01e86cd1f4a18ec97c892e84770a9415b88d90d2e1ac401d803d1f2a0c1c0c08933047649ec440894110721a9c94a861e856f1c14388870f03d62602159c03700760a3c1e39116854b22e42d888c084f30f4c13c4289922e3e5a142c015114509e614387a084df0efc33442538fca3a82122c3d3203d08fe0a6837483d700ec01e86a70c45073635886cc826b0a541f290b48173109c41882830e3e1cf419382211f4a4d6429982b3277d0056476806f00da01c40398015017221e47458f5d017221e474581cc8173239405c86a5047e1c1c3a383b9255e04d411d41cd80e201bc0368073002a23b411f871f0e7a4df43a687510ada07344c189cf0cce0f3c4b8863b0e5a094411c8f3d26be25144ce93771271073684c89ce817308fc47288ed00de01b40388073017224740e6898307721ac434b8015243d02e605c81eb113d02e647280b90772073448c8135122d02e647688e5047e1c1c38f806f00da01c40398015048a02e43588697221d02e601b803b12460a2c18d80b912a909162d888e4847f239401b803b130a08fc492828b06360b1435585b112ad08fe037806d00e201cc00a88e50d4a261438888ed0e7a00dc01e83df047e1d1c440887910723a2c7ae89d3213218ec56586b126c2214c7af86cb13461b6413f867d0d1e140479e884f098e25cc2498956847f0ee41e08135127508ee74e8747077e24ca11cc2951eae0ccc79e82510e5a49c443e41f18782487a083c707068e0d1408341eb878e07320f4c1bf036e385a0cecdc303763632097ce39205e383205cc6ab058900e6064924524e1005e2258ef8802b04bc0408039131e067401c80b9025e020400a801712fe16dc4bd401781920fac00b85b325e64ef428084630e5a4264128863b24e20be413f828b052a0c149af893d126a24744c1832707761ac434d86cf22f24b9c42c401581720674064812f010216cc00980151d5e3a540f8419d807204bc040819d212a04bc0408017017207ac0a681e883d7067401c812f0102258c2e0897a833b00e4097898f010100e605c812f0102004c00a8039033a16cc1f5814d121608340fa81eb033d07c6485819e83d7053400b81e9807600f477b846125e21bbc77690990cf6188c330419d807216cc05c80c91d5e04bc040890b002600540ce8eed033d0676252819e807304bc04080b9033a07a446380170b6600e44af85b70b82253c4a393bd08c6198484c4039825e02040f488c7002e07ac93f845f0cb607c401c82390b8225bc31e89708473278431e89d6807300e401e823912ee275c2258df10a7a39fa11cc5c1117907c64e685c112d907ae05c83eb025e020400b85b30936212412887e524e107a60ce80b9025e020401d803d03d2252c353861f0cbe005c95a927e83d304bc040819d01720fac00b85b303d616dc2e081e90d8a094493f9271019219f495f87cf129e1bb48da41e9807600f432f81e90c3e1a9c4a341eb807600f44af86a70f9e187c4f1865f0dde0fac32c895d205611148dc419d81720fac0978081002e16cc0ce81f103d61294424825124e219f45a687ce83d707ac2d889a483d723b42e081ea83e308e40f889e50b5a26f20f8c5b70b6226e20f4c017007600f4424867b0cbe187a0cec0b907d604bc04080170b66067423188ed03e207a436380c9248a0bfc18282390b6e26ac4d786b715ba26c211cc5ab132507a60f8812f010223b40f489930b7625920f8c5b3025e020405c819d002e118c9de81e9132e10b44cd899712ca12bc01e85190cb626742818b2683d304bc04080b9033a23b42578037007a17044b7896d085a25c428c865b0c7a3a0425e8d80833b0fac00b85b321321b1432c825124fe13bc0648f4124d20be205cc12f010202e40ce891103d223ec0f788f50b6224320f4c8f711f624342e088fd21ce16c447a419d825e02040ce81e883d716c44ba41e991da171c45e41e78e5e00041958584833b02e474a81e701720054009812f010206740a781eb0b66269c2528743007600f42d285a10dda1c0437989e103d2108c4eb865f0c42272c216863d1cfe153c71641e983d240aa0f3c12f010207bc4af85c503ce252a0f7c037007a20da0f5c5c5118d07a61f2819683cf3a5405c41cd86360b020cec12f010206744c785c712c5067609780810172263c2e28e9512f502e609780810026005405c819d0b7e263c2df85ad13c906760978081002a004c05c88fb0b5a243205cc9bd120217142e38993017225a20c0c32b071a12da05cc9bd1e7a26bc35b8725120200f44dc89b50e0e067449f83d50172060c7978921126e222c19584b71ff206020cec1991ead060e1ea8327077a4e4a0c0c83106ae26aa09ac00106564a4a097c5b30092013c09a812f12f23ad4252849b137e25842d58990825f16cc09a804d0092012c09781831221052602680490d1e1a0c1814135809a012402585b3026a05240c0818387d60be41ba840903f106060c088ff0b8223e20c0c5c50b8e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e7a3f1c47108651c6e024871a8f2b1e343ca81b1035a362a06bc7e31b66035c6bc480d9b7e0b2c72d47fb835606bc6e647f39ca241746e54013890a004a3f2cdb31c0e071472947e381be03646b447d58d2e1c1c590401381ee004a3e7c6c526191f3606d8dbe8f8b013c23e80808f7b06ac70040e181b603846b344b7808612da3d9c1b3035638c23d8c1b30356378a3d6c1ab1ae51e860d68da0816306ac0d88e288027004c058401d808e00723cfc47b22e504960ae90ad02491e0e42f903721210d7e2a084d7239e1e0c1af434f80020d3c381479da00e00aa2cbc3330b2d15c639585708f2b37f471c81ab1b511e363c681bd034e06e46c6478d825e06940d18d9480170b5400541e9833a07a40d181a91b3d06763c681e903391e366d18df5038a390236bc76b0efa478a20ad02715190e861df82830d4a1b5c1d042a38c8610520bac17501f60a8a137c28304dd1e2635287e28f0311ec134873124311dfe23591d88eef1a1c33f84f88197007c0a380ca8137025404d82fe8e9711c497e8508883b0854178804d0912185c76c82b5093a10723a4c1112531044e089910c8e7f1cec7ff41e9834a07a203dc07b27191c766d28e33035637da38dc0ef0101067e2a9819e8e0b35b46bf83451af91bfe24d86c309f11be6025804d06e9144e02682710101144628985110101139605d84e48def46fc2df85c715011bae2db85bb14fd01fe03c807f06451ba670281ab1b611b961328ea28a8b17642d543b18e463c04418901b0c5215143994189867606241d843598e121fdc418860f0e6a08741c0835886074aec44642398d8a0a541f282511eae08e488c809506051b8e98689d487d709441f546d3820245c22eac02f01c23d3a25ac699107212d4339430d877a0c32179c5250baa00520a4c2951eae0f940a482f28d9f0cac1ac43138062056c072875e8017096484e877d017a002400583128d83035c7c0842287d71b0c82c845901920fac18182970526167c015814725e11ae61e990308d4344a415f468982ca46aa334c11d07020d6a302c26b260900568138f2d04e2093c22e872d0d864c34302856b273a052c0b684a3002a13fa062c3eb029a196412886c52056116c2cf80c526b9197e76184f885370c1c95842358d4e1d143488f0f053608d401546398e2618e2157c69b055d184634e86108cb702440cb464790e23c7c78a4639806600c41de93728c4f1aac3a1849f2092162a308c70f0c210abe0178033055d005600a89128c17005440b4609802a233a0c7c015031d181600a8b688beb00549ad45e7802a18e221bc015086d16ae00a91128b3f005483b4599802a4a322cbc0151f550eb600a83ac8b2b0054869458b802a4b5a28bc0150a2d15f600a8f788aeb00548804331802a0cc22b9c0152475157600a8f4a8a9b005475c4533802a167a285c01520a113ce00a8f6689df005474344a3802a128a276c0151e49127600a849c89d7005443b44dd802a3b3a265c0151d9100ae00a802a8103005404044c78e8a1d0c0cd44b782b2142a23fc3d9032d0a461638291051e065a22bc01508ad118e5cb864a88c300542458f628887055c09b423180fe13048e682310885117e35093a2876700041d9444d8e7e1b8a060c0df01810bf602382fc83c31a540f04449a62a2b5214cc09b0531110637c80d0886b1d147fa44278d7e15f2090c15302410b160da82c483df03c40f7435f88d20d7a08dc2ef023508e61f282388847035c9dd4337866e4c92204c0011c5d10060008ff087fb000487b435980020d621adc00106b50c76000871c84930f7c18e824905f10fb60008fc287670cac8ba41e583ca4e0a1cfc7090f890e761eb9394873319ec8bf43878e7e1b021c1c70921990dfe38f928286f72ea4002435d802a123c13d8f7c824304040904357883e47ea1a5c347069318c42114347800246b218cc2b92491047e25d811e862b0f04528430d8ec21f8419390c10cca0e8217bc37f06ee045494c42f3802a065434184a526610bae00a933d1eb10b2e0d881c31c250b2638f90fd26ad0b16024804b058706c40d68d9e85833fb488a849f21ce3f5c7b5847f09023b5c26685f30d56489215fc50f1ed213dc930909a8533005414c9238857b00041ae42b78ba23c0a159c01520ee15ca152c0151dd23d0a151c01523310a260d18138817f1dfc3fe80bf001a1132142c41308d210ca129c2750e061854330423b88e200d407381610ecd07be27480cc80ef01e403b865e83d71c8c359844b0c8618a442184dc83031c1c3898b6c823f037c8f640d182e6034205cc69b05020c1c15640738046009c0cf407182b204e2037c29505f501b600a804b1f1100f634b9350806f06c40e18e06802b23b400a88e4805b0c9c8384015850a005415282b711b21ac401683070d2e00dc01e84cd0fca140436888590ec243fc325402d91b20a9400a82b7005a22243b0864b0772094a016c2a5002a0acc016891f1e2a07bc48d402d854a0054159802d21ce2482016c2a5002a0acc2d6891c802b0a9415b88d90d2e00b400a818100da0a2448c406d802a0a9446c869700da00ec49e806f093e16b449f406f854a1aac9c4406d830201bc036807100e622a201dc3bd04f1005600a803b0302249a01dc01511b224a4910888110720a9401689150d2e1ac401b803d0076) (ReplayFast.packedGroup 6 0x99434444b78a6e12da4a6c94d000925e634386fd0b423e7a4bbc105034604da4a6c5370a7a3212216c0050bfe25344be842d133125d68c2918892e7399436783750e5a4d0a492c38d0d9d197603580690cb9159639789130aca3992491c3df1ea923e60b0815702ca38520dbc8f9124636d40db8e08924706940d18d90816337640588e5e921b2494491890d1ca925c63008743094a40d24b7c10b0cb525b61ef91808f3b1e740c6802a918f1c7c8718736851f1cbc4634093851e024a170c6bf05c125ae3188ae092730fc449c450b894e013c2854829899a4acc41492be8dcf1b9c376856e80ef18bc03b450d8d921432299c53312d318c403b49679cce1cc4735492582c62492394c4770ed9162623b8588802f1ca400b412da29604b42968ea692cb1c1c8824963888a4dd24b0ce771ce20d146f643e387c63a4217ac69505e923fe29088fe91eb0f7478484051d21206e288881a88b31cb49ba91d508b223d23f5c6b30c861faa4afc5cd07cd255e36282fe85631a6c18382810561214e322885291e717e447941f983f207dc0a392e0906f20dc60b47cf8e0e1cca1f5c72d07d518a639080398d5e190c9818629047a111401c43eb8f9e0faa4a0c659128240aa4aac71f268d253e43c8e8b1eba220441c88450e4a18a426a93ac9297147439f41ff864e07fa4a3c3052581251696c927e8a4717ec291886487cf0f9c0fd49418262410238bc6450e2d16ae2d983cf03f706440fd85aa927f190c3ea493d8d2e1c1c358864b221e220443f88451062190c42e85470e651cfe389873e857b33a415e493b9d2e247a49cc3b7079924b671b81bb1c152486490892d1cb9169e4988e39038e37d2299c483235e144a26ec5330b4d06e626e89350372367a49bc4851fcd13760de893484971374909408f811e4604125802a924324b449049359bae39240db8e26926713d492f84f692231224289442b922210aa3a7c1ef0046481a0edc34303b5069e49981a70e9d24ce72481b11b6124b649680c11c0a06d46fe493183760704706492f808e01046de492d834e068c713492b8f6236223d6cd7b0f5a35aa494cdd71c4e06ac72e43ed8c8a0fb2493c3d51e551c2638486450d624df429a888d070220e486e841084530e3411486ce8cbf131432f42b9857210421d3c713064e0e9a492c15902ca3822491c16102aa387a490ce410372385a48fc3d31db50eee5328a4f0776287248ec6970d36287248dc78914210c5656a8315143d24665258acd077a298248bc0f7210124561288374922700048464911835a06c46ce479f82ca1e7a486c1571c290ece1c683b292170e342084909a2660f541eb8a22920f3c145074905877e0f0451d490388d646aa480c71f21861cd247fc6b11d621672413c22909610aee24b8827057523f66f78e7b068a39ca47dcdc30386385a25fc005097e12e461e48f99bf2369c0d58e3491ef001423a84691aad23d6127802a91e71cf43928fc51eb9081652b8a290f12283a010c021040923b634b82788fe706fc6dc46e9882611a422841e983d236f470881b71c7507a60f48dab035637fa0f4c1a5034636620cec1e9033a1ba40d787f291cb239466f8ca7037e313a472c8e5197a06cc62548e5834a06a46344289820a0a223d0c7a119be329c0e08cd091b3044481948cf8a4a3a9a463c59f06f1118e358846285ef1c0417b48c19b2636da0f4c17b03d10a6e34d829a8513055414448bd84ae415210cc09704311fee07987fa910b095c92b44418de61102152c6f9054920be35a882e8b2b0f942ca41838e26060a051c70d0145179e39585e68f431e840d481b519651e866a181a7197900de6e480371b1e06b46d947958f2a02c43d046eb9cf24b3c727460f88f2194a17ac8850c1d086617a82188b6b16d43758a810b822a7a2dacaab156e16d454641cd9e1a3c440e64829a3ba20a48de48b982b6048a37fc697243d197e37f865e916342fc368463d8c7a285232fc49b2136197c26648ad9aea35c40dd8d7a915703c47e047fba2b642aa3d9c7b31cdd1f9634b869914f11dfe26a877e81c31fec3f240d781c2035a3fdc7fb2586387238dc71b1c1d21de3558ed503350e6e1cd8a8e8f1b27dc2d689f2858f126c92740e181ca038206dc6ab058d00363c6800c8017036c00547bd90ee22ac0d287bc915736b40d18d9a9147371472181b71c31227e53c88958a062a2a447c53d097229aa38ec71d111e06940d18d8e911f36cc0db8e0690ef384c6df81b71c7918f631e8a168f671ecc43b8da08017055c00544a1899a008c2508ff68cef19dc34384c28f3b446c0c4879c910f0cac1ad4217a242085c1bb487d86620d6a43bc1af1bbd1dae03c80750b211c6e3b581af0346391213dc27b0e35218e5688a63077a29320ffc70d10c607fa42cd15d227d214e34a87092192442a27cc4a309f1213e1a2812490871a5c7918820906f30346098c0690431c4c325481d835a06ac6e9481b894613d2001c4bf00051e566e28e190386397a097c795025d1fce0d98d8a8597366c1658e248f9b039c23c8ea28f1b03943f9412f825e1e346d181c31be9003600687f28ed737dc0d48e1c8183068c0d681af1c91003607487cc800f06bc0604003800e000c01a876b0eea12fc8eb800d1fa1000e3ba8002902f1ebc113480f809a09b4040479f84d2)) (q (ReplayFast.packedGroup 6 0x1be4206938a83d3103437c404f809e012402581e88a5736ec0d981af1b2d14a638f90fd225d0cc68138f2d04e21cac361930d20760054294858f10350a868138f2d04e221740a285110a55067e0cf81f484ff000419885b8807300e4780885b01920a84960827f16850a862fc86af0c8600e44208f0110a2216c24882a08e2b1afc38a41eb8b8607aa26fc5c70d7a02ec26f492b868e16e240ece611bb606ac715480d82c2039437242cb901a207416545e78d8e3ea22cfc26504d21b322a8ce230346396224ac19d19d21542126c72f1ebe094432c86c5049a0a5c22d85e70b3e052c8154357892a06121a7c61706ae0d3a490c47702ca1da2278c4f11fad1bde37b91bf156e16f454644fd86a24482144c4fd0511244e0aa9060920b041422148ff86da034247bc48d0a250076134801c911f12f428493230245220e26091f289cf139c7eb4877a10a00a492644cb84fa132a3c0c1650f0121be1408307105d161e29c858690cf15dc3e74837820214f409142e39e8a3ed418d83db01360b8a156c6a50de2220c15645978002165c41b485d80963e8241bc3c51d4120267ae885d0b663f4a26fc4df10122ba2414c6af127d11669ba804f08b1209e383871f2681204638f83ed225d1d561e883d714cd1c2602682ab19d22042231c70913d2441c5158a390b8a288c1ea8a3721b628cc9e28463111a0efc1de883b140a28841fe90f9043a28bc948864514691c2651b870921e628aa384ca39041a28dc51190db0e4e0f8451986970d6228d43aa8a270b82443c1dc83bf077a1c245028a2121f228ba3aacf85145a43941068541104e289442a850f0eaa17cc93b81b8904f28a42d88a36903f0cac7d74811871a25ca3f9c3ef08451bc63528746837b1bc40de8b2485d70bac2e285c716611e7624b818485ef0bdc555872315a51dde4a08ac28e073a747c587168dfb1ac40f844b98e4224f21ddc4b9077515462a88de91b0e06fc6f245518aa236240d28de68aa306cc0d48d84817f037426b80be89ef449427b86c3278506f60de85508de306f458685c50b6e2c520dec5bf0b8a2faa046c921037a0232371c3d3274a1b647864329865242ba295c6c31fd63c8422e852b0a52128a33ad34510ad13ae96884ea89cb0f5c272462381e23dca2b2c6750c45001600285648d47001499a434f800a0d3a348c005104d1a1e0028912813b001404e4683800a478233fc00510ed044e0028112883b001420e4627800a189a11ac005046919de00291fc886b001421a42a5800a0a9215ac0050569094e00282528883001422041e7800a079a068c00501a1182600286088b0b00142c244b1800a12c2200c0050801197600291de8c6b00148e4410d800a0432301c0052171180600290ba8133001404c45ff800a3ba22efc0050d2116e600287028b4f1a5c9d645958e421faa285c14b0a1515d611e872f1f2115be34b86a314e9100e4fd85bf155d0ffe20183ff14051436002850c8ad7204490b44eb804600a425484ea8aa3300c2dc8bf889c3138409d450d8aa24db226ec3c5081112fe2e28f1513e10ffe1ff89f50b6e27da25cc90514120ef450344b794b20ef45214465a2361e72216c72107e5104e4958de088070ffc55585b9156d0ffe2df85c5153d0fce357937e874f0e9c6e881b3035e36721d3cddd1cd90e6e34184ab0aea18d21bdc45b0ae9030649681a9035e37ea046c921011a169c0608dfc8697298c1e98a3485ef1c7c5f442eb95b6170456b41bd836a169a0d3c2eb034e07040da81c91b45069e17581a71c8206f46e142eb85d60bdc3f98e3885ef06a40d98da885d7069c72e42ab871a221a147c00526d909be2e385c514fd099e35886bd150d08a623c850c84471be414741b98a1e20a20c2c5b711fd058e1de83a6811f012404740eb82f606e2059c4dd10f500463798010811b06a4498408b8de60bda026c3cb04510106241834a802314b42ca400f8d4a09ba002c011001e001421485f10ced00464be800f8de21bf400780410022177c437886680231974027804d0096001421486f10cfe0aac4c081850446004489d84030a6e33f4371401191ee004400280351ac2328c25b8d568083003c00284290cee01040459169097d022e2ff860112b2254c31f8950808301240278777000a10a433b865d1aba31ac25c83f31291003e00785eb000a10a433b89790bc2003e00286f10d0e1bf42ff86010cae0ffc07585e50b42099c00780b3011a15042b7850f02ce0bac2888ce11ac2095404584730a6e058c020426781d617941ff86f10dfa15ac34385a119d2099c1cd40eb800a10a433b80eb1f3e1a1c37e86010c063bbc74f846485d717fc300883722760dec2d885ad174903ae2f98005085219dc1ff86871f3e33a47ac8eef05d617344b784bf0c0217fc32b914101d629b21ffc6010bfe195c002897507fe253489d8d61191610b42f28d63103e355c44784130a8e12bc893481f800a11cc045800f011a150463581b3103d223e6b186870dfa16846b086f10ad6355c2a38b9b178a16bc5e7442d8c0217fc32b894d2276322c00284290cee223c6ae42ab8096013c32e82ab085a03ac2ff898108060dec4e4498185561974027804b0bfe18044cf89c713a22ca4075497f94be285c1df8ac68083001401a8d6118d601043b6497d8d0e1bf49518f9e92f7) (ReplayFast.packedGroup 6 0xa5c2b942c980ca16c404f84bf00ca15dc5668ad114ca2b5450e8a8b0e160b2225fc5cf04a10b2606284630db60f4c33a40c5a132031431d82c9048910b653d8a5314161e2453c409f80ca027c56284bf21ce2acc28f8ad115961a5c2fc8a6315a61c9439f842d149912fe04f847995e22b42216cad100ca105e0f38416813f019404f83a1959a4e6c8739308813f027c5638065013e299438585770e421abc321873310e62114216862b088a08f456a8529079e0f540c0c2b70489027e0328181013d0cc68738a5a830301940c0864121ce0a8e2d88a728303019438585770e421abc32187cf0b6216b4439886d108a1d843159221047a1cbc0c09315148a14a41e7935e8303439c0f38a3c80cb2a7454c871f0aee060454d87070662283c1d087330e6e0e0454b86b1104e190c15183b91e0a2a54520832b0e8a1cac03243a190da21ac3f087611d163a741d089551482229452b433195322a6c0c08577152e1c1c1678529104e2a4c31d900b14820ef4160d0fb14ad0a8e386871f0ec5060654c85770bc217bc54b8a9b03021c1c34b86b1079e1c7c39786bb029a3ccc9158a5702f629041e981632442118c337888110fe031439f884510622a5428d82a283032a6438f824507ae0f542318a5720064abc11c83b9152a2a6c3218965030104f60aa8b2d0279094622e83308303060432540998d0a19f40788098848b226444b8a031402130c440887f10f21f0c3e4883910623a2c12289e70d4a27f4358859b13f60b042bb8251097e118c14083070f121b444f684790e5a1d1419980d113fe1c1c38f937d225e1cdc32783cf07020ddc26e823d13d60b7c1e0838509b2037436b82b0897f094431d84be84a3280c50084c3110220e44fe824513ce1a9414d84630d620b042bb859b13f621fc418872d04a20f7c9af824d13d627d438987270e6627fa25fc59b0c110b062cd89fb1402280c4fe84c310f23a2c43f8831103227fc38f937d225e0b044fa84bf13e63a4c2bd851d255218ec35089630aa91a861c083cf0b3627ec0989099223a44ca160ca0313fa280426188791d1627fc89783cf26fa166c4fd86b1048a279c352888110720b0412684628583166c4fd872b0b6628044fe824513ce130c4408839060e0a6c31d902713e246fc7a48f3f058227ba2cdca0313fa1ac4500824513ce1a9426188791d1621fc41888811072211444b88990e4a3d744ff870725f61fac321842d25821f3c7c781650d960c3c2368547255a16c43b6424593fa09142318a01098621e47458a030b363cbc79b89fa8b37280c3588a010d2e0914231828b0986220441c83cf1ebe27ec2cd864313fd166e50084c3110220e450186b1048a118c1458697079e3d7c4fd831b108a202c11e894f05f61b1c4f84245a1f627b43508a01098621e47598e8b1102280c12283d313d627f434b86e3268e1b74393891f13ea166c0f389f68d43280426188791d16280c7ae89fb21f627b432d8f3708c5196e35f8b788c1342644fd44c393fa130c34b89f30e2216c43a3860913dd189e35081b88c1327cc2d689f7222a3fb408c86f30e023aec3a183b90c4e27e432d860913d9196e1dc83bd077e27ac4f382330961189e4f985ad13ee127c1dc86070c4e27b432d83bf087e1aac4f346278b5a27dc304c2991d41130e31385b3140627f430486f513ea4d8444588311032205444688390d2e1a9c3c689f30e221d1c4ff851d0b9627c424f8a030d6216cc44b88990af6145495482d11d26055c134846f0c76178437c87530a02141c2618f4f08521e2c369853e8ea717942f489668df3465c3e686d08deb17243c6462793de16c44f9460993f227f42d989ff14061bd44f9427f850e058a00cc01904fd093600c824c818b006406245978032165a275c01909d5119600c846482eb00640ba44f9803213e2059c019016517d600c938e8b33006443e454580321512288c0190a21162e00c8626814b00640524235803208d2159c01905650a6600c829888c30064230435d80320d721fac01907e908b600c822c8ae70064304418f8032063a22bc01908ad157600c85f4886f006421b439980320e622a6c0190b31145e00c858a8023006400844f38032145a277c0190ae513b600c855c894700642a6449d80323d4223fc01909e510ae00c84ee87e700642514303803213b2165c01909390b1600c8edc80570064015408180320202049c093214107a6357864307e6435c365412f8d3621ba035c35910b501a679191b680cf070c702406581a20d6a027c1af1b71012e35888b080930c0c897403f87aa3cea00dc6a72659006647480651136006c00c8067007e11fc024804b07f6067201fc06707b223c446d86b100d2019c1e78753111222d4186801b00ca00640cb889b112600fc024804b00d6013c1fc83f70bc2179438e800d036e1ef413288f9120501ae1fd806780ce01a6032889b11e216fc2e285c711a2232c74a88be80cf019444d80490096019c0f48929058a23ea033c5e900ca226c024804b025e3e7447888db0b9617842f285c9117e238416588cb26fa222c40c88c305a215ec26b842b1ba9019647888db103605ec1f08065116a0644468820d253e17442e988cb0f3a22fa032c3e1108223c446d86b10d2e019c032806900d61be41c688e111520ef490f48418b66083494f481b87c2))) (q (q (ReplayFast.packedGroup 6 0x9043e08803089e349c24084cb049507ae2fe85f90485078649a81bf83c206fc0dd8d9483c336a40e28dfc818b18ec3e3409ba0060f141ec809b0c660aac30280c480930124035cf9b0b5e16c4548404980d62a6c0358ad515a21a64232845d0926401455f81e1143a1c7c359804908f2257c2318245029208e477781ea809301ac56a8ad10d32119422e8493200a2afc0f08a1d14ca01240f384c3149e249c12240498d3211940358ad108ba1acc56a8493200a2afc0f08a1d14ca01242318aa91f9a251456341e195aa2b4438f81e11e2a4d5c26c8aa883c32b54568871f11c6239c359888d111620e441886cb0c76190c327864d20162b1c527935921f6299479b846309be0f4c9d282450df208341f08ccc80d711742328699092e12fc03584b7111a222441c876103c2169c2d8863b1526402c52090c1058112de38f86b31e2a4d5c122844d09860ea2035c71f09d6140c2b68f1526ae16cc25b806a8a07223444488390ec216c47468a0f0782241c36d88a5148113ae29284eb111a222441c87610b4e16c47468643141e2a541e089070e56100452044eb8e3e4d5c26cc245098700ec2eb44bf895e2bc225bc3e70489125e2d88a9c88ff171c2e18aaa83d72b1c0f58aa888bb1174545404987a60c1c0244479860e1b4402588570b663a2c1f383a504891196281889508bb16c453e445b9516168c56341fb8b661aec0fd85b4889b3c2c2d5874c882f08f484943ff8d5e0c821e8c53921210ea61a58aaa871f14b4015434b954a01ae554806b0696118c52c8697096e09e2035c34b08c62964035891b15510d2e55386b10e3e0e3c52c83a914860d2c122818315510d2e1c783a9069608345548a4314b21c7c3588697096e488490f884310fe16cc280883110ce17ca1d4c38f0696296438f86b100d62aa4508891d0e0e0cdc1df8245243e1d1c10685b3110221fc41c883121bd0e3e1c790fb14210e3e8018a4307b62aa434b871f0d620f0474e921f110221fc2d9884510620d2c38387d510861f3c39a83050a0215dc1c085f31eae04d40b48aa326760dd20c3c5b5256a0ffa0bfc3d1092e16f40bf81870dbe1b5436c86e107510dee0c48464869718ec3219099154501ae55382f707960cac87c8aa10d2a0d2c322806a86972aa434b833d0d6223144648aa705ee19141fe85a70d9a08740748853070611dc4bd433787aa003a198c5d303710b8e84c872d253a245479e83eb107a25742ff814e859305342ed42b3953a164c22442a38c8a1f52150c75b23050a361e382e2802b173c00a42519d562932117c5210b6e23ca111c19509dd07a649d865a83170e3c11786ce83031cbc34340c5871a4d7c1ba872f1c35027e1df82830559026e1e283d90b2e0e341558e1b223901ce41c90de80cb11742e784bf0542129a01dc0650076130c01d93b300c900ee039871f0076027c2e490e712be091404d8acd0fca0314439886b108a20e47459357074a2a2c2318251094a1b1c0f48ac6818b1f9447188e70e3e019438585770e6e1ccc321864d158e12fc545889f0b8e012c4068578813700ec04f895f048a439c2e4807300ca163c2c685771d2a1c7c062809b273503164358e8b0b624d5c534409b8e3e1c2c399864305461c2c38f87330c761cac062846308fe0f6c7ec86c5216e21ec22d809b032600aa062c3d7104e0ee495e819309da3a8204fc09f00e61c7c032870b00761d142bb8ab515620604540818b0e6e1ccc1c08643155e1cac06884dd148a43ec35d80c51426091437b90ef08c5062e558886b1d164df435d86f683032ad434b871f00ca1c2c2bb85cf04a22abc32185290e6623347cf887310d6143c24d884510723a2c40492c10d8e0b4c231409f80e61c7c032870b0aee027c56686b10316173c1288ac70c8614a439988cd079e21cc435823d108a3a2c977937d088a16fc0c0418b80ca147c039871f0e1600ec2bb8a8b092e16ec24c888b111220c479387370e6616741c0864302f62b1c39586bb06660f640628f1b06f2091423180d30abe0e7204fc5ad00c901ce032847921ce192201dc2c9013e12fc03285771e6e118c198826700762b345688a6515161c2c38f828707a63c3446382cf1116222455f87e121f240f4527802d06863d941dc817b066e01cc2e490e70a4a16a4146839880e70c9c55a92cb0b76113412285d1190d00ee19882c9013e3cdc231806500762b2c531834b0d2e49e420b8a4c80770194388809f097e0cc413382c91e6e118c2bb803b0316174410683e11e6605342a9807304460e0446383d3272d062e38f8711048a24242d688c714b62ac41c08183059e209c5228aad0772207a01dc3310592027c79b846300ca16342bb85410b92439c0f3856f031613ac484843b0b624c2c38882cf104e14a48e3863b225a014401d93b68317172410683e11e66053477b85530316116c1bd82b28663019456a844921ce4caa164c06505920cc453d84c395aa439c98a4331813e12fc2c7858d0986118c1988acd15a2299450e8a8b07a644bc795888d149e1f2422a902304890cc62c6858f013e130c231833114c21e2450c4331813e12fc16480650b1a163c26184630e56247419883b90776079c22a82ab0dee091448480d10b5a40743408a1310de2232198c2790b5a0cc452944c388fe19641ef895b216a156422d86ef0df6) (ReplayFast.packedGroup 6 0xc3c09f410381b2010467b85fd0bf217dc0848eb7213e0cf4673825720fd015e02b8ce918f1015e02a8d2d08e603641b38d1f008233dc02985fd0bf214ec02b87f50fd21efc3c78243048e096416682d91a0631640778447210632ba06cc04119ee015469685fd0bf2344c12d82430f721edc6748c7901b2348c239805681b3344c0208cf704b617f42fc82430f72015469687c1104601746988ce918f2221c3d780cb10ee339a065c5fd0bee0d14113408f89121b3c1a782770c2e47fa02ec5f90bee1cc4134847b0ca501061b48d1300aa34b402985f90bee0104698873104d211ec1c540578bf617dc29d843280830da4689837306de30742fe85f70082044c1b9836f183a1bb404780d900ba340c020827106d2344c02a8d2d00a6011c23680cb1a5203a402b8d23083e42143678ce71d6e00cc63c83450fb9032e02a8d2d08da011c029848d0afa332407280571a46403420f9085095e13046738b011865023e02e8d03008209c41b48d1300aa34b402985fb0bf215042b38d27008e11b422888010ff21f6c766833d1d6e31e4018831324ce3324694848d0af90176065814b029a05142518d290206159c2938d2700ba03740718c59011e30ca081c0cb00820da4689837306de30742fe85f70302040c2dc40cb80820da4689837306de30742fe85f70196044e2dc868702070d1c75b8ce718f20d14270822681970dcc1b78c1d0dda0454065805d01b3349c241834881970dcc60e80cb1a52039c06e8cc918b2075c08940cb81aa09c4246857d11ee33240a180df01b230cc62c82ef2301017602a8d2d08da011c02083691a26014c60e85fd0bee015c691841d0d9e339c75b803318f21d9c1a2881680af0154696846d008e014c2fd85f90bee00d48c980630fb2200c3f48451086615ec29d838903be31e2020c27106d2344c1b9837106de307402c815304c20994376811519ce340c10a841d05e2348c065804100ba349c43a8217046e059c30984a300ae01e4191811b05ce13e415285df045a12b2065c0551a5a014c2fd8541028a128c91b8d2880bb0ad41cc842480af17ec2fb84a304f602046948c5901ea135c61984bb0e9501560b6805500ae33dc1b48d1302a609a42ad91f51a61015e02a8c1d04b6095c12e80571a26339c698872f0ab60d8c247825280af096c12e8d1302f234c202ac05518f200c40b680530bfa17e40658cf7008a090c3b88057199201740818c5901b21d7c23385908207017402b8cc90bfa17e40658cf704861dc43d187b9008a015463c80310bf6476c65781030eb2021c61981250342080a092cc1d0c0501762fe85f9019633dc12187c1100617ec2a0855f029a156c2b18d2f1a4e483c2298d29099e136c62c82e90c4616a437b40578bfa17e40658cf704861f0440185fb00ae15042af85631a5e349c907805c80af17f42fc80cb19ee090c3dc804500aa31e40188c1d0bf605a4657810300ae1d62065c0cb0bde3322065c3711a3e01541b488871a2631e40b68155024a348c243815b0abe34bc0da890f0f461e9c3fc87d70276339c065815882b705b42c84125824a015429e8c7882ab039c0728d291a0609b4230412586d2344c02a888706e60dbc63c816d183a17dc0aa8125068a339c0ad85b9068e18648958d311a46349c02382850fda1edc3fc823b01964994694415b84d608540b686ed022a156c34191f523ee121c20f8fe70a2e14ba0acd3ab1a6105561b0884f19cd054e60e825b04d2098467b8d3119ce0dbc1b9892a827f102c68140cb8bf617e42a085631a4e11bc228405f84b20974681835d1a6101762f68d2880ab017402a8d13183a096c02f405d9d6e30742fe85f900ba1dc4121805f99ee0dcc068405d80aa0cf468980530fa5015660e88fe80a717f42fc805d00a633240ad816102aa31e46898c9706d23adc67b907d00a9015e044808718b218d461940558bfa17dc02a405380ba17f42fc85f700a634b40af815902ca31e464b8d1306d233dc12187b90f5e3adc02ac33d06a2032a029c05500a6017460e85fd0bf617e402f8c9702a6055c63c8d1300ae04fc67b82430f721ebc0ae8caf020a1d64044808718b2180c619415d8bfa17dc9a9883f02b904fe02f8c9702ae344c0a98c79183a04fa02bc05f192e055c689815318f2307402b81cf99ee04fe1b580d080af06840ab8d1300aa014c02e81510bfa17ec2fc85f704861ee43dd87bf0f5e1df43cc805718b203b40ee81d11a5e32bc0828759027e020c043854f1866349c8f8860b053e09d44428ce680af1ebc0ab8d1302a631e402e85fd0bee015c0448085195e30cc9a98ec702bb0cf4065c22719cd015e0d0805700aa014c2fe85fb23a21d6468f810503a632ba02fc05700ba17f42fc805f0342073c0ec81d7195e347c62c8089019633dc12183ef23a1032e60e836906e6344c0ae80d118f1017e02a805300ba17f42fd85f90196316402f80ff022204246578c79011205743ac8d130f720da40f5c24319ed017e02f805d02a230742fe85fb0bf244348588edf0a82156c693868708a220043df82430495032e02f805d02a230742fd85f901da032c88690b11dbe15042ad8d270d0e114440087bf03d6092e67b83691a263adc0ae8c788197017c02e81510bfa17ec2fc8027003e052c0658109019a0b3463c84cf02ba344c1b4836d19ee)) (q (ReplayFast.packedGroup 6 0x4c64b80430bfa17ec03887930f2e1d643fe8033005e002c67380bd1865029669480571992016463c816f08ee00246918013192e029c0528033005e339c61980f3015e01c43cb80bf017b10bc23e8d26815f015c6648013192e1524056c5e91a5d029606e80091a46004c64b804300a617f42fd8759014a1e4c26784d70272349c2a08fd6814f016463c808900db49d465740598012348c0098c97008600c408080591a5e01b42a0854b00b6349c62c847d1fae13c414e80dd099e02940428089186632bc8f9922503aa172c33f40a58bfa17ec415406d8026325c23b885f0f36204c029858680b3004c64b810108ee152429c8f7a80af34a40098c97183a01640d181ab035e32bc62c8d2f0cba30cc02b805b8012348c0098c970a82152c8ca8d2680af004c64b81ad1a3e068c65781ab18b202b468181af01ce11dc02180530db2199c33686d5005e12f402b86e5100a200c40985090452002c2c484e30e6a20c440340599a5207f42bb85f301ce11dc0048d230026325c02982010f461fe40058d2723de12bc3d584cf1fae1744122400b8bf617e42a58450801317ec2fb8009001634b423985370865002e00485fb0bee002c63c920300b234a4245805b199205dc07d808104aa002c63c847508d201b46988d270f7205d441687af00bf344c0658ce680b70164694805b00ab004c02a8c9680b7002c63c8013192e14f45d64059801631e400485fb0bee14f43f1400b801230742fd85f702e6002c6988475086212bc2f58d29097630cc09480d1003e02bc397876a8017002c2f58d288017016469385f70bf600240058431095e05cc0098c97097630cc3fd9087199232bc8ee81a318b20d7c8fa405982e630742b080d08017123c0b985fd0bee018402d847108d234a469384a31a06002c664806d01f61ee4040882d0f5e339c1138225067a0a7c153810f1865002e0098c97001601560d181ab035e32bc62c92531a5d002e247805300163164078805f0ee21e8c103400b82e6128c681848f0026325c02a83f50a26344c0058cf680ab17f42fc80f7186625a467b82d50fe60902004c0350026325c3fa87ed0f7e1de402a8cc90012119c030847308e211d42348d2d1a5234c469380591a06029463c805f01e203dc62c8c330356108c8f182cd05aa133c67b9255005225aa052c7910026325c02185fd0bf604040538757034206ac04181ef18b1017e2fe85f902e6144c0f54059801211d469884711a5211cc69687e90f1e004c64b8053094605cc41b8c788013015466487ed0f221fd43da87e9006a004c64b80570012035402c80a4801302f463c80350fd200246968013192e010c0298c1d00c6017c681826504b2073c689405f8026325c02180530fd200d40318255001234b405e8c7902e6015466480570fda1e443fc85fb0bf21184694805f18b203bc3058d272436113c69784cf24a202964898cae80bf002469680bd18f205cc02a8cc90fe21dd43f687f9006a017c69380a501ea30cc08f8353195d017e2fd85f900bd02f601a87e900aa332402b87ed0f22029e0098bdb192d017e26b844e80af004c64b804300a6068c0d581ad195e316468f80ad1a060394031826504b2344c1b28cf68013015466487e90f1e004c64b800918f2040429d88b8801317e40098c970fda1fe40538d27006a1fa402a8cc900ae32bc3c887790fea1fbc3da804300a6017c03a81711a260174698805900c6098412d826519ce33dc68182150c6225ac17682cd05de347c62c81ad0886002405e40a78a961ba202cc5fd0bee016407280df1a0630cc9118319053e0894673405f8fda01546648057210e32ba02bc7910026325c029897680ab00d402a805f1a5a14ec63c816f210e015c657405f8fea1efc03687f10eea1fa43f680350026325c02180530bfa17ec2f68d2901b2035407c80ed01e6018c6818c591866017c132825f014e021467b8d1319ce0a7c3ab84fd020231e206cc5ed1a5205dc3fa87bf00da1fb43fc80350026325c0528d272436178c69740a58fd21fd40098c970086014c2fc84810c16095403180e91a06203c1398cf703c6339a036c5f908e611c423a84691a5a34a46988d2702ee03ec47b882d19ee22f467340558fd21e3c0098c9700aa424463c40558fda1e4401a8013192e010c0298c1d0bfa17ec85580ff02161d5c02a8cae80af1fb43c88013192e010c0298c1d0bfa17ec082875700ab02240438c591866180c0d0813680831cc423d856b00b9004e029804119ee03640b583671a3e015c691801304aa097412c8d311a06127407c80ef01ea332462c8c3303620b643604013820631e401880571a4603640b5804119ee011402a8d2d00a617f42fd85f904861f043b887bf1006004c13a80a51a0601b4694847721461da461980d501ce03743e28cc918b2349c0eb9075099e113a036c48501fa01b2052c0d9002609d42fe85f9008233dc12187710f46040c63c803100ae348c1b38d1f008a0154696805324ce34a4242857d00da332407b80f1186631640d88986802717f42fc804119ee090c3dc87af00ae348c06c816b00aa34b42fb8ce7110a0a7c052847708f634a469884a304fa340c00982a7186502962fe85f9008233dc12187b90f5e17dc673888501b2040c3e088230f7e31e401880571a4605ac02280530ed203540528d310ca2) (ReplayFast.packedGroup 6 0x47c2318607005e2b4c1e5833d15aa1a7438788ef11d6037c1fe832b159208741ac86af0235047e303802f15a60f2c19e8ad50d3a1c3c47788eb0d6a0ff4195821d06b2046e429838305ea216c0b2847706a90466535930116e9032e06585f2809f071402740d3852a034a07bc0f7034a068c6ce820908ee4da43d440f784121ea43ff850908ee03dc6d741158a562072060c0c10aa2391a00cc743071e0062089c5cb0ec902ee2e6818e816722b405981a9017502ce6b981a31aed00ae215833901660edc25484ab067600aa087c26f08fe2a32084c3671c36221a082ce210f3e0e9a081c8dd11ae18fc32189c480af11745344047894a172c02b4043808e010c2ab4101865e1a4207fc0eb159503f65468ac908962aaa02bc5a50b4214b402b40c59e5a031481340fb85021f0c25a82b081f31cf47458ffd0edd03de71f81ab1c0503be39080ee81eb2a5c0248a6a81e71ac433a86ca81df190c1ff40eda1ea172406e80d881d7012453b4011802205242d04079a3de10ec49b807912650396393851d0e323f1a06fc38d06561cb41ef92de8157127c35580ab087d03763808335022e153206cc72f0b0901a634b806880cf03ac0f080671b61035637580d5039206d46d940d59b9a06c472940cd865a0af2065c013099902fe0ce81f30489029637b80a50b6902f60f383a8817706bc6b740af95e602ec5bd40ad85662ada053c3e1041a0b22052c20d013b00ec2f94099880e0aaa048c08f05ae2582047cdcf1b120d146e340038a6e11cc0014089a1ce172c043c4a50e861a9c88a8fed1ea60afc28784c91d76024408c84390c0210dc2108293230102160df81c7039207046c540838e5e41341bc408194de29ec534879d14e901c635481bc80db21648a48aca80c337843d88d83035e104a010d11b0041017e085896f052101760d381f70489007e00f80250e5e142a025c17f08c500e614d8462803b00745228a4f0b5a290200ec01d1d3e1bb45258a4d003a290474a8a430af6172c527870714a21c7c3588697009600e47ed83e7031e0b3c29483bb148e18ec853404b803a3a5425287430b9629042d88a3d0a1e06e415f847d0842180c262401d949e294451f86bd114e292c0248697147a439c52187270b823c544458815103220c45268707243e290409684d30a3a3a4c2bd851505a24aa45238f6d0d4e017429f812102021e2c00e850703b6012a02ec4290a7a4de42f585e51be500e61e787270e221cf434b85ad148a172c02e82450a8a28ec52683d308c60fac36380391491017635886970e4e17141eb83d5221e118c72b8a3a80b729e40248acc80b330049848a90804f0f2c0134057898e027202ac3030445014e346809880831d040ff40338936197a018c2cb046900be9d78ad2804f24941c682b8802705cc93b400b84b6083c1a08141109900267bf8846800f00246918057000e31e40058d2d0062009c02a8cc90a72004c619888300da32ba009c00b1a5a001c63c853900ae009c02a8cc901f600cc0188013192e0404017804300a617f42fd85f907a20a843c28083010a1fe462c81ef00b60332019c00b1a5a00c40098c97000e31e408081a100e21e4c3c383d0804f004c64b800718f204040058d2d006201c43c98013192e001c63c878700160f446964007800e002e2f58056800f34b400580071865002e01880570012348c0098c97098248fc3fd89171a4e3324657846d0512002a003c00719ce00cc0038ce70012348c60e8d13004e010469890850c2e00a4047812a808300c40298040804f00bc0048d230026325c02185fd0bf6009c07f810b210a32bc69880870eba0172019c3512279001e0048d2300ae1214003825f04c2340c68980fd0be9001e01880570026325c02980331a6211ec0208d1300b21ea42f885e51992001c6974059805e00246918057090a004c64b804300a63d3c2ea80d50bea340a019c02f00ae00246918013192e010c2fe85fb0bf200cc66480fb02de49d44888caf19ee041404392f7117900ce01880570026325c02a80df027900c62a080570012348c0098c970a92152c69784e71a4d00be0048d2300ae00c463c803319ce00bc61980591a5a03dc26085f911ae12140098c97247e08c449b90691a4e0b142b88d310a96344c39889a080b303dc24281730462020202bcd2900b2332407380571a5a00246918013192e014c2fd80a700c234bc0448c79020208043d187a50f521fe43c887af0ffe1dfc8a98d270a82017a044c0a50111029e02c8cc90026325c0d78d2f00c3015c2f08d2c80bf106c7eb91ef099e12bc3d5931300c234c4842817900bd029602b83531a59022602c8cc90026325c6578d2901ce4692036c013192e010c02985fd020a00c42fd82a10112316409187850ff2020c2fc8783211e0684697934f2342016e26784531a4d016602b85ef1a59015e0098c9700ae332402c8101020a01b463c405980ae332402c8013192e016c6948057199201640528caf014e31e40298c1d0cee084461984cf01c611dc29c888e814b004c0528c96814f004c64b9275195e02960dd80ac80b731640e183fb1a3d016602b8cc91a52016463c8013192e016c082806c80b734a402b8cc900b231e423b8c1d014a3164076805b014e49d4657808718660834301405b8026325c2a4805b1a5d029e0b780091a46)))) (q (q (q (ReplayFast.packedGroup 6 0x11e36186ab0b5a296c2c5804681470cf41dd86ab014e0ef4587805101da0ea478a85c11116028c4188a5d14ae4aa41a1861a81db439c074ca5b01cb16b452b40a781b20cf41dd8ac7014e2c3c1e78a65064e44bc1f08f370e5a222c444824508c61f8480c8ab501ca016c17986c3155217147f08a9a81cb0c9c89788890fc2091480c8ab515364e1c55f80e501122a2a072c327225e22243f09019156a247c0bd8a9b02fa0a1c4458831103222343e4871f0d621d04471870d0b8e4004184830b119e2aa429180e51d2614542fe864d1d59029e532832701b22b1c19e83bb15aa3cdc231937111121f8448f817b01d2029c02d80ed048a233c96540ed829a08342e881f4814f05ec17980a725960912074ca65067a0eec06c8ac7064e3cdc2318ad526e2222c1e9871f0e822aa4418870d067a2a6c28e92a91a7a21941a1903d18f9036631280d900c62c3a06cc125077a22cc45786970e76190c2fc833d07761c3458780e901b20e0419f8a5701da4cdc484834b01df17440a6803b0105036641980ef05a60c14231828b01b103a634b873b0e42190c357870d01d104961de88b3115e1a5c39d87210c861abc38683cf161e03a68978739039a03cc1bf8529024a222c12c80e9070a0cfc1d88728824b1cec321870d225e0dfc294888b0a620cfc80d40ed87be0eec18d828b003a0ef402886970e76190c2fc870d01b20cfc99b834b01da4e5a06cc64310664bec29a823d10e60bec42288390d8e165452a40c98d2e1c8432186af0e8e01a4440887f01d221143e8883126064bbc3e792fb008a096423581651f6e18e4457407381b2296a031cac70c861c7c039806314ca0324122812d08c60f6c0928a8b26ae191c2e3888d155214d442283810aea4c0a096c3a5111a20e4096412580c629940648125094a0f6c36384350d2601bc446937d0b660042037c84510724c0c960823d060a01ba092c2450c861c7c3588ab50b7e1d34446884510724c0c11e812508c604b614d90fb143904961ed86c7051a01bc48e89468193018c53280c90d762aa2064c06314ca0f7432186b10c8e2a2c2a285d3156a1f7c117888d064a211441c8ff30c5200e450e40738e162a6a031c6430bf2239c471871f0d621cf40648073048a0f540e68f0d209e0dfc079852904ca2234445888908da03a40b287e10d12018c870832710063edc80d83b1274a106426891ea8193190c1ca871f0d621cf43328695123a1f9455f90f9003a0c9c064824507aa3c34445888907621f841a58f6521ce4b2a064c91d0d2a2afc87c801d064e1f9434980c90772190c1ca86b10e7a0f84092846326e20f4c445837f0e720ec41c0823d047e0d2a092c20d0636405c448841104562a2c1c08517120216ec55a40c98c860e5438f80c90d2a247455f90f9003a0c9c016866308c60f3c1ea8245041a224454586470696053426185d10076007e00f819e8193190c47388e30e3e01cc12283d5039a3c34827837f01e614a4444846d04ca03a417e87e10d121f2c8708861062101ce32183950d620f84106807310b6222c96086cb26fa4dc418285010b66118c9b185f3151600ec78a83a880e7190c38f86b11e0220c498192ef0e6608f422282b7075221c42a38a8b0e9a174c039888c80170e5438f86b10d2e1c1c00581250256487c3a385b310f23a2c9a0827907aa118c122812d150a03243638457041609241d4937b155e1444892412d8e8e21e474584991e2a2abc261834a82570e541dc83bd12fe007487c832b00da0d6455c41258d2e1c1c1ca800b10fe222c9108747225e4dc400e83b912fe0f3c1ea8463071a0c6c092400b8d2e1c1c005885b10fe222c96092210e8e44bc182801d07720f3c1ea8245041a242a005c6430d2e1ac438f87070fee3c04418930325de18b43e792fb04b611b40b28381025604b4413800f01e60ee41de800b01d200749488689065622747d788d2825b1c1c41892fb07023c04981823d0c860e54358873d079e0f541ba8245029a0ea41d88397097104ae383883125f60e047809303047a190c34b83950e3e1ac439e81cd0faa0f3c1ea839706ea09141d8814d06950496208820d0489027e54e8a67053e2b9c56a87070de21a6c35a8307110220e436887c30562038c43f883110321f243ea864f0c9a18ec4148ac9013e23bc4758281025604b41d481252552055c1be90a30f2e1dc445e82dd23561d54482827e825b299c14f8ae715aa1c1c37888810f920c1c04f821d0d6a1f5431d882915920a8c560902700922a3421693490d4e091430e803b0ba21b9a095c29f15ce1ad41838ad50faa18ec4148ac914ce04c4092814d048a4d2420a412587520bdc28e857b0a2a155422284d526ea2a32091cacd159e1e245304121943a286450f88ed1411047e1868889077a2d6c7b08e988237284c50e85ad141d002623186b500122b4c568878914c61aec55382f704a22b4434d8e9d07821c4c43c910f1d1616dc2268ab280132b4c1228009154e1714568878921de293404d8a6280132b441eb8789023629341e080088237165c53140098e7a0a0435a83070d363a74389927b11023f6c15687c30f9220e436c8725043e0ac4170829b0da203ec90880090c1d012e0698fb3076d00be56a869d15a643ec533802f0e420bdc56481e700ca115406f8ab7151a012c122402f959e) (ReplayFast.packedGroup 6 0x13402b85cb12de0fec0858197012a035c4458819084e010c914818b071a0cf40168661087a1ecc08a8035020901360008047099e124c02d80ff14ea04bc538402d8e4e01f4089810d00b6015c07f806d0c8e04aa013c727008e001c23183d30d7e3c2c44487e1003a00b480f886301462b32003c001000e3cdc0264007800e0004145831b0e4e011c1ef8f37004e2244363824505f6171411e8751023e223400e883b21a20ff4036821d25220142013c0470002001c79b83df0636009c12285c5023e00741e590d1071a01b432b84110bd239f2013c3df00020c6c3938047041a099c7858889061a00741e5890a800f0004023800707aa09144488267041a0f3c79b8027003a0c9c02683bd0e26018c5438ac30b8223cc117851b10aa2ac2031c7270d2e002c88785c115110136566804180c62b42013c28b06360f2c01380da800f000402383d5048a22441e78267041a0c6c02d80ff00ae15bc2e08f37243e002c1dc890b1231000600080690e4e011c3a0800708c61afc1e99347111a22243f08041009a1e24004830714f202ec98d80fa809b287450785b1141501060918a18800f000400380b71599001e0008069008e1ac400380df0082002c031404194362b4454c80ff066e16b4122804d1565001e48e800100d21c9c023801d07760f34003804115a2252c54c4041864e1ac439387410082060c39f800b048a14741f580f480832a6c031930f266d00060348727008e021c5668a9b0a3a2b44031857b0002118c06f9099003a0eec1e6863b000e0102000c57b0e1601a43588a1d008e0f4c9b88f2b118e0b3c294888b1112007455f864f0fc2000435383290c35021e0348047010e283c0558a97040a1a943588337048a4ad453e85c1243e2a62043c0470a8201a439387110b5a036496c80e51432286c005808708c602d409040878e860f7c93f85cb256a021c17140e5808e150403487270e2216b406c851d05061e241df86a520a6118c43f887910323a2c75980e516b64d8407c8f5d079e0c943bb40e59e2a16cc2e29115048a05ec95a8163150e2a24096801c81b32ac450986b10d2e1e241df910f030e118a034cacf008e287c1418ae70e822b4c04f846300d24c3c56a8ad30e0e1bc443f8831017b3a4c54e406995aa2b4c38386f110fe20c4440884510f2150417b86a511de23ac4c48ac90f9e1cd443886af10524c0c91985810afe096c034830f09664ab2055c907153501ce3a181010962006411980aa80a32b0439c8ab8809b129474a85d91d762122023c04701b22992023ca67009a01cc52a85d30a1e02f452e86a7008e08342f9803b0662209491e404794c6014453080a3003a0cac05e8a5d14ae01cc52a83b914ca011c7fc900b1f5e10e47dc40bd8c0e295c026807314aa143c2e98a650b5a0cc452d820d1d7645dc2f9407394c61c7c0288a6500e62982028c04d14ca298c3838051017a29542e9850f14c2192c533887f10f2083438f88311d1617cc2bb803b0f9e442c1d4863b0c8629749bd92ff1f92297c3538a5b084225c48498125043102f65308a6514c61c1c32588791d16299c78a80ed0751013605e8a5514ca29845318707009a192c43c8e8b01ca0ea478a8a6681cb299453080bd009203b408c40bd817a0ea474a8a5b01ca299205eca6114ce1ac4531871f14ca1a5c1228707278a171488783b90176028c00e832b07da297452b8089272d01ce051801d06561a5c05d80010772039452d81e707523c5444583ed106229743538a57255219a430d404d81460074195869700020ee4155811d009a2b9c38f80b514aa01cc1f680bd14b901ce78a849900e60ea205ec0bb0146007444580e90d4e00040f383a90c36295a05ac71f014600741dc82ab023a0cac34b80bb00020efc0968a0f11160fb42d68a1514261a9c30d80bc809b028c00e832b0d2e0ee487c804d14aa2a34541871f07da04b2026c0a3003a43e414f83b9124a087419587070d2e1acc02688af1166299c52e83c30e3e191417a87e710a60e0c1ac85071242216c2cf404d8d66028c00e804d21f20e341958697017604bc560800b025a037c396888d1116118c3e4883910620f4c14380f320021b4491a82dd105e091428080b5047a426c1f0820d0a2e07b40fc40f38146007487c88d311aa03cc327864d01be118c39686b30772062c15587070d2e02ec182830b0d9204dc46381cb23560544279810d155a0e1c69b83fb19ad043639680010e86043209bc01d21f2235446986ab05561a246748a931bd616b4954805f155a233c1d440f38e3e1c1c34b80f306fe073429485070a0a25ea097c0a3003a0ee4492821d0c8a4a4441a8e8b025a00ba05dc7e5014600741dc80bb14ca016c195892515aa1c7c03186c301be1cb4231937107a622341f6812f157e08cc50e40bb814600741dc87070176012402b80f5023222dc45d86b3077e282c49290f9043a29c43228a7b05ea1c7c283850507060d344bd8852817704dc1d4872301b20efc051801d077202ec2d8857b1416249487c821d10a629c205dcf9f0e86036409b83a90e460efc3f280a3003a0ee450792d91d3e4b3438086f3152604041f680bb153a4f1412241379d2a3e7a096c00b26e2037c23140a7a1f22b02051c0a7077a028c06cca530b62295a051c33d0776029c1de80d914be028c52a812594ae)) (q (ReplayFast.packedGroup 6 0xbe0178019033a0d4c00c819d1d76004c0ca80350b32014201ac01907ee00f2017c019007a000400185f3074e0fc41fc83f701c238844868265005e43ec009402f81c223040ce92a50086035c1548049141e228450d85830151008600c806703e5006600b801907b2004a00cc00d238217cc75d801300220a6402a8e9b08c6000c122810f001a188c814807500fa1d2470d85191fda022c10a80cd080a00bc00e400380da4bd42e58ebb1d3e1c04001801924ea1034203802106b6015400f40198006172c252806d006a000475d92f51d3e01e437980191d2a1d0c01f80530be613dc3b58fc080a714b437987010dda3aec12284a50a0222ac01e801308c61d240a790fb032a0a6426e83af09de1ad4045839100f6085c00e83b9049e0354029830700c2188431e8842807f09140688ce90be622ac01e40038b96129403680351d764bd474f80790de60064122874307f20fdc1fd803f01a233a42f9890d122e22ac06b80e11c42010c1d3811504ca000a00cc6c700da4bd42e58ebb1d3e00441ef86f30a5a007c9e0801920120eca036d2f500cf0644031801e80a7086c8fc85652261010e96387ad035e06cc6b2403d807a01c2006c00d0bde010c0298067003e0e34041801280a7010c029801f001a101c747405399d20aac203800c80870fec006c245001a23943d0867900861a2c4b692c912461322021c7431f3d0036122800d092a04740d3803f87e20f64155801e801b0034674803f008643ec1f88245001a33a401f83f90e36010c30180b3257a023c060404380260034674803f007617cc25384e9124500360448043048a007c0f38001008e001c35882ab077201b41d1800d066e2ad2021c089011a010c01f803b07b6129c2748f5480870234044833321f6010c2b3856903de100404b89390769010e029804307e20ed2046c09d01130214044808c811f0aa408d408d80ce007a044c089010a007c2f983d91e3244ac0214089810a007c3a780431e35021604d801280cf1d141228f1b07b23d5c33e8685007e1a8c033405386660edc021c6850d1e034c14a805309e900f601e80431b2a06cc7064067810a019a038c07112510146028801c810f223444488450ec2208422d4081954e2aa437f8aaa80e701240408a6c80db0f2c0364071858623ea036c3c7003d00fe04681f5048900f602181b50392363200fc00100da00f400e801f0026439c02383bd048a208443c8e8b1d2a012402b803f14f501b6009803d21ce3a5402d403d803a011c00f8245007a2ad456880a307462b5201ec01d008e0ef441088791d16220441c801f048a00f4231869700260f7c03583d50d62047c797824d080501ae0348ab6803f01ac009820d098600ec0a683e1003d01ae2e8801280d316b454e406383ce004a030c463060e287202fc83110324aa428a83810262447202ed275082101663ca80b0809f0c1c08d404b8b760aea015c02b0759010e0e3804e80230f9c008400180022a5a00bc95f0025000600093091599000600b84630002068402590fb159e010c39383a1072a01c45668711255e08e41dc8ac30d6e443c3528a18802f005c1ca804b8742004a00bc3a1002e2a92021c3a11549005e1d08001034201c456786bf07ae2b3428e87150e4e223444587c9103220c402185b1159615ec28a82d125523a4c0988133088a0e0431d846f04d20164025894316f602bc00b8a5f0c6e08f417282db0ce20a0418b84e48097000456782cd03420ccc1ec8a8700960e742f0922680b3172c98c8e9f057e03743798f9316e500d6044862680032b342d885ad00b24e6c122931f00024c2a011c40b07f20684207805d0026446c1bd90eb0046017c204801d00c24a04750926b223e19f47cf806b259219ac04985b5019e179401a406180ba4abc009405f87f206249c081291dc20f2403d405d87f203ba028c8c11c420d0c030404d966640b45654035811e1c1472592110ee6080a015c191005500be04888fc805b1a9c9644029863e030c2f3401985260a5c00c4027a74a223435c40258d1e0094014821b0c2a0e6a009c001075100360f38a12800f2b4c56a800107521c1c0068a1f15ce027c37884631102211406f832b071a0f7c3978213159100060038001001a001c567801d004e18ec4c48013000e2b540238697007a49e413f8245079e05ec106802d009229ec54e92e9089100b62e9805d03ea031c0a38458804f001c56a8047003a488443f8831017a2b4a009c0071626007456a8ad30e0e000414f84631e6e2b240648828801b00bc0534007800e000401383cb0e120fe41f08541004e000400383fb005a066c7cf83e1048a0f2c08482ab071a0ff487c833d095e1aac01a84cf1ea64b24287908b002646043de890d001a1c740db80f7225209944978e6311464dd408191aa806b177405f91611eaa032a016c001000e009c1f083cb21f20cac393804708c60f4c35f8f0b111620c4914802d25ea00d475386f300e500d602d80ff01ea16c4749939b0c8a29c2016c001000e009c1f083cb048a171415590f90e4e011c23183d30d7e3c2c44487e1111a0a1c3a0817b00be1a7c0f486930d561b84339804d00ae3a7c2208001004e0f2c15583e100be1aac0038541021209142e290f908c61c9c02383d30d7e3c2c44487e102f61a7c14387410d2622340f486e10ce6) (ReplayFast.packedGroup 5 0x7c56a8041005e1954018829507b6005420290b4806318ec00e870d003e2b5438f86b1143a2474231806105360c840e6885707020f3c1eb83330e5a3a2c1bc8377048a0e4c9be81470c5e14cc12785130b6607ec1f984ff01e213d2017c01f15aa2b4438f8041143a00bc231803126fa0e942d98245002e1aec55a937b155100c62318ad5111a222c3e48031048a0f5c811884b082e2a2a018c01f15aa0f744af8ab50d762aa42db805f153500be56a9099008100960188035062a00bc0124035a1f6007a018c01f003a009401890fb0782046a019c6bb048900c62e48016805f00741e083b9003e43ec50d802f1422285c50785ad1f9a284c0018a0c805f1ac487d8a1b05ee284450785ad1426000c87582eb0e9a222c1ec805e804b007c87d83150d621cf400e8ad10082287438f870d005e2aa40128abf0bee117c1108717111a0e0c42988350e9a0cfc2a1876e805f007c18a871f143a0ee400e802f157e1c5c32287f710b64abc01c402f943a007c00a846307b2446c747802f048a06240c680650aba016a017c3a507ae223406287c920462a2a012c01f21f60c5456883d90772007400f911b1d1e05ec0128ab50006005c0ca819300b6179421b40258e1a1c7c39e85210c1a06149bd886b0cda222c4328a9b067e4aa200ac01f07b63ed47a286c522361bbc380811702f600c402d8a790006005455a835715510086009802107d2174c0124021802600bc01280211ead00be1f28012804b00bc0128000805f004c7ab85cd0b66004c17b829521f605ec2f28001200601cc48e801d07c60ee420282ff12ae0be4356909b256613c411e91210102488c043807500ee1d340938ad315aa03f44c48e75020e37c2014c91d156e2ad455986fd142500962d98049002643ec48e85dd00561794801801d004a03ac02b805b14f6282c35981f0804b004c95780132006007412282f7052a43ec1dc840505fe255c17c86ad213608f40409223010e01d403b874d2052262402c4021802643ec2f280250936008401482c724464b4a010c025002643ec1ec84630006091400085e5005e008408891b311b2066403e84a0805f1794924807f006500960018f9e8043013c01b4019803e018c0cd4017804a007c00c8021002e003493a8098804b008400b800d03260ccc1ec8019080e13b41d740218032079c292872f21ce007c147833321f60c741ec85ef081a14341bb91ef224214cc30f867b0b41006600c81e7003e0f9c0068193051e1cbc2928003063a00842f9850d1d763bbc2a680250601008601d8019802e0064001800d1ee6188c3b585f2803300841228019007a067401783ab0025))) (q (q (ReplayFast.packedGroup 4 0x10a430884fa8013000c00480470026079c5688ad5156a1c7c22a8041048a037c03283d5259616fc2318a8b084e012a004ceab0007007c87d8025123a005400884630d6a000c0048a1b243e16cc00b811a8013000c00884630d6a00740128015104221e4745887f1062220441c87c90f861c4c48e82af060e0a0414d80b905620024368826301c61c7c90f864d0a020e942d98021048a133c10685f30aee1cdc1c2801b255a1dec02282de80371f0c25e82b08007004423186b5003a009400a8821110220e448e8a1f060e1b4428087c30562028493d8ac10006012453d801b0159000e0018ab70b5e00b453d40218b66005c0524011802a007c008802112be01aa010c01f0022007450f801515a61c0c56083db004a2084440891d006200bc0248a7b0d4e00a400b90e70056127c2f481e5004100a600e8069005100be48e801d1042220400f83db005e2b4a018c01f0b66005c37b802f8d8e01bc11c8ac88023007c1ed8015003a1ac414a8025104221e47458881107224747af8011158a3d742d9801715664dec2df8033154d004600f92af080e0a5400e8025002a2084440883907b624743588f5f10fe20c4389871f243e16cc00890df0c86100c47a81fa802b009400f801d15aa28745688041002a2afc110839f060a04d4030401595a2) (ReplayFast.packedGroup 2 0x37c9af800500162b1446e823d1a7e345c6688d3b11be202c0738780801f002434b8003072a001c13c83b9050e0f5402688890fc21ac400781e7065600444348a13156643e44088aac8023000c0048697072a001c13c83b9124a08741ea804d111a20ec358800f03ce1b8436e802702363e7c24890f916be)) (q (ReplayFast.packedGroup 1 0xe3402e8886800b000c22a8003000a026c02340058076000c122854100120e54003801907aa00342d985e90bca01344468845001e118c1c6872f07be) (ReplayFast.packedGroup 0 0x2001c00180050109001e002801300060f141ee8f350046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27459 : (runProg 6 (evenMask 217) (s27459,get4 s27459 0) p27459).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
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
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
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
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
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
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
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
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h14 h46 h64 h78 h91 h96 h106 h112 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u128 (R u112 (R u96 Z3300 96) 112) 128)
  have u126 := (R u128 (R u112 (R u96 Z3306 96) 112) 128)
  have u124 := (R u128 (R u112 (R u96 Z3309 96) 112) 128)
  have u120 := (R u128 (R u112 (R u96 Z3310 96) 112) 128)
  have good : Claims4 f s27459 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3649,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z780 u14 14) u48 48),(R (R (R Z4749 u14 14) u78 78) u126 126),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R (R Z5833 u120 120) u126 126),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7182,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u68 Z174 68),Z3877,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u53 Z1027 53),(R (R Z4851 u14 14) u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1853 68),Z6142,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2743 117),Z7806,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4090,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1180,(R Z5010 u126 126),Z1180,Z1180⟩,⟨Z2030,Z6442,Z2030,Z2030⟩,(R u121 Z2944 121)⟩,⟨⟨Z619,(R Z4566 u106 106),Z619,Z619⟩,⟨Z1394,(R Z5543 u106 106),Z1394,Z1394⟩,⟨Z2252,Z6861,Z2252,Z2252⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3729,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z882,(R (R Z4768 u14 14) u78 78),Z882,Z882⟩,⟨(R u65 Z1698 65),Z5954,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2610,Z7245,Z2610,Z2610⟩⟩,⟨⟨Z228,(R (R Z3979 u14 14) u78 78),Z228,Z228⟩,⟨Z1077,(R (R Z4870 u14 14) u78 78),Z1077,Z1077⟩,⟨(R u117 Z1907 117),Z6222,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2760 53)⟩,⟨⟨(R Z461 u14 14),Z4158,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u96 Z1222 96),(R Z5049 u126 126),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u57 Z2095 57),Z6534,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3001 57)⟩,⟨⟨Z705,(R Z4609 u124 124),Z705,Z705⟩,⟨Z1469,(R Z5676 u120 120),Z1469,Z1469⟩,⟨(R Z2342 u110 110),Z6915,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3465⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3786,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z940,(R (R (R Z4789 u14 14) u78 78) u106 106),Z940,Z940⟩,⟨(R Z1763 u106 106),Z6018,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2669,Z7304,Z2669,Z2669⟩⟩,⟨⟨Z306,(R (R (R Z4010 u14 14) u78 78) u106 106),Z306,Z306⟩,⟨Z1123,(R (R (R Z4893 u14 14) u78 78) u127 127),Z1123,Z1123⟩,⟨Z1963,Z6294,Z1963,Z1963⟩,(R u53 Z2822 53)⟩,⟨⟨Z523,Z4398,Z523,Z523⟩,⟨Z1299,Z5227,Z1299,Z1299⟩,⟨Z2189,Z6590,Z2189,Z2189⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z721,Z4674,Z721,Z721⟩,⟨Z1518,(R Z5740 u124 124),Z1518,Z1518⟩,⟨Z2418,Z6941,Z2418,Z2418⟩,Z3506⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3833,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u4 Z984 4),(R (R (R Z4822 u14 14) u78 78) u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1814,Z6074,Z1814,Z1814⟩,⟨(R (R Z2718 u120 120) u124 124),Z7465,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4040 u14 14) u78 78) u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1153,(R Z4927 u106 106),Z1153,Z1153⟩,⟨Z2002,Z6342,Z2002,Z2002⟩,(R u57 Z2927 57)⟩,⟨⟨(R u4 Z563 4),(R Z4512 u127 127),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1340,Z5287,Z1340,Z1340⟩,⟨Z2223,Z6682,Z2223,Z2223⟩,Z3331⟩,⟨⟨Z744,(R (R Z4718 u120 120) u127 127),Z744,Z744⟩,⟨(R u96 (R u91 Z1585 91) 96),(R (R Z5780 u106 106) u124 124),(R u96 (R u91 Z1585 91) 96),(R u96 (R u91 Z1585 91) 96)⟩,⟨(R u128 (R u112 Z2486 112) 128),Z7038,(R u128 (R u112 Z2486 112) 128),(R u128 (R u112 Z2486 112) 128)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3684,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R (R Z4754 u14 14) u78 78),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R u96 Z1649 96),(R Z5856 u127 127),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2576,Z7191,Z2576,Z2576⟩⟩,⟨⟨(R u1 Z186 1),Z3882,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u53 Z1039 53),(R (R (R Z4856 u14 14) u78 78) u124 124),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u68 Z1860 68),Z6158,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2748 117)⟩,⟨⟨(R u65 Z415 65),(R Z4112 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1189,(R (R Z5019 u106 106) u126 126),Z1189,Z1189⟩,⟨(R Z2052 u48 48),Z6466,(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u57 Z2948 57)⟩,⟨⟨Z637,(R (R Z4582 u106 106) u126 126),Z637,Z637⟩,⟨(R Z1418 u27 27),Z5551,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R Z2267 u48 48),Z6898,(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3737,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z895,(R (R (R Z4774 u14 14) u78 78) u106 106),Z895,Z895⟩,⟨Z1712,Z5970,Z1712,Z1712⟩,⟨Z2634,Z7263,Z2634,Z2634⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z3986 u14 14) u78 78),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1090,(R (R (R Z4874 u14 14) u78 78) u126 126),Z1090,Z1090⟩,⟨(R u117 Z1914 117),Z6238,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2786 117)⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4198,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u57 Z1254 57),(R Z5087 u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2125 121),Z6545,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3013 57)⟩,⟨⟨Z709,(R Z4620 u127 127),Z709,Z709⟩,⟨Z1473,(R Z5698 u120 120),Z1473,Z1473⟩,⟨Z2347,Z6923,Z2347,Z2347⟩,Z3472⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3797,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u91 Z948 91),(R (R Z4794 u14 14) u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1776,Z6038,Z1776,Z1776⟩,⟨Z2680,Z7367,Z2680,Z2680⟩⟩,⟨⟨Z327,(R (R Z4015 u14 14) u78 78),Z327,Z327⟩,⟨Z1127,(R (R (R Z4897 u14 14) u78 78) u127 127),Z1127,Z1127⟩,⟨(R Z1974 u110 110),Z6309,(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z2878⟩,⟨⟨Z532,Z4472,Z532,Z532⟩,⟨Z1310,(R Z5258 u106 106),Z1310,Z1310⟩,⟨Z2196,Z6606,Z2196,Z2196⟩,Z3230⟩,⟨⟨Z725,(R Z4684 u124 124),Z725,Z725⟩,⟨Z1531,(R Z5756 u106 106),Z1531,Z1531⟩,⟨(R u112 Z2428 112),Z6973,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3540⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3854,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u4 Z990 4),(R (R Z4838 u14 14) u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1822 4),Z6092,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2728 53),Z7476,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4044 u14 14) u78 78) u126 126),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1157,Z4932,Z1157,Z1157⟩,⟨Z2010,Z6362,Z2010,Z2010⟩,(R u121 Z2931 121)⟩,⟨⟨(R u68 Z577 68),Z4522,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1375 91),(R Z5299 u120 120),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2235,Z6719,Z2235,Z2235⟩,Z3352⟩,⟨⟨Z748,(R (R Z4734 u14 14) u78 78),Z748,Z748⟩,⟨Z1593,(R (R (R Z5786 u106 106) u124 124) u126 126),Z1593,Z1593⟩,⟨(R u128 (R u112 Z2490 112) 128),Z7079,(R u128 (R u112 Z2490 112) 128),(R u128 (R u112 Z2490 112) 128)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3692,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z817 1),(R (R Z4759 u14 14) u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u96 Z1653 96),(R (R Z5864 u120 120) u126 126),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2585,Z7195,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z206 65),Z3886,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u117 Z1059 117),(R (R (R Z4860 u14 14) u78 78) u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1871,Z6178,Z1871,Z1871⟩,(R u117 Z2752 117)⟩,⟨⟨(R u65 Z424 65),(R Z4118 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1203 u32 32),Z5030,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u112 Z2061 112),Z6486,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u57 Z2952 57)⟩,⟨⟨Z641,(R (R Z4588 u106 106) u127 127),Z641,Z641⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z5564 u126 126),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6906,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3422⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3756,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z903,(R (R Z4779 u14 14) u78 78),Z903,Z903⟩,⟨Z1735,Z5986,Z1735,Z1735⟩,⟨Z2649,Z7290,Z2649,Z2649⟩⟩,⟨⟨Z277,(R (R Z3994 u14 14) u78 78),Z277,Z277⟩,⟨Z1100,(R (R (R Z4879 u14 14) u78 78) u120 120),Z1100,Z1100⟩,⟨Z1925,Z6258,Z1925,Z1925⟩,(R u53 Z2808 53)⟩,⟨⟨Z493,(R Z4242 u124 124),Z493,Z493⟩,⟨(R u121 Z1271 121),Z5139,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z2137 46),Z6561,(R u46 Z2137 46),(R u46 Z2137 46)⟩,Z3072⟩,⟨⟨Z713,(R Z4634 u120 120),Z713,Z713⟩,⟨Z1496,(R Z5708 u106 106),Z1496,Z1496⟩,⟨(R u46 Z2365 46),Z6929,(R u46 Z2365 46),(R u46 Z2365 46)⟩,Z3491⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3803,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u91 Z961 91),(R (R (R Z4798 u14 14) u78 78) u127 127),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1789,Z6046,Z1789,Z1789⟩,⟨Z2689,Z7428,Z2689,Z2689⟩⟩,⟨⟨Z332,(R (R Z4020 u14 14) u78 78),Z332,Z332⟩,⟨Z1132,(R (R (R (R Z4901 u14 14) u78 78) u124 124) u126 126),Z1132,Z1132⟩,⟨Z1978,Z6316,Z1978,Z1978⟩,(R Z2883 u64 64)⟩,⟨⟨Z546,Z4492,Z546,Z546⟩,⟨Z1328,(R Z5269 u106 106),Z1328,Z1328⟩,⟨Z2210,Z6630,Z2210,Z2210⟩,(R Z3234 u64 64)⟩,⟨⟨Z733,(R Z4696 u120 120),Z733,Z733⟩,⟨Z1567,(R Z5762 u106 106),Z1567,Z1567⟩,⟨(R u112 Z2434 112),Z6998,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3861,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u68 Z1006 68),(R (R Z4843 u14 14) u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1831 4),Z6114,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2735 53),Z7509,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4048 u14 14) u78 78) u127 127),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1162,Z4973,Z1162,Z1162⟩,⟨Z2020,Z6390,Z2020,Z2020⟩,(R u121 Z2936 121)⟩,⟨⟨(R u68 Z586 68),(R Z4538 u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1384 91),(R Z5522 u106 106),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2239,Z6749,Z2239,Z2239⟩,Z3359⟩,⟨⟨Z752,(R (R Z4740 u14 14) u78 78),Z752,Z752⟩,⟨(R u128 (R u96 Z1636 96) 128),(R Z5804 u124 124),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R u128 (R u112 Z2500 112) 128),Z7156,(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3719,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z849 65),(R (R (R Z4764 u14 14) u78 78) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1674 1),(R (R (R Z5871 u120 120) u126 126) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2606,Z7200,Z2606,Z2606⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z3975 u14 14) u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u117 Z1067 117),(R (R (R (R Z4865 u14 14) u78 78) u106 106) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1893,Z6202,Z1893,Z1893⟩,(R u53 Z2756 53)⟩,⟨⟨(R u65 Z431 65),Z4134,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1209,Z5042,Z1209,Z1209⟩,⟨(R Z2079 u120 120),Z6502,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u57 Z2956 57)⟩,⟨⟨(R Z647 u78 78),Z4600,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1450,(R Z5661 u126 126),Z1450,Z1450⟩,⟨(R u46 Z2304 46),Z6910,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3428⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3778,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z914,(R (R (R Z4783 u14 14) u78 78) u127 127),Z914,Z914⟩,⟨Z1750,Z5998,Z1750,Z1750⟩,⟨Z2665,Z7298,Z2665,Z2665⟩⟩,⟨⟨Z291,(R (R Z4002 u14 14) u78 78),Z291,Z291⟩,⟨Z1114,(R (R Z4889 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u46 Z1935 46),Z6270,(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u53 Z2818 53)⟩,⟨⟨Z515,(R Z4298 u120 120),Z515,Z515⟩,⟨(R u121 Z1279 121),Z5159,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u46 Z2149 46),Z6578,(R u46 Z2149 46),(R u46 Z2149 46)⟩,Z3076⟩,⟨⟨Z717,(R Z4642 u126 126),Z717,Z717⟩,⟨Z1500,(R (R Z5715 u106 106) u126 126),Z1500,Z1500⟩,⟨Z2414,Z6937,Z2414,Z2414⟩,Z3500⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3827,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u4 Z976 4),(R (R Z4817 u14 14) u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1803,Z6061,Z1803,Z1803⟩,⟨(R (R Z2714 u120 120) u124 124),Z7450,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4034 u14 14) u78 78) u120 120),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1146,(R Z4911 u106 106),Z1146,Z1146⟩,⟨Z1986,Z6326,Z1986,Z1986⟩,(R u57 Z2920 57)⟩,⟨⟨(R u4 Z555 4),(R Z4504 u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1336,Z5277,Z1336,Z1336⟩,⟨Z2217,Z6654,Z2217,Z2217⟩,Z3319⟩,⟨⟨Z737,(R (R Z4713 u120 120) u126 126),Z737,Z737⟩,⟨(R u96 (R u91 Z1580 91) 96),(R Z5774 u106 106),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2442,Z7007,Z2442,Z2442⟩,Z3585⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3873,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u68 Z1013 68),(R (R (R Z4847 u14 14) u78 78) u126 126),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1837 4),Z6129,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2739 117),Z7657,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4080,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1176,(R Z4992 u106 106),Z1176,Z1176⟩,⟨Z2026,Z6418,Z2026,Z2026⟩,(R u121 Z2940 121)⟩,⟨⟨(R u68 Z592 68),(R Z4552 u127 127),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1390 91),Z5536,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2244,Z6781,Z2244,Z2244⟩,Z3382⟩,⟨⟨Z756,(R (R Z4745 u14 14) u78 78),Z756,Z756⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R Z5813 u120 120) u127 127),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7177,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3651,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R (R Z781 u14 14) u32 32) u48 48),(R (R (R Z4750 u14 14) u78 78) u127 127),(R (R (R Z781 u14 14) u32 32) u48 48),(R (R (R Z781 u14 14) u32 32) u48 48)⟩,⟨(R u96 Z1646 96),(R (R Z5834 u120 120) u127 127),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7183,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z175,Z3879,Z175,Z175⟩,⟨(R u53 Z1032 53),(R (R Z4853 u14 14) u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1854 68),Z6146,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2744 117),Z7840,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4092,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1181,(R Z5012 u106 106),Z1181,Z1181⟩,⟨Z2033,Z6453,Z2033,Z2033⟩,(R u121 Z2945 121)⟩,⟨⟨(R Z621 u14 14),(R (R Z4574 u106 106) u120 120),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1409,(R (R Z5547 u106 106) u120 120),Z1409,Z1409⟩,⟨Z2256,Z6884,Z2256,Z2256⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3732,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z885,(R (R Z4770 u14 14) u78 78),Z885,Z885⟩,⟨(R u65 Z1700 65),Z5958,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2611,Z7254,Z2611,Z2611⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z3982 u14 14) u78 78),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1078,(R (R Z4871 u14 14) u78 78),Z1078,Z1078⟩,⟨(R u117 Z1909 117),Z6226,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u53 Z2761 53)⟩,⟨⟨(R Z462 u14 14),(R Z4174 u120 120),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1231 u120 120),(R (R Z5052 u120 120) u126 126),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u57 Z2097 57),Z6537,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u57 Z3002 57)⟩,⟨⟨Z706,(R Z4610 u124 124),Z706,Z706⟩,⟨Z1470,(R Z5678 u126 126),Z1470,Z1470⟩,⟨(R Z2344 u110 110),Z6917,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3469⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3787,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z941 u27 27),(R (R Z4790 u14 14) u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1764 u106 106),Z6022,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2671,Z7305,Z2671,Z2671⟩⟩,⟨⟨Z317,(R (R (R Z4012 u14 14) u78 78) u106 106),Z317,Z317⟩,⟨Z1124,(R (R (R Z4894 u14 14) u78 78) u120 120),Z1124,Z1124⟩,⟨(R Z1971 u110 110),Z6298,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u117 Z2844 117)⟩,⟨⟨(R u91 Z525 91),(R Z4405 u120 120),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1300,Z5229,Z1300,Z1300⟩,⟨Z2190,Z6592,Z2190,Z2190⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z722,Z4676,Z722,Z722⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z5748 u120 120) u126 126),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2419,Z6943,Z2419,Z2419⟩,Z3531⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3835,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u4 Z986 4),(R (R (R Z4823 u14 14) u78 78) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1815,Z6078,Z1815,Z1815⟩,⟨(R u53 Z2721 53),Z7468,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4041 u14 14) u78 78) u126 126),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1154,Z4928,Z1154,Z1154⟩,⟨Z2003,Z6350,Z2003,Z2003⟩,(R u57 Z2928 57)⟩,⟨⟨(R u4 Z564 4),(R Z4514 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1370 91),(R Z5288 u120 120),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2224,Z6702,Z2224,Z2224⟩,Z3337⟩,⟨⟨Z745,(R (R Z4726 u124 124) u127 127),Z745,Z745⟩,⟨(R u96 Z1587 96),(R (R Z5781 u106 106) u126 126),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R u112 Z2487 112),Z7050,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3686,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u96 Z790 96),(R (R Z4756 u14 14) u78 78),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5858 u120 120) u126 126),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2580,Z7192,Z2580,Z2580⟩⟩,⟨⟨(R u1 Z192 1),Z3883,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u117 Z1053 117),(R (R (R Z4857 u14 14) u78 78) u126 126),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1862 68),Z6162,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2749 117)⟩,⟨⟨(R u65 Z418 65),(R Z4113 u126 126),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1192,Z5023,Z1192,Z1192⟩,⟨(R Z2055 u48 48),Z6470,(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R u57 Z2949 57)⟩,⟨⟨Z638,(R (R Z4583 u106 106) u126 126),Z638,Z638⟩,⟨(R (R Z1419 u27 27) u32 32),Z5553,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R Z2268 u48 48),Z6901,(R Z2268 u48 48),(R Z2268 u48 48)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3738,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z897,(R (R Z4775 u14 14) u78 78),Z897,Z897⟩,⟨Z1726,Z5974,Z1726,Z1726⟩,⟨Z2635,Z7269,Z2635,Z2635⟩⟩,⟨⟨Z264,(R (R Z3987 u14 14) u78 78),Z264,Z264⟩,⟨Z1093,(R (R (R Z4875 u14 14) u78 78) u127 127),Z1093,Z1093⟩,⟨(R u117 Z1917 117),Z6242,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u117 Z2789 117)⟩,⟨⟨(R Z490 u106 106),(R Z4214 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5105 u106 106),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u121 Z2126 121),Z6546,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z3039 121)⟩,⟨⟨Z710,Z4626,Z710,Z710⟩,⟨Z1476,(R Z5699 u124 124),Z1476,Z1476⟩,⟨(R u46 Z2353 46),Z6925,(R u46 Z2353 46),(R u46 Z2353 46)⟩,Z3475⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3799,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u91 Z954 91),(R (R (R Z4795 u14 14) u78 78) u120 120),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1782,Z6040,Z1782,Z1782⟩,⟨Z2681,Z7408,Z2681,Z2681⟩⟩,⟨⟨Z328,(R (R Z4016 u14 14) u78 78),Z328,Z328⟩,⟨Z1128,(R (R (R (R Z4898 u14 14) u78 78) u120 120) u124 124),Z1128,Z1128⟩,⟨(R Z1975 u110 110),Z6310,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R Z2880 u64 64)⟩,⟨⟨(R u91 Z535 91),Z4478,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1313,Z5260,Z1313,Z1313⟩,⟨Z2198,Z6610,Z2198,Z2198⟩,Z3231⟩,⟨⟨Z729,(R Z4690 u127 127),Z729,Z729⟩,⟨(R u96 Z1537 96),(R (R Z5757 u106 106) u120 120),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u112 Z2429 112),Z6976,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3547⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3858,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u68 Z999 68),(R (R (R Z4839 u14 14) u78 78) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1825 4),Z6094,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2729 53),Z7477,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4045 u14 14) u78 78) u127 127),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1158,(R Z4935 u126 126),Z1158,Z1158⟩,⟨Z2012,Z6370,Z2012,Z2012⟩,(R u121 Z2932 121)⟩,⟨⟨(R u68 Z580 68),Z4524,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1376 91),(R (R Z5308 u120 120) u126 126),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2236,Z6728,Z2236,Z2236⟩,Z3353⟩,⟨⟨Z749,(R (R Z4735 u14 14) u78 78),Z749,Z749⟩,⟨(R u91 Z1596 91),(R Z5792 u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u128 (R u112 Z2497 112) 128),Z7093,(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3696,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z823 1),(R (R Z4760 u14 14) u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1663 1),(R (R Z5866 u124 124) u126 126),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2599,Z7196,Z2599,Z2599⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z3894 u14 14) u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u117 Z1062 117),(R (R (R Z4862 u14 14) u78 78) u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1874 53),Z6182,(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z2753⟩,⟨⟨(R u65 Z427 65),(R Z4120 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1205,Z5031,Z1205,Z1205⟩,⟨(R u112 Z2065 112),Z6493,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u57 Z2953 57)⟩,⟨⟨Z644,Z4590,Z644,Z644⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5572,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2295,Z6907,Z2295,Z2295⟩,Z3424⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3763,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z908,(R (R (R Z4780 u14 14) u78 78) u120 120),Z908,Z908⟩,⟨Z1736,Z5989,Z1736,Z1736⟩,⟨Z2660,Z7295,Z2660,Z2660⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z3995 u14 14) u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1101,(R (R (R Z4880 u14 14) u78 78) u124 124),Z1101,Z1101⟩,⟨(R u46 Z1926 46),Z6260,(R u46 Z1926 46),(R u46 Z1926 46)⟩,(R u53 Z2809 53)⟩,⟨⟨Z500,Z4258,Z500,Z500⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5142,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2138,Z6562,Z2138,Z2138⟩,(R Z3073 u64 64)⟩,⟨⟨Z714,(R Z4636 u120 120),Z714,Z714⟩,⟨Z1497,(R Z5709 u106 106),Z1497,Z1497⟩,⟨Z2401,Z6934,Z2401,Z2401⟩,Z3493⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3806,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z966,(R (R Z4814 u14 14) u78 78),Z966,Z966⟩,⟨Z1791,Z6050,Z1791,Z1791⟩,⟨Z2690,Z7431,Z2690,Z2690⟩⟩,⟨⟨Z333,(R (R Z4025 u14 14) u78 78),Z333,Z333⟩,⟨Z1134,(R (R (R (R Z4902 u14 14) u78 78) u124 124) u127 127),Z1134,Z1134⟩,⟨Z1981,Z6318,Z1981,Z1981⟩,(R u57 Z2914 57)⟩,⟨⟨(R u4 Z548 4),Z4496,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1329,(R (R Z5273 u106 106) u120 120),Z1329,Z1329⟩,⟨Z2212,Z6634,Z2212,Z2212⟩,(R Z3235 u64 64)⟩,⟨⟨Z734,(R Z4698 u124 124),Z734,Z734⟩,⟨Z1568,(R Z5763 u106 106),Z1568,Z1568⟩,⟨(R u112 Z2436 112),Z7003,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3581⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3862,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u68 Z1008 68),(R (R Z4844 u14 14) u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1833 4),Z6118,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2736 53),Z7536,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4054,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1163,(R Z4975 u120 120),Z1163,Z1163⟩,⟨Z2021,Z6394,Z2021,Z2021⟩,(R u121 Z2937 121)⟩,⟨⟨(R u68 Z587 68),(R Z4542 u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1387 91),(R Z5528 u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2240,Z6761,Z2240,Z2240⟩,Z3373⟩,⟨⟨Z753,(R (R (R Z4741 u14 14) u78 78) u106 106),Z753,Z753⟩,⟨(R u96 Z1637 96),(R Z5807 u120 120),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u112 (R Z2502 u110 110) 112),Z7164,(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3725,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z859,(R (R (R Z4765 u14 14) u78 78) u124 124),Z859,Z859⟩,⟨(R u65 Z1689 65),Z5907,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2607,Z7229,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z3976 u14 14) u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u117 Z1069 117),(R (R (R (R Z4866 u14 14) u78 78) u106 106) u126 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1900 117),Z6206,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u53 Z2757 53)⟩,⟨⟨Z436,Z4146,Z436,Z436⟩,⟨(R u96 Z1210 96),(R Z5044 u124 124),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2083,Z6514,Z2083,Z2083⟩,(R u121 Z2981 121)⟩,⟨⟨(R Z648 u78 78),Z4602,(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1452,(R Z5663 u106 106),Z1452,Z1452⟩,⟨Z2310,Z6911,Z2310,Z2310⟩,Z3430⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3780,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z915,(R (R Z4785 u14 14) u78 78),Z915,Z915⟩,⟨(R Z1760 u106 106),Z6002,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2666,Z7300,Z2666,Z2666⟩⟩,⟨⟨Z301,(R (R Z4003 u14 14) u78 78),Z301,Z301⟩,⟨Z1115,(R (R (R Z4890 u14 14) u78 78) u120 120),Z1115,Z1115⟩,⟨Z1937,Z6282,Z1937,Z1937⟩,(R u53 Z2819 53)⟩,⟨⟨(R Z517 u27 27),(R Z4302 u124 124),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u121 Z1280 121),(R Z5168 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2151,Z6580,Z2151,Z2151⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z718,(R Z4644 u126 126),Z718,Z718⟩,⟨Z1505,(R Z5723 u126 126),Z1505,Z1505⟩,⟨Z2415,Z6938,Z2415,Z2415⟩,Z3501⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3828,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u4 Z978 4),(R (R Z4818 u14 14) u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1805,Z6062,Z1805,Z1805⟩,⟨(R Z2715 u120 120),Z7455,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4036 u14 14) u78 78) u120 120),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1150,Z4912,Z1150,Z1150⟩,⟨Z1995,Z6330,Z1995,Z1995⟩,(R u57 Z2921 57)⟩,⟨⟨(R u4 Z557 4),(R Z4506 u126 126),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1337,Z5279,Z1337,Z1337⟩,⟨Z2219,Z6662,Z2219,Z2219⟩,Z3323⟩,⟨⟨Z739,(R (R Z4714 u120 120) u126 126),Z739,Z739⟩,⟨(R u96 Z1581 96),(R (R Z5776 u106 106) u124 124),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2445,Z7013,Z2445,Z2445⟩,Z3586⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3874,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u68 Z1015 68),(R (R (R Z4848 u14 14) u78 78) u127 127),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1838 4),Z6130,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2740 117),Z7702,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4082 u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1177,Z4993,Z1177,Z1177⟩,⟨Z2027,Z6426,Z2027,Z2027⟩,(R u121 Z2941 121)⟩,⟨⟨Z599,(R Z4554 u106 106),Z599,Z599⟩,⟨(R u91 Z1391 91),(R Z5538 u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2245,Z6790,Z2245,Z2245⟩,Z3384⟩,⟨⟨Z757,(R (R Z4746 u14 14) u78 78),Z757,Z757⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5823,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7178,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3661,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R Z782 u14 14) u32 32) u48 48),(R (R Z4751 u14 14) u78 78),(R (R (R Z782 u14 14) u32 32) u48 48),(R (R (R Z782 u14 14) u32 32) u48 48)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z5854 u124 124),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7185,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u1 Z176 1),Z3880,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u53 Z1036 53),(R (R Z4854 u14 14) u78 78),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u68 Z1857 68),Z6150,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2745 117)⟩,⟨⟨(R u1 Z398 1),Z4100,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1182,(R Z5013 u106 106),Z1182,Z1182⟩,⟨Z2036,Z6458,Z2036,Z2036⟩,Z2946⟩,⟨⟨(R Z622 u14 14),(R (R Z4578 u106 106) u124 124),(R Z622 u14 14),(R Z622 u14 14)⟩,⟨Z1410,(R (R Z5549 u106 106) u126 126),Z1410,Z1410⟩,⟨Z2258,Z6885,Z2258,Z2258⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z887,(R (R Z4772 u14 14) u78 78),Z887,Z887⟩,⟨(R u65 Z1703 65),Z5962,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,Z7259,Z2613,Z2613⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z3984 u14 14) u78 78),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1087,(R (R (R Z4872 u14 14) u78 78) u120 120),Z1087,Z1087⟩,⟨(R u117 Z1911 117),Z6234,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u53 Z2762 53)⟩,⟨⟨(R Z466 u14 14),(R Z4178 u124 124),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1235,(R (R Z5053 u120 120) u127 127),Z1235,Z1235⟩,⟨(R u121 Z2121 121),Z6538,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z3010 57)⟩,⟨⟨Z707,(R Z4614 u126 126),Z707,Z707⟩,⟨Z1471,Z5681,Z1471,Z1471⟩,⟨(R Z2345 u110 110),Z6920,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3470⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3789,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z942 u27 27),(R (R Z4791 u14 14) u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1765,Z6030,Z1765,Z1765⟩,⟨Z2677,Z7340,Z2677,Z2677⟩⟩,⟨⟨Z321,(R (R Z4013 u14 14) u78 78),Z321,Z321⟩,⟨Z1125,(R (R (R Z4895 u14 14) u78 78) u124 124),Z1125,Z1125⟩,⟨(R Z1972 u110 110),Z6302,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u117 Z2845 117)⟩,⟨⟨(R u91 Z529 91),(R Z4406 u120 120),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1302,Z5252,Z1302,Z1302⟩,⟨Z2191,Z6594,Z2191,Z2191⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z723,(R Z4677 u120 120),Z723,Z723⟩,⟨(R u96 Z1527 96),(R Z5753 u106 106),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2420,Z6944,Z2420,Z2420⟩,Z3534⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3837,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u4 Z987 4),(R (R (R Z4824 u14 14) u78 78) u126 126),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1817,Z6082,Z1817,Z1817⟩,⟨(R u53 Z2725 53),Z7469,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4042 u14 14) u78 78) u126 126),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1155,Z4929,Z1155,Z1155⟩,⟨Z2007,Z6358,Z2007,Z2007⟩,(R u57 Z2929 57)⟩,⟨⟨(R u4 Z566 4),Z4518,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1372 91),(R Z5290 u126 126),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2228,Z6714,Z2228,Z2228⟩,Z3341⟩,⟨⟨Z746,(R (R Z4730 u126 126) u127 127),Z746,Z746⟩,⟨(R u91 Z1590 91),(R (R (R Z5783 u106 106) u120 120) u124 124),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u128 (R u112 Z2488 112) 128),Z7053,(R u128 (R u112 Z2488 112) 128),(R u128 (R u112 Z2488 112) 128)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3689,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u112 (R u96 Z794 96) 112),(R (R Z4757 u14 14) u78 78),(R u112 (R u96 Z794 96) 112),(R u112 (R u96 Z794 96) 112)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z5860 u124 124) u126 126),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2581,Z7193,Z2581,Z2581⟩⟩,⟨⟨(R u1 Z193 1),Z3884,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u117 Z1056 117),(R (R (R Z4858 u14 14) u78 78) u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1863 68),Z6170,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2750 117)⟩,⟨⟨(R u65 Z421 65),(R Z4114 u126 126),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1195,(R Z5025 u120 120),Z1195,Z1195⟩,⟨(R Z2056 u48 48),Z6474,(R Z2056 u48 48),(R Z2056 u48 48)⟩,(R u57 Z2950 57)⟩,⟨⟨Z639,(R (R Z4584 u106 106) u126 126),Z639,Z639⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z5557 u126 126),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R u112 Z2273 112),Z6902,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3418⟩⟩,⟨⟨⟨Z35,Z3739,Z35,Z35⟩,⟨Z899,(R (R Z4776 u14 14) u78 78),Z899,Z899⟩,⟨Z1729,Z5978,Z1729,Z1729⟩,⟨Z2639,Z7270,Z2639,Z2639⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z3988 u14 14) u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1098,(R (R Z4877 u14 14) u78 78),Z1098,Z1098⟩,⟨Z1919,Z6246,Z1919,Z1919⟩,Z2806⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4218,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u121 Z1268 121),(R Z5114 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2128 121),Z6549,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z711,Z4628,Z711,Z711⟩,⟨Z1479,(R (R Z5702 u120 120) u124 124),Z1479,Z1479⟩,⟨(R u46 Z2354 46),Z6926,(R u46 Z2354 46),(R u46 Z2354 46)⟩,Z3488⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3800,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z956,(R (R (R Z4796 u14 14) u78 78) u124 124),Z956,Z956⟩,⟨Z1787,Z6042,Z1787,Z1787⟩,⟨Z2683,Z7409,Z2683,Z2683⟩⟩,⟨⟨Z329,(R (R Z4017 u14 14) u78 78),Z329,Z329⟩,⟨Z1129,(R (R (R (R Z4899 u14 14) u78 78) u120 120) u126 126),Z1129,Z1129⟩,⟨(R Z1976 u110 110),Z6313,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R Z2881 u64 64)⟩,⟨⟨(R u91 Z538 91),Z4480,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1316,Z5262,Z1316,Z1316⟩,⟨Z2200,Z6618,Z2200,Z2200⟩,(R Z3232 u64 64)⟩,⟨⟨Z731,(R Z4692 u127 127),Z731,Z731⟩,⟨(R (R Z1551 u78 78) u126 126),(R (R Z5758 u106 106) u124 124),(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨(R u112 Z2431 112),Z6979,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3548⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3859,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u68 Z1002 68),(R (R Z4840 u14 14) u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1827 4),Z6102,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2731 53),Z7480,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4046 u14 14) u78 78) u127 127),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1160,Z4946,Z1160,Z1160⟩,⟨Z2014,Z6374,Z2014,Z2014⟩,(R u121 Z2933 121)⟩,⟨⟨(R u68 Z581 68),Z4530,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1377 91),(R (R Z5379 u106 106) u124 124),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2237,Z6745,Z2237,Z2237⟩,Z3355⟩,⟨⟨Z750,(R (R Z4737 u14 14) u78 78),Z750,Z750⟩,⟨(R u96 Z1634 96),(R Z5794 u126 126),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u112 Z2498 112),Z7115,(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3710,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),(R (R Z4762 u14 14) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1666 1),(R (R Z5867 u124 124) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2601,Z7197,Z2601,Z2601⟩⟩,⟨⟨(R u65 Z212 65),Z3907,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u117 Z1064 117),(R (R (R Z4863 u14 14) u78 78) u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1879 53),Z6186,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u53 Z2754 53)⟩,⟨⟨(R u65 Z428 65),Z4122,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1207 u32 32),(R Z5032 u120 120),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u112 Z2067 112),Z6494,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u57 Z2954 57)⟩,⟨⟨Z645,Z4592,Z645,Z645⟩,⟨Z1447,(R (R Z5582 u120 120) u126 126),Z1447,Z1447⟩,⟨(R u46 Z2297 46),Z6908,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3425⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3775,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z911,(R (R (R Z4781 u14 14) u78 78) u124 124),Z911,Z911⟩,⟨Z1738,Z5990,Z1738,Z1738⟩,⟨Z2661,Z7296,Z2661,Z2661⟩⟩,⟨⟨Z281,(R (R Z3996 u14 14) u78 78),Z281,Z281⟩,⟨Z1103,(R (R (R Z4881 u14 14) u78 78) u126 126),Z1103,Z1103⟩,⟨Z1928,Z6262,Z1928,Z1928⟩,(R u53 Z2810 53)⟩,⟨⟨Z506,(R Z4274 u106 106),Z506,Z506⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5153 u106 106) u120 120),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u46 Z2141 46),Z6570,(R u46 Z2141 46),(R u46 Z2141 46)⟩,(R Z3074 u64 64)⟩,⟨⟨Z715,(R Z4638 u124 124),Z715,Z715⟩,⟨Z1498,(R Z5712 u106 106),Z1498,Z1498⟩,⟨Z2412,Z6935,Z2412,Z2412⟩,Z3495⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3823,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z970,(R (R Z4815 u14 14) u78 78),Z970,Z970⟩,⟨Z1796,Z6054,Z1796,Z1796⟩,⟨Z2695,Z7439,Z2695,Z2695⟩⟩,⟨⟨Z334,(R (R Z4027 u14 14) u78 78),Z334,Z334⟩,⟨Z1135,(R (R (R (R Z4903 u14 14) u78 78) u126 126) u127 127),Z1135,Z1135⟩,⟨Z1982,Z6322,Z1982,Z1982⟩,(R u57 Z2916 57)⟩,⟨⟨(R u4 Z551 4),(R Z4498 u120 120),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1330,(R (R Z5275 u106 106) u126 126),Z1330,Z1330⟩,⟨Z2213,Z6642,Z2213,Z2213⟩,Z3237⟩,⟨⟨Z735,(R Z4700 u124 124),Z735,Z735⟩,⟨Z1569,(R (R Z5764 u106 106) u120 120),Z1569,Z1569⟩,⟨Z2438,Z7004,Z2438,Z2438⟩,Z3582⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3866,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u68 Z1010 68),(R (R (R Z4845 u14 14) u78 78) u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1834 4),Z6122,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2737 117),Z7550,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4074,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1167,(R Z4977 u126 126),Z1167,Z1167⟩,⟨Z2024,Z6402,Z2024,Z2024⟩,(R u121 Z2938 121)⟩,⟨⟨(R u68 Z589 68),(R Z4546 u126 126),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1388 91),(R Z5530 u126 126),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2241,Z6764,Z2241,Z2241⟩,Z3375⟩,⟨⟨Z754,(R (R Z4742 u14 14) u78 78),Z754,Z754⟩,⟨(R u96 Z1638 96),(R Z5809 u126 126),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2507,Z7173,Z2507,Z2507⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3726,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z864,(R (R (R Z4766 u14 14) u78 78) u126 126),Z864,Z864⟩,⟨(R u65 Z1692 65),Z5914,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2608,Z7235,Z2608,Z2608⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z3977 u14 14) u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1070,(R (R (R (R Z4867 u14 14) u78 78) u106 106) u127 127),Z1070,Z1070⟩,⟨(R u117 Z1903 117),Z6210,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u53 Z2758 53)⟩,⟨⟨Z440,(R Z4150 u106 106),Z440,Z440⟩,⟨(R u96 Z1213 96),(R Z5045 u126 126),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u57 Z2086 57),Z6526,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,⟨⟨(R Z649 u78 78),(R Z4606 u120 120),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1459,(R (R Z5670 u106 106) u126 126),Z1459,Z1459⟩,⟨Z2321,Z6912,Z2321,Z2321⟩,Z3441⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3783,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z917,(R (R Z4787 u14 14) u78 78),Z917,Z917⟩,⟨Z1761,Z6006,Z1761,Z1761⟩,⟨Z2667,Z7301,Z2667,Z2667⟩⟩,⟨⟨Z302,(R (R Z4006 u14 14) u78 78),Z302,Z302⟩,⟨Z1116,(R (R (R Z4891 u14 14) u78 78) u124 124),Z1116,Z1116⟩,⟨(R u46 Z1939 46),Z6284,(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R u53 Z2820 53)⟩,⟨⟨(R Z518 u27 27),(R Z4382 u106 106),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1288,Z5224,Z1288,Z1288⟩,⟨(R u46 Z2154 46),Z6581,(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z719,(R Z4646 u127 127),Z719,Z719⟩,⟨Z1507,(R Z5728 u120 120),Z1507,Z1507⟩,⟨Z2416,Z6939,Z2416,Z2416⟩,Z3503⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3829,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u4 Z980 4),(R (R Z4820 u14 14) u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1808,Z6066,Z1808,Z1808⟩,⟨(R Z2716 u124 124),Z7458,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4037 u14 14) u78 78) u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1151,Z4915,Z1151,Z1151⟩,⟨Z1998,Z6338,Z1998,Z1998⟩,(R u57 Z2922 57)⟩,⟨⟨(R u4 Z560 4),(R Z4508 u126 126),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1338,(R Z5283 u126 126),Z1338,Z1338⟩,⟨Z2220,Z6666,Z2220,Z2220⟩,Z3325⟩,⟨⟨Z740,(R (R Z4715 u120 120) u126 126),Z740,Z740⟩,⟨(R u96 Z1582 96),(R (R Z5777 u106 106) u126 126),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R Z2453 u127 127),Z7028,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3587⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3875,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u68 Z1016 68),(R (R (R Z4849 u14 14) u78 78) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1848 68),Z6133,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2741 117),Z7794,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4086,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1178,(R Z4999 u124 124),Z1178,Z1178⟩,⟨Z2028,Z6430,Z2028,Z2028⟩,(R u121 Z2942 121)⟩,⟨⟨Z613,(R Z4556 u106 106),Z613,Z613⟩,⟨(R u91 Z1392 91),(R Z5540 u126 126),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2246,Z6803,Z2246,Z2246⟩,Z3385⟩,⟨⟨Z758,(R (R (R Z4747 u14 14) u78 78) u120 120),Z758,Z758⟩,⟨(R u96 Z1643 96),(R Z5828 u120 120),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7179,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3683,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z783 u32 32) u48 48),(R (R Z4752 u14 14) u78 78),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5855 u126 126),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2560,Z7190,Z2560,Z2560⟩⟩,⟨⟨(R u1 Z180 1),Z3881,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u53 Z1038 53),(R (R (R Z4855 u14 14) u78 78) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1859 68),Z6157,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2747 117)⟩,⟨⟨(R u1 Z401 1),(R Z4108 u120 120),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1186,(R Z5016 u106 106),Z1186,Z1186⟩,⟨Z2040,Z6462,Z2040,Z2040⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z623 u14 14),(R (R Z4581 u106 106) u126 126),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z5550 u106 106) u127 127),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R Z2264 u48 48),Z6886,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z888,(R (R Z4773 u14 14) u78 78),Z888,Z888⟩,⟨Z1706,Z5966,Z1706,Z1706⟩,⟨Z2623,Z7262,Z2623,Z2623⟩⟩,⟨⟨Z251,(R (R Z3985 u14 14) u78 78),Z251,Z251⟩,⟨Z1088,(R (R (R Z4873 u14 14) u78 78) u124 124),Z1088,Z1088⟩,⟨(R u117 Z1913 117),Z6236,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u117 Z2785 117)⟩,⟨⟨(R Z487 u78 78),Z4190,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u57 Z1242 57),Z5067,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2123 121),Z6541,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3011 57)⟩,⟨⟨Z708,(R Z4618 u127 127),Z708,Z708⟩,⟨Z1472,(R Z5683 u120 120),Z1472,Z1472⟩,⟨(R Z2346 u110 110),Z6921,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3471⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3794,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z943 u27 27),(R (R Z4793 u14 14) u78 78),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1773,Z6034,Z1773,Z1773⟩,⟨Z2678,Z7359,Z2678,Z2678⟩⟩,⟨⟨Z322,(R (R Z4014 u14 14) u78 78),Z322,Z322⟩,⟨Z1126,(R (R (R Z4896 u14 14) u78 78) u126 126),Z1126,Z1126⟩,⟨Z1973,Z6306,Z1973,Z1973⟩,(R u117 Z2848 117)⟩,⟨⟨(R u91 Z531 91),Z4470,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1305,(R Z5256 u126 126),Z1305,Z1305⟩,⟨Z2194,Z6602,Z2194,Z2194⟩,(R Z3180 u64 64)⟩,⟨⟨Z724,(R Z4680 u120 120),Z724,Z724⟩,⟨(R u96 Z1528 96),(R Z5755 u106 106),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2421,Z6956,Z2421,Z2421⟩,Z3536⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3839,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u4 Z989 4),(R (R (R Z4825 u14 14) u78 78) u127 127),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1818,Z6090,Z1818,Z1818⟩,⟨(R u53 Z2726 53),Z7474,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R Z4043 u14 14) u78 78) u126 126),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1156,Z4931,Z1156,Z1156⟩,⟨Z2008,Z6361,Z2008,Z2008⟩,(R u121 Z2930 121)⟩,⟨⟨(R u68 Z574 68),Z4520,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1373 91),Z5298,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2230,Z6716,Z2230,Z2230⟩,Z3351⟩,⟨⟨Z747,(R (R Z4733 u14 14) u78 78),Z747,Z747⟩,⟨(R u91 Z1591 91),(R (R (R Z5784 u106 106) u120 120) u126 126),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u112 Z2489 112),Z7065,(R u112 Z2489 112),(R u112 Z2489 112)⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3691,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z814 1),(R (R (R Z4758 u14 14) u78 78) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5861 u124 124) u127 127),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2582,Z7194,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z202 65),Z3885,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u117 Z1058 117),(R (R (R Z4859 u14 14) u78 78) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1864 68),Z6174,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2751 117)⟩,⟨⟨(R u65 Z422 65),(R Z4115 u126 126),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1198,(R Z5027 u126 126),Z1198,Z1198⟩,⟨(R u112 Z2058 112),Z6482,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u57 Z2951 57)⟩,⟨⟨Z640,(R (R Z4586 u106 106) u127 127),Z640,Z640⟩,⟨(R u91 Z1422 91),(R Z5562 u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u112 Z2275 112),Z6905,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3420⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3741,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z901,(R (R Z4778 u14 14) u78 78),Z901,Z901⟩,⟨Z1734,Z5982,Z1734,Z1734⟩,⟨Z2646,Z7284,Z2646,Z2646⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z3993 u14 14) u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1099,(R (R Z4878 u14 14) u78 78),Z1099,Z1099⟩,⟨Z1924,Z6253,Z1924,Z1924⟩,(R u53 Z2807 53)⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4230,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u121 Z1270 121),Z5129,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2131 u106 106),Z6557,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z712,Z4630,Z712,Z712⟩,⟨Z1495,(R (R Z5703 u120 120) u126 126),Z1495,Z1495⟩,⟨(R u46 Z2356 46),Z6927,(R u46 Z2356 46),(R u46 Z2356 46)⟩,Z3489⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3801,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u91 Z958 91),(R (R (R Z4797 u14 14) u78 78) u126 126),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1788,Z6044,Z1788,Z1788⟩,⟨Z2684,Z7425,Z2684,Z2684⟩⟩,⟨⟨Z330,(R (R Z4019 u14 14) u78 78),Z330,Z330⟩,⟨Z1130,(R (R (R (R Z4900 u14 14) u78 78) u120 120) u127 127),Z1130,Z1130⟩,⟨Z1977,Z6314,Z1977,Z1977⟩,Z2882⟩,⟨⟨Z541,Z4482,Z541,Z541⟩,⟨Z1322,(R Z5268 u106 106),Z1322,Z1322⟩,⟨Z2207,Z6622,Z2207,Z2207⟩,(R Z3233 u64 64)⟩,⟨⟨Z732,(R Z4694 u120 120),Z732,Z732⟩,⟨Z1553,(R (R Z5759 u106 106) u126 126),Z1553,Z1553⟩,⟨(R u112 Z2432 112),Z6989,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3550⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3860,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u68 Z1004 68),(R (R Z4841 u14 14) u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1828 4),Z6110,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2732 53),Z7486,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4047 u14 14) u78 78) u127 127),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1161,(R Z4969 u106 106),Z1161,Z1161⟩,⟨Z2016,Z6378,Z2016,Z2016⟩,(R u121 Z2934 121)⟩,⟨⟨(R u68 Z583 68),Z4534,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1381 91),(R (R Z5381 u106 106) u127 127),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2238,Z6748,Z2238,Z2238⟩,Z3357⟩,⟨⟨Z751,(R (R Z4739 u14 14) u78 78),Z751,Z751⟩,⟨(R u96 Z1635 96),Z5802,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u128 (R u112 Z2499 112) 128),Z7142,(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3716,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z845 65),(R (R Z4763 u14 14) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1672 1),(R (R (R Z5869 u120 120) u124 124) u126 126),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2602,Z7199,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z3973 u14 14) u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u117 Z1065 117),(R (R (R (R Z4864 u14 14) u78 78) u106 106) u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1885 53),Z6193,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u53 Z2755 53)⟩,⟨⟨(R u65 Z430 65),Z4126,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1208 u32 32),(R Z5034 u126 126),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u112 Z2071 112),Z6500,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u57 Z2955 57)⟩,⟨⟨(R Z646 u78 78),Z4598,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1448,(R Z5660 u124 124),Z1448,Z1448⟩,⟨(R u46 Z2299 46),Z6909,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3427⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3776,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z913,(R (R (R Z4782 u14 14) u78 78) u126 126),Z913,Z913⟩,⟨Z1744,Z5994,Z1744,Z1744⟩,⟨Z2663,Z7297,Z2663,Z2663⟩⟩,⟨⟨Z289,(R (R Z4001 u14 14) u78 78),Z289,Z289⟩,⟨Z1113,(R (R (R Z4882 u14 14) u78 78) u127 127),Z1113,Z1113⟩,⟨(R u46 Z1929 46),Z6266,(R u46 Z1929 46),(R u46 Z1929 46)⟩,(R u53 Z2817 53)⟩,⟨⟨(R Z514 u27 27),Z4282,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5155 u106 106) u126 126),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u46 Z2147 46),Z6577,(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R Z3075 u64 64)⟩,⟨⟨Z716,(R Z4640 u124 124),Z716,Z716⟩,⟨Z1499,(R (R Z5713 u106 106) u120 120),Z1499,Z1499⟩,⟨Z2413,Z6936,Z2413,Z2413⟩,Z3498⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3826,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u4 Z973 4),(R (R (R Z4816 u14 14) u78 78) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1802,Z6058,Z1802,Z1802⟩,⟨(R (R Z2713 u120 120) u124 124),Z7441,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4029 u14 14) u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1137,Z4910,Z1137,Z1137⟩,⟨Z1984,Z6325,Z1984,Z1984⟩,(R u57 Z2918 57)⟩,⟨⟨(R u4 Z554 4),(R Z4502 u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1335,(R (R Z5276 u106 106) u127 127),Z1335,Z1335⟩,⟨Z2215,Z6646,Z2215,Z2215⟩,Z3317⟩,⟨⟨Z736,(R Z4706 u127 127),Z736,Z736⟩,⟨Z1573,(R (R Z5766 u106 106) u126 126),Z1573,Z1573⟩,⟨Z2440,Z7006,Z2440,Z2440⟩,Z3583⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3868,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u68 Z1012 68),(R (R (R Z4846 u14 14) u78 78) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1836 4),Z6126,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2738 117),Z7640,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4078,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1172,Z4991,Z1172,Z1172⟩,⟨Z2025,Z6409,Z2025,Z2025⟩,(R u121 Z2939 121)⟩,⟨⟨(R u68 Z590 68),(R Z4550 u127 127),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1389 91),(R Z5532 u106 106),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2242,Z6776,Z2242,Z2242⟩,Z3380⟩,⟨⟨Z755,(R (R Z4743 u14 14) u78 78),Z755,Z755⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R Z5812 u120 120) u126 126),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7176,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3727,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z875,(R (R (R Z4767 u14 14) u78 78) u127 127),Z875,Z875⟩,⟨(R u65 Z1694 65),Z5947,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2609,Z7243,Z2609,Z2609⟩⟩,⟨⟨Z225,(R (R Z3978 u14 14) u78 78),Z225,Z225⟩,⟨Z1076,(R (R Z4868 u14 14) u78 78),Z1076,Z1076⟩,⟨(R u117 Z1905 117),Z6214,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u53 Z2759 53)⟩,⟨⟨Z456,Z4154,Z456,Z456⟩,⟨(R u96 Z1216 96),(R Z5047 u120 120),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u57 Z2089 57),Z6533,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3000 57)⟩,⟨⟨(R Z650 u78 78),(R Z4608 u120 120),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1461,Z5675,Z1461,Z1461⟩,⟨Z2334,Z6914,Z2334,Z2334⟩,Z3446⟩⟩,⟨⟨⟨Z88,Z3784,Z88,Z88⟩,⟨(R Z938 u27 27),(R (R Z4788 u14 14) u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1762 u106 106),Z6010,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2668,Z7302,Z2668,Z2668⟩⟩,⟨⟨Z303,(R (R Z4008 u14 14) u78 78),Z303,Z303⟩,⟨Z1119,(R (R (R Z4892 u14 14) u78 78) u126 126),Z1119,Z1119⟩,⟨(R u46 Z1942 46),Z6286,(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R u53 Z2821 53)⟩,⟨⟨(R Z519 u27 27),Z4390,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1289,(R Z5225 u106 106),Z1289,Z1289⟩,⟨Z2160,Z6584,Z2160,Z2160⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z720,(R Z4648 u127 127),Z720,Z720⟩,⟨Z1509,(R Z5730 u126 126),Z1509,Z1509⟩,⟨Z2417,Z6940,Z2417,Z2417⟩,Z3505⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3830,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u4 Z982 4),(R (R Z4821 u14 14) u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1813,Z6070,Z1813,Z1813⟩,⟨(R (R Z2717 u120 120) u124 124),Z7459,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4039 u14 14) u78 78) u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1152,Z4926,Z1152,Z1152⟩,⟨Z2001,Z6340,Z2001,Z2001⟩,(R u57 Z2926 57)⟩,⟨⟨(R u4 Z561 4),(R Z4510 u127 127),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1339,Z5286,Z1339,Z1339⟩,⟨Z2222,Z6678,Z2222,Z2222⟩,Z3327⟩,⟨⟨Z742,(R (R Z4716 u120 120) u126 126),Z742,Z742⟩,⟨(R u96 (R u91 Z1584 91) 96),(R (R Z5779 u106 106) u120 120),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R u112 Z2485 112),Z7034,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3876,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1023,(R (R Z4850 u14 14) u78 78),Z1023,Z1023⟩,⟨(R u68 Z1851 68),Z6138,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2742 117),Z7801,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z387,Z4088,Z387,Z387⟩,⟨Z1179,(R Z5000 u126 126),Z1179,Z1179⟩,⟨Z2029,Z6438,Z2029,Z2029⟩,(R u121 Z2943 121)⟩,⟨⟨Z615,(R Z4558 u106 106),Z615,Z615⟩,⟨(R u91 Z1393 91),(R Z5542 u106 106),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2250,Z6836,Z2250,Z2250⟩,Z3386⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R (R Z4748 u14 14) u78 78) u124 124),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u96 Z1644 96),(R Z5830 u126 126),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7181,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3647⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27459 ok27459)
