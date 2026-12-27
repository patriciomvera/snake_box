import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s26899 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3342681) (lf 548869) (lf 548869)) (node (lf 8412526037914533249156) (lf 9371954890327439704108) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047028805) (lf 1022418280549646358) (lf 7047028805) (lf 7047028805)) (node (lf 1049465172316979368) (lf 792721501656055840) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1812045835) (lf 119855693643804) (lf 1812045835) (lf 1812045835)) (node (lf 130304007577765) (lf 117659958689846) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535523155985) (lf 124806918291512) (lf 44535523155985) (lf 44535523155985)) (node (lf 2007267) (lf 108857959956542) (lf 2007267) (lf 2007267))) (node (node (lf 12013707411) (lf 13825531982) (lf 12013707411) (lf 12013707411)) (node (lf 101716973625493) (lf 8043744299713359953998) (lf 101716973625493) (lf 101716973625493)) (node (lf 12691900407449987498056) (lf 7969687071156861091852) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 9335178535360133824700)) (node (node (lf 51129505521691) (lf 981896874993221660) (lf 51129505521691) (lf 51129505521691)) (node (lf 16980091067) (lf 15436021862) (lf 16980091067) (lf 16980091067)) (node (lf 53332690051105) (lf 5903651739295679725588) (lf 53332690051105) (lf 53332690051105)) (lf 3178789))) (node (node (node (lf 1335435) (lf 3408231) (lf 1335435) (lf 1335435)) (node (lf 8486322021408760414342) (lf 8043708253324154880046) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6107537483) (lf 1022431474957811738) (lf 6107537483) (lf 6107537483)) (node (lf 2056429) (lf 8560280130087163756576) (lf 2056429) (lf 2056429))) (node (node (lf 81000834017453136398098436) (lf 837764097616855084) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 97318524510375) (lf 7896134307331279798330) (lf 97318524510375) (lf 97318524510375)) (node (lf 1008921229187940496) (lf 124809065988158) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 7852564533)) (node (node (lf 1237015) (lf 15033475168) (lf 1237015) (lf 1237015)) (node (lf 101717107957911) (lf 126457662455886) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357961290) (lf 747674508118507532) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3195139)) (node (node (lf 51131384569869) (lf 1144031961552699420) (lf 51131384569869) (lf 51131384569869)) (node (lf 12416589985) (lf 1022408384273760268) (lf 12416589985) (lf 12416589985)) (node (lf 6510223393) (lf 8560009907512451268628) (lf 6510223393) (lf 6510223393)) (lf 3178801))) (node (node (node (lf 188423) (lf 3506547) (lf 188423) (lf 188423)) (node (lf 15637749927) (lf 139649654702126) (lf 15637749927) (lf 15637749927)) (node (lf 100344827939109294114947084) (lf 124805307940896) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389500973) (lf 936839987327385638) (lf 8389500973) (lf 8389500973))) (node (node (lf 13892722831) (lf 981883683739484212) (lf 13892722831) (lf 13892722831)) (node (lf 11879702673) (lf 9371972912422530613306) (lf 11879702673) (lf 11879702673)) (node (lf 14832787605) (lf 1022438075651555408) (lf 14832787605) (lf 14832787605)) (lf 7986798647)) (node (node (lf 3825410069) (lf 126451891093509) (lf 3825410069) (lf 3825410069)) (node (lf 12416639129) (lf 126458199326806) (lf 12416639129) (lf 12416639129)) (node (lf 68725718605853) (lf 8117504218126684389388) (lf 68725718605853) (lf 68725718605853)) (lf 3195149)) (node (node (lf 1297054836503805968) (lf 16912449564) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 11953940559313576148996) (lf 1022407284896333838) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1859747) (lf 1044916484390502420) (lf 1859747) (lf 1859747)) (lf 3391803))) (node (node (node (lf 1253511) (lf 3441023) (lf 1253511) (lf 1253511)) (node (lf 11745452195) (lf 9371927873127721943092) (lf 11745452195) (lf 11745452195)) (node (lf 43435743043599) (lf 124805710331942) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040911055) (lf 972878680487870520) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805715087) (lf 1026922978548154426) (lf 10805715087) (lf 10805715087)) (node (lf 12282388627) (lf 8412697194487219961932) (lf 12282388627) (lf 12282388627)) (node (lf 52232641470535) (lf 5682263784414951669772) (lf 52232641470535) (lf 52232641470535)) (lf 1007707)) (node (node (lf 1269787) (lf 17046757502) (lf 1269787) (lf 1269787)) (node (lf 1126003273486385306) (lf 1135026961187274842) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1135030266232520908) (lf 7674584203072756809742) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3211543)) (node (node (lf 1351717) (lf 7600896322462261133356) (lf 1351717) (lf 1351717)) (node (lf 118211393151171) (lf 1022408384810631188) (lf 118211393151171) (lf 118211393151171)) (node (lf 9076870068535266394310) (lf 6936696432321592819738) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3293511)))) (node (node (node (node (lf 286731) (lf 3473755) (lf 286731) (lf 286731)) (node (lf 56628540203047) (lf 139649520484396) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490512069) (lf 1022435872735952918) (lf 13490512069) (lf 13490512069)) (node (lf 1007725) (lf 846764697184600096) (lf 1007725) (lf 1007725))) (node (node (lf 11476770955) (lf 125351036682247) (lf 11476770955) (lf 11476770955)) (node (lf 8707709976289488486564) (lf 8412724203990356328502) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396644407632368042000) (lf 1022438074040942648) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2023635) (lf 127550328913982) (lf 2023635) (lf 2023635))) (node (node (lf 14161240211) (lf 1035945571099918422) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424759956) (lf 117661569302606) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12691900407449987383320) (lf 6125039685380314759180) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 8523604031)) (node (node (lf 33537051025421) (lf 13690830876) (lf 33537051025421) (lf 33537051025421)) (node (lf 16980091061) (lf 16912449656) (lf 16980091061) (lf 16980091061)) (node (lf 6510338129) (lf 693635710636474388) (lf 6510338129) (lf 6510338129)) (lf 3309861))) (node (node (node (lf 1597603) (lf 3309929) (lf 1597603) (lf 1597603)) (node (lf 3288670247) (lf 9298122879135705120814) (lf 3288670247) (lf 3288670247)) (node (lf 13893214411) (lf 1044959918455324698) (lf 13893214411) (lf 13893214411)) (node (lf 2056431) (lf 8560181053094384680996) (lf 2056431) (lf 2056431))) (node (node (lf 918813498284261508) (lf 1135001672419213319) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1071953480082866342) (lf 8265105217603160948794) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 5839151123) (lf 127558583386174) (lf 5839151123) (lf 5839151123)) (lf 2007269)) (node (node (lf 12282175639) (lf 1144037459580928096) (lf 12282175639) (lf 12282175639)) (node (lf 828762948696850582) (lf 1135020364117508174) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 104576584825607806998102042) (lf 792710506539778060) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3416479)) (node (node (lf 10805797007) (lf 1135026961187029020) (lf 10805797007) (lf 10805797007)) (node (lf 12617908384) (lf 124803965501452) (lf 12617908384) (lf 12617908384)) (node (lf 123709622460577) (lf 7969786154746709934100) (lf 123709622460577) (lf 123709622460577)) (lf 3309873))) (node (node (node (lf 1237127) (lf 3449251) (lf 1237127) (lf 1237127)) (node (lf 12416589993) (lf 102266661453876) (lf 12416589993) (lf 12416589993)) (node (lf 121510062301381) (lf 1022418281489170468) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906676909) (lf 7674737338654227218470) (lf 15906676909) (lf 15906676909))) (node (node (lf 7600842263877932630150) (lf 12080685108) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1466419) (lf 139650460008506) (lf 1466419) (lf 1466419)) (node (lf 14564237461) (lf 124809066037336) (lf 14564237461) (lf 14564237461)) (lf 17114783927)) (node (node (lf 5973155865) (lf 1144040758250029158) (lf 5973155865) (lf 5973155865)) (node (lf 1531963) (lf 1135024762164019286) (lf 1531963) (lf 1531963)) (node (lf 68725718491165) (lf 6124985643284297842702) (lf 68725718491165) (lf 68725718491165)) (lf 3162383)) (node (node (lf 1297089471455625232) (lf 1144052852273938460) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 125907840344261) (lf 1022420479036063758) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598678076773038304280612) (lf 8117315072439892623382) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3522875))) (node (node (node (lf 1253509) (lf 3309953) (lf 1253509) (lf 1253509)) (node (lf 12550758539) (lf 126455917625396) (lf 12550758539) (lf 12550758539)) (node (lf 131405666967751) (lf 1022438072832983078) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040714415) (lf 8560262128882793775160) (lf 16040714415) (lf 16040714415))) (node (node (lf 11879456909) (lf 12483354682) (lf 11879456909) (lf 11879456909)) (node (lf 1482805) (lf 8412724216084984234060) (lf 1482805) (lf 1482805)) (node (lf 103367511405016791359471638) (lf 6936642381429482881036) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 2056411)) (node (node (lf 10404368996933625331722) (lf 1035922479140667420) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 33539064504365) (lf 9371972933313251541088) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690001999) (lf 8117360104038119899150) (lf 53332690001999) (lf 53332690001999)) (lf 3326231)) (node (node (lf 88253503491431971867082756) (lf 927836089292013612) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7896134315035445444742) (lf 124804502372372) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076870067985174806694) (lf 720660609083113498) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490127)))) (node (node (node (node (lf 1204357) (lf 3342685) (lf 1204357) (lf 1204357)) (node (lf 100617059377319) (lf 98967723868206) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027399365) (lf 1022405086678351898) (lf 14027399365) (lf 14027399365)) (node (lf 909387) (lf 87967238963232) (lf 909387) (lf 909387))) (node (node (lf 11476885643) (lf 1089564) (lf 11476885643) (lf 11476885643)) (node (lf 8707709976289488437388) (lf 126456051843126) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123709085573265) (lf 1022431477239513148) (lf 123709085573265) (lf 123709085573265)) (node (lf 1859763) (lf 972891875030270032) (lf 1859763) (lf 1859763))) (node (node (lf 83417800140907063963435012) (lf 1135024762902249558) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1499191) (lf 8265123242996786741326) (lf 1499191) (lf 1499191)) (node (lf 123709622509769) (lf 720652910354235404) (lf 123709622509769) (lf 123709622509769)) (lf 17114808566)) (node (node (lf 33537319477269) (lf 981897974504865820) (lf 33537319477269) (lf 33537319477269)) (node (lf 34638576148527) (lf 1022395190134030348) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510321753) (lf 8559982885914686996500) (lf 6510321753) (lf 6510321753)) (lf 3260711))) (node (node (node (lf 303109) (lf 3457387) (lf 303109) (lf 303109)) (node (lf 3825541157) (lf 9371954891426951331886) (lf 3825541157) (lf 3825541157)) (node (lf 13893197963) (lf 1022418281220735008) (lf 13893197963) (lf 13893197963)) (node (lf 1859755) (lf 8117360117232259432486) (lf 1859755) (lf 1859755))) (node (node (lf 43433863553039) (lf 1035923580867362862) (lf 43433863553039) (lf 43433863553039)) (node (lf 1071952929991475342) (lf 8265123232001670463546) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1728659) (lf 124807723860036) (lf 1728659) (lf 1728659)) (lf 8523817079)) (node (node (lf 118209782145171) (lf 15301927012) (lf 118209782145171) (lf 118209782145171)) (node (lf 1107986675685179542) (lf 981902374564741206) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 9224362949183415074970) (lf 8117414146134136815628) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3383707)) (node (node (lf 87971266216078) (lf 15033171996) (lf 87971266216078) (lf 87971266216078)) (node (lf 13356277955) (lf 1022438071088152588) (lf 13356277955) (lf 13356277955)) (node (lf 123709823778976) (lf 846758100114833428) (lf 123709823778976) (lf 123709823778976)) (lf 3408183))) (node (node (node (lf 204817) (lf 3391869) (lf 204817) (lf 204817)) (node (lf 3959791659) (lf 9371864822732938641460) (lf 3959791659) (lf 3959791659)) (node (lf 121509793800333) (lf 1022431475628900388) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 1044926379995152422) (lf 1957999) (lf 1957999))) (node (node (lf 3288473615) (lf 12214902838) (lf 3288473615) (lf 3288473615)) (node (lf 3691405347) (lf 8265069198701746569292) (lf 3691405347) (lf 3691405347)) (node (lf 1098999269854691476) (lf 127558583386206) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 1144050110474928310)) (node (node (lf 14563877015) (lf 1106040) (lf 14563877015) (lf 14563877015)) (node (lf 94905178124558541550600218) (lf 9371954915616207143002) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103322218715) (lf 7969660050658608447502) (lf 139103322218715) (lf 139103322218715)) (lf 3326223)) (node (node (lf 15100813457) (lf 95669054717996) (lf 15100813457) (lf 15100813457)) (node (lf 56630687948871) (lf 1022435872199081998) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003056068993060733092) (lf 846759197478977558) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3178821))) (node (node (node (lf 1384593) (lf 94566925828124) (lf 1384593) (lf 1384593)) (node (lf 33538124849165) (lf 139650057355316) (lf 33538124849165) (lf 33538124849165)) (node (lf 1071971074416656582) (lf 1022420481317765168) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 958547) (lf 7674737350748855124028) (lf 958547) (lf 958547))) (node (node (lf 14027202705) (lf 981896877879017548) (lf 14027202705) (lf 14027202705)) (node (lf 31339638464533) (lf 9371954907919625748556) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108004270019068102) (lf 666609716973174796) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 8389369917)) (node (node (lf 14698111123) (lf 1008905279020367900) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860077) (lf 138553498501216) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364451415) (lf 882783596854099982) (lf 69825364451415) (lf 69825364451415)) (lf 3375389)) (node (node (lf 125905424130211) (lf 963864886311043116) (lf 125905424130211) (lf 125905424130211)) (node (lf 8486466157489704943750) (lf 1022438071625023508) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500754985) (lf 6936714450018637217824) (lf 66527500754985) (lf 66527500754985)) (lf 3342673)))) (node (node (node (node (lf 1204359) (lf 3375461) (lf 1204359) (lf 1204359)) (node (lf 127005875298467) (lf 100067235512366) (lf 127005875298467) (lf 127005875298467)) (node (lf 15638077641) (lf 1022418280818081818) (lf 15638077641) (lf 15638077641)) (node (lf 614443) (lf 936836689732173856) (lf 614443) (lf 614443))) (node (node (lf 80999653353768227677749252) (lf 8053293063) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34637904994319) (lf 1135007169977974838) (lf 34637904994319) (lf 34637904994319)) (node (lf 8265082710607389065360) (lf 1044959920737026108) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 8121131109)) (node (node (lf 10268876947) (lf 119855693889626) (lf 10268876947) (lf 10268876947)) (node (lf 34638307581975) (lf 9371927887421373104206) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008925627905540248) (lf 720652912501719052) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 8523849825)) (node (node (lf 51131384602653) (lf 1026938369496236060) (lf 51131384602653) (lf 51131384602653)) (node (lf 1432179320012849198) (lf 1022401787203895308) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 6510321697) (lf 720657308400746516) (lf 6510321697) (lf 6510321697)) (lf 3522861))) (node (node (node (lf 1351813) (lf 3359091) (lf 1351813) (lf 1351813)) (node (lf 7046897705) (lf 126455514972206) (lf 7046897705) (lf 7046897705)) (node (lf 51132727140421) (lf 1022425977802244128) (lf 51132727140421) (lf 51132727140421)) (node (lf 8389501029) (lf 8117396146029278461990) (lf 8389501029) (lf 8389501029))) (node (node (lf 81605370723237347941498886) (lf 1144009971924451374) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1369121227842846736) (lf 123157785346106) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14698569923) (lf 1022438074980466758) (lf 14698569923) (lf 14698569923)) (lf 8523800679)) (node (node (lf 1677910037) (lf 1144039658604183652) (lf 1677910037) (lf 1677910037)) (node (lf 11511025036863824265240) (lf 123159664394326) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 68725987057755) (lf 990868890009976844) (lf 68725987057755) (lf 68725987057755)) (lf 3260681)) (node (node (lf 10335993998) (lf 15301640220) (lf 10335993998) (lf 10335993998)) (node (lf 8338874188302428700867) (lf 1022398488803180558) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 843875) (lf 81370169196564) (lf 843875) (lf 843875)) (lf 3227961))) (node (node (node (lf 598041) (lf 3506557) (lf 598041) (lf 598041)) (node (lf 11745468587) (lf 117659824472116) (lf 11745468587) (lf 11745468587)) (node (lf 1695823) (lf 1044959919126413348) (lf 1695823) (lf 1695823)) (node (lf 8523735119) (lf 846777889176649784) (lf 8523735119) (lf 8523735119))) (node (node (lf 3288604689) (lf 918836587491065914) (lf 3288604689) (lf 3288604689)) (node (lf 12148170915) (lf 8265105227498765598796) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 639588117061419020) (lf 1761367) (lf 1761367)) (lf 66527500640313)) (node (node (lf 12416458905) (lf 16912539772) (lf 12416458905) (lf 12416458905)) (node (lf 103916399583387) (lf 126458467762266) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101305037) (lf 6493974567954688507918) (lf 15101305037) (lf 15101305037)) (lf 3277077)) (node (node (lf 11476967587) (lf 810742498980167724) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768226848774) (lf 1022399588717477908) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108203214782563847118798886) (lf 936831192174034966) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342661))) (node (node (node (lf 1646761) (lf 112159112134684) (lf 1646761) (lf 1646761)) (node (lf 90673421238059478307602444) (lf 102266795671606) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1071971074416623758) (lf 1022438073504071728) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 811059) (lf 8560262131081817030716) (lf 811059) (lf 811059))) (node (node (lf 1812111379) (lf 963883579015348302) (lf 1812111379) (lf 1812111379)) (node (lf 93091568025196665124454420) (lf 139651667968076) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1108004270018969750) (lf 6789095450437302304780) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 1139548161054703836)) (node (node (lf 981886983751221386) (lf 12214255644) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 68723570810909) (lf 15301804132) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843297) (lf 7674728318260832927758) (lf 1843297) (lf 1843297)) (lf 3244321)) (node (node (lf 125905692598437) (lf 9298140892434703007788) (lf 125905692598437) (lf 125905692598437)) (node (lf 5973286983) (lf 1022405086409916438) (lf 5973286983) (lf 5973286983)) (node (lf 128108608659625) (lf 6494001599448057430048) (lf 128108608659625) (lf 128108608659625)) (lf 3211609))))) (node (node (node (node (node (lf 90119) (lf 3359067) (lf 90119) (lf 90119)) (node (lf 8412526040113556504708) (lf 125355869110316) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973352521) (lf 1022420479572934678) (lf 5973352521) (lf 5973352521)) (node (lf 128108541313192) (lf 8560081971703559094304) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 1812062219) (lf 123154228576284) (lf 1812062219) (lf 1812062219)) (node (lf 103915728511117) (lf 963870383869182006) (lf 103915728511117) (lf 103915728511117)) (node (lf 101553310987325458780586000) (lf 1022425979412856888) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007251) (lf 114355518177342) (lf 2007251) (lf 2007251))) (node (node (lf 14161191059) (lf 981902375571374166) (lf 14161191059) (lf 14161191059)) (node (lf 103915996881045) (lf 8265105228598277226574) (lf 103915996881045) (lf 103915996881045)) (node (lf 12691792317210438467608) (lf 8117261023746805940236) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 2089087)) (node (node (lf 15944730714125) (lf 1008918473160097820) (lf 15944730714125) (lf 15944730714125)) (node (lf 139100906021045) (lf 138553901154406) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332690018385) (lf 6125012668180596998164) (lf 53332690018385) (lf 53332690018385)) (lf 3195173))) (node (node (node (lf 1597579) (lf 3457383) (lf 1597579) (lf 1597579)) (node (lf 8486322024707295297670) (lf 113261375242286) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6107553867) (lf 1022435873004388378) (lf 6107553867) (lf 6107553867)) (node (lf 1941707) (lf 6936723459416915230756) (lf 1941707) (lf 1941707))) (node (node (lf 112711552835723) (lf 918828890909671468) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318524510351) (lf 113262180548666) (lf 97318524510351) (lf 97318524510351)) (node (lf 1728595) (lf 124809334456382) (lf 1728595) (lf 1728595)) (lf 16980549861)) (node (node (lf 10256632912558071889926) (lf 15033171975) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101717107859607) (lf 13825409102) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961242) (lf 8560036924712169029644) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3227907)) (node (node (lf 85837127663781805736280076) (lf 1008926169741606940) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 103366442483872) (lf 1022413881831981068) (lf 103366442483872) (lf 103366442483872)) (node (lf 123709890961617) (lf 6936714443421567451156) (lf 123709890961617) (lf 123709890961617)) (lf 3211569))) (node (node (node (lf 319495) (lf 3539315) (lf 319495) (lf 319495)) (node (lf 11879653541) (lf 1135002771931463726) (lf 11879653541) (lf 11879653541)) (node (lf 100344827939107644646129676) (lf 1044959918857977888) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315497005) (lf 990883183661137958) (lf 7315497005) (lf 7315497005))) (node (node (lf 11745222795) (lf 1008905281503756340) (lf 11745222795) (lf 11745222795)) (node (lf 11879686313) (lf 126456320278586) (lf 11879686313) (lf 11879686313)) (node (lf 14832836805) (lf 124808529166416) (lf 14832836805) (lf 14832836805)) (lf 7986667575)) (node (node (lf 5972893717) (lf 126452763656294) (lf 5972893717) (lf 5972893717)) (node (lf 12416622761) (lf 14362280022) (lf 12416622761) (lf 12416622761)) (node (lf 68725987057741) (lf 990868890144440332) (lf 68725987057741) (lf 68725987057741)) (lf 3244301)) (node (node (lf 10625756950164750401552) (lf 17046683676) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 125907840311491) (lf 1022408384407977998) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876069) (lf 6936714444521079078934) (lf 1876069) (lf 1876069)) (lf 3440955))) (node (node (node (lf 1384583) (lf 3473791) (lf 1384583) (lf 1384583)) (node (lf 12550791339) (lf 123157382692916) (lf 12550791339) (lf 12550791339)) (node (lf 52232104501263) (lf 1022425978204897318) (lf 52232104501263) (lf 52232104501263)) (node (lf 16040911023) (lf 990893079265787960) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879456911) (lf 12482723845) (lf 11879456911) (lf 11879456911)) (node (lf 12550824099) (lf 119860458373196) (lf 12550824099) (lf 12550824099)) (node (lf 52232641372183) (lf 5903624713299868942348) (lf 52232641372183) (lf 52232641372183)) (lf 1007675)) (node (node (lf 50031738724379) (lf 138547391594616) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224218816401005428890) (lf 1144034160576233562) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332690034775) (lf 7969741115451901263886) (lf 53332690034775) (lf 53332690034775)) (lf 3227927)) (node (node (lf 29140078370853) (lf 102266124582956) (lf 29140078370853) (lf 29140078370853)) (node (lf 127007486173379) (lf 1022413882368851988) (lf 127007486173379) (lf 127007486173379)) (node (lf 9076870068535266394278) (lf 720660606935629850) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3342663)))) (node (node (node (node (lf 548875) (lf 3490139) (lf 548875) (lf 548875)) (node (lf 88858040197222780681601030) (lf 1135001672419835948) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027399367) (lf 1022438071759241238) (lf 14027399367) (lf 14027399367)) (node (lf 893003) (lf 8560136014899087638560) (lf 893003) (lf 893003))) (node (node (lf 13624254603) (lf 125353386082332) (lf 13624254603) (lf 13624254603)) (node (lf 8707655931444491223180) (lf 123157516910646) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085573325) (lf 124806918553656) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023603) (lf 7674737355146901635140) (lf 2023603) (lf 2023603))) (node (node (lf 7748434236364146507923) (lf 14362386518) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 963883578008715342) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101272279) (lf 6493974566855176880140) (lf 15101272279) (lf 15101272279)) (lf 115457101795695841518534718)) (node (node (lf 51129237069837) (lf 112158239719452) (lf 51129237069837) (lf 51129237069837)) (node (lf 16980091053) (lf 17046683768) (lf 16980091053) (lf 16980091053)) (node (lf 53332689952801) (lf 7969687075554907602964) (lf 53332689952801) (lf 53332689952801)) (lf 3326245))) (node (node (node (lf 7158066364012550996100) (lf 3359083) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825541159) (lf 119858445107246) (lf 3825541159) (lf 3825541159)) (node (lf 14698520779) (lf 1022407286104293408) (lf 14698520779) (lf 14698520779)) (node (lf 1958091) (lf 8560280132286187012132) (lf 1958091) (lf 1958091))) (node (node (lf 918828891447050372) (lf 1144008872278605868) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781442908838841073806) (lf 117660227125306) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1761491) (lf 1022425980218163268) (lf 1761491) (lf 1761491)) (lf 16443547829)) (node (node (lf 14429659287) (lf 1035953267547095140) (lf 14429659287) (lf 14429659287)) (node (lf 1107986675685277862) (lf 9372081009808703979598) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1126020867820241098) (lf 8560081960708442816524) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3482023)) (node (node (lf 10805764239) (lf 1144034160575987740) (lf 10805764239) (lf 10805764239)) (node (lf 12349472928) (lf 1022425976460066828) (lf 12349472928) (lf 12349472928)) (node (lf 123709823844560) (lf 792714904586289172) (lf 123709823844560) (lf 123709823844560)) (lf 3424565))) (node (node (node (lf 1368199) (lf 3187075) (lf 1368199) (lf 1368199)) (node (lf 15637815465) (lf 9371783757939645825076) (lf 15637815465) (lf 15637815465)) (node (lf 114912724033677) (lf 1022420480512458788) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980484301) (lf 891803991993270310) (lf 16980484301) (lf 16980484301))) (node (node (lf 1187857) (lf 1144013270325116980) (lf 1187857) (lf 1187857)) (node (lf 3691421747) (lf 1144016568390189114) (lf 3691421747) (lf 3691421747)) (node (lf 14832672917) (lf 1044959922616074328) (lf 14832672917) (lf 14832672917)) (lf 16577781975)) (node (node (lf 10268893333) (lf 983045) (lf 10268893333) (lf 10268893333)) (node (lf 34638710399003) (lf 8412724223781565628506) (lf 34638710399003) (lf 34638710399003)) (node (lf 12839366271999406604316) (lf 6493920524759159963662) (lf 12839366271999406604316) (lf 12839366271999406604316)) (lf 3211535)) (node (node (lf 10625756950164750401552) (lf 6715398563727063498796) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 15369609413) (lf 124804099719182) (lf 15369609413) (lf 15369609413)) (node (lf 107598678076771388835266596) (lf 6936804516513626652694) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3309887))) (node (node (node (lf 1384581) (lf 125353386082309) (lf 1384581) (lf 1384581)) (node (lf 1417261) (lf 9371981916323250487348) (lf 1417261) (lf 1417261)) (node (lf 114912858267791) (lf 124805710594086) (lf 114912858267791) (lf 114912858267791)) (node (lf 1144045712428351662) (lf 1044936275599802424) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 14026940557) (lf 102263507845178) (lf 14026940557) (lf 14026940557)) (node (lf 29140480991253) (lf 8486511192379956658252) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038389123694614) (lf 666609714825691148) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2056379)) (node (node (lf 10404369013426366930962) (lf 11543085084) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 33539064504349) (lf 126458870415456) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825498701911) (lf 8560081961807954444302) (lf 69825498701911) (lf 69825498701911)) (lf 3162395)) (node (node (lf 88255274378863047984037892) (lf 8043744281021662281772) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486430125394151096454) (lf 1022425976996937748) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 8560009910810986151962) (lf 1908841) (lf 1908841)) (lf 3178833)))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 1335429) (lf 1335429)) (node (lf 127005875314855) (lf 9371756733043346669614) (lf 127005875314855) (lf 127005875314855)) (node (lf 14564270277) (lf 1022407285701640218) (lf 14564270277) (lf 14564270277)) (node (lf 909355) (lf 1044923081460006944) (lf 909355) (lf 909355))) (node (node (lf 13624369291) (lf 229383) (lf 13624369291) (lf 13624369291)) (node (lf 1433647) (lf 12214796342) (lf 1433647) (lf 1433647)) (node (lf 123709085556937) (lf 1022435875286089788) (lf 123709085556937) (lf 123709085556937)) (node (lf 1728691) (lf 990910671586295896) (lf 1728691) (lf 1728691))) (node (node (lf 10182728842672787832836) (lf 1026940570734198874) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 34638441930791) (lf 119860592590926) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709622509721) (lf 7674566187574735667212) (lf 123709622509721) (lf 123709622509721)) (lf 17114808558)) (node (node (lf 51129505521685) (lf 13825064988) (lf 51129505521685) (lf 51129505521685)) (node (lf 69823216705591) (lf 1022398488668962828) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332555800609) (lf 6125039689778361270292) (lf 53332555800609) (lf 53332555800609)) (lf 3309863))) (node (node (node (lf 565253) (lf 3539307) (lf 565253) (lf 565253)) (node (lf 7046766629) (lf 8486529190285791756334) (lf 7046766629) (lf 7046766629)) (node (lf 14698504387) (lf 1022420480244023328) (lf 14698504387) (lf 14698504387)) (node (lf 1663147) (lf 8560081975002093977638) (lf 1663147) (lf 1663147))) (node (node (lf 43433863536651) (lf 11678031918) (lf 43433863536651) (lf 43433863536651)) (node (lf 1450033) (lf 119859250413626) (lf 1450033) (lf 1450033)) (node (lf 14698602707) (lf 1044959921273897028) (lf 14698602707) (lf 14698602707)) (lf 8121147495)) (node (node (lf 14429905047) (lf 125352379449349) (lf 14429905047) (lf 14429905047)) (node (lf 1107986125593821334) (lf 9298140915524447191126) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1126020317460381850) (lf 846753702068322316) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3178761)) (node (node (lf 10738679958) (lf 123153356161052) (lf 10738679958) (lf 10738679958)) (node (lf 13624713411) (lf 76972458491916) (lf 13624713411) (lf 13624713411)) (node (lf 123709555343520) (lf 8560136008302017871892) (lf 123709555343520) (lf 123709555343520)) (lf 3424567))) (node (node (node (lf 335889) (lf 3416479) (lf 335889) (lf 335889)) (node (lf 3959808043) (lf 8486430114392524308532) (lf 3959808043) (lf 3959808043)) (node (lf 8707854109071898132676) (lf 1022435873675477028) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523735143) (lf 990888681219276848) (lf 8523735143) (lf 8523735143))) (node (node (lf 5435957263) (lf 12214919222) (lf 5435957263) (lf 5435957263)) (node (lf 3691405331) (lf 113263388508236) (lf 3691405331) (lf 3691405331)) (node (lf 1098997070428668052) (lf 5903597691702104670220) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 8121032793)) (node (node (lf 10805780629) (lf 16912449541) (lf 10805780629) (lf 10805780629)) (node (lf 94905178115550791936065562) (lf 8486529214475047567450) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14832853197) (lf 675618015739559950) (lf 14832853197) (lf 14832853197)) (lf 3178773)) (node (node (lf 1843361) (lf 9371729710346070769708) (lf 1843361) (lf 1843361)) (node (lf 98530627489893313900199942) (lf 1022438071222370318) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074083391570215076) (lf 936831191234363414) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3195205))) (node (node (node (lf 1646737) (lf 98964972404764) (lf 1646737) (lf 1646737)) (node (lf 90671650296583557193433100) (lf 1135006070466347060) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 936862535504150670) (lf 1022425978875985968) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 958515) (lf 891816086621175868) (lf 958515) (lf 958515))) (node (node (lf 7674638256168252850316) (lf 1026932874152804428) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 33538661720085) (lf 125358016593996) (lf 33538661720085) (lf 33538661720085)) (node (lf 972895731106496662) (lf 8559955859918876213260) (lf 972895731106496662) (lf 972895731106496662)) (lf 114852565098911132447113276)) (node (node (lf 12550627467) (lf 12080021532) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860061) (lf 139653010145376) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825364451407) (lf 990869989521604622) (lf 69825364451407) (lf 69825364451407)) (lf 3490077)) (node (node (lf 99517413499043) (lf 9371909854331165917228) (lf 99517413499043) (lf 99517413499043)) (node (lf 1646665) (lf 124804502634516) (lf 1646665) (lf 1646665)) (node (lf 66527500738601) (lf 738678303980027936) (lf 66527500738601) (lf 66527500738601)) (lf 3424599)))) (node (node (node (node (lf 1335431) (lf 3424613) (lf 1335431) (lf 1335431)) (node (lf 127005875364007) (lf 8264979110216524578862) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638143177) (lf 1022420479841370138) (lf 15638143177) (lf 15638143177)) (node (lf 109412288176133264657432618) (lf 8117540257918819696672) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 81000833945388945089052676) (lf 139646903238684) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34637770711055) (lf 1144014369366933558) (lf 34637770711055) (lf 34637770711055)) (node (lf 941365585509941392) (lf 124807723647038) (lf 941365585509941392) (lf 941365585509941392)) (lf 8121131061)) (node (node (lf 12147925139) (lf 1135026961791287386) (lf 12147925139) (lf 12147925139)) (node (lf 93696104730989123407855654) (lf 123159127523406) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1794139) (lf 8560009903114404757516) (lf 1794139) (lf 1794139)) (lf 8523817057)) (node (node (lf 33537050976269) (lf 14362001436) (lf 33537050976269) (lf 33537050976269)) (node (lf 12685090993) (lf 720652912837263372) (lf 12685090993) (lf 12685090993)) (node (lf 6510288977) (lf 7969714097152671875092) (lf 6510288977) (lf 6510288977)) (lf 3408175))) (node (node (node (lf 1613957) (lf 3391859) (lf 1613957) (lf 1613957)) (node (lf 11342766245) (lf 9298194936729743179822) (lf 11342766245) (lf 11342766245)) (node (lf 44535388872717) (lf 1022431475360464928) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693645) (lf 846767993571999782) (lf 7315693645) (lf 7315693645))) (node (node (lf 9961593105863934074886) (lf 837768495663366196) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 1369121227708629008) (lf 9371954898024021098554) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 14698569875) (lf 124807858077766) (lf 14698569875) (lf 14698569875)) (lf 8523800663)) (node (node (lf 2214797335) (lf 1144039658738401380) (lf 2214797335) (lf 2214797335)) (node (lf 11511308765289616048152) (lf 9371954913417183887446) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332555816989) (lf 76972122685452) (lf 53332555816989) (lf 53332555816989)) (lf 3293449)) (node (node (lf 1318945) (lf 125352379449372) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 1022399588314824718) (lf 1613893) (lf 1613893)) (node (lf 1876195) (lf 1044916484390240276) (lf 1876195) (lf 1876195)) (lf 3277113))) (node (node (node (lf 598057) (lf 3359103) (lf 598057) (lf 598057)) (node (lf 11611234467) (lf 9371909858729212428340) (lf 11611234467) (lf 11611234467)) (node (lf 52232238784583) (lf 1022413883576811558) (lf 52232238784583) (lf 52232238784583)) (node (lf 8523735087) (lf 7969840217733447778360) (lf 8523735087) (lf 8523735087))) (node (node (lf 5436088337) (lf 927843786745823290) (lf 5436088337) (lf 5436088337)) (node (lf 12148170899) (lf 117661435084876) (lf 12148170899) (lf 12148170899)) (node (lf 52232775721031) (lf 7305550241306580729868) (lf 52232775721031) (lf 52232775721031)) (lf 113643491687329514818043960)) (node (node (lf 14563942553) (lf 17046683653) (lf 14563942553) (lf 14563942553)) (node (lf 102816351084699) (lf 14630715482) (lf 102816351084699) (lf 102816351084699)) (node (lf 16980386013) (lf 7231844330904412749838) (lf 16980386013) (lf 16980386013)) (lf 3293461)) (node (node (lf 11476983971) (lf 9371756731943835041836) (lf 11476983971) (lf 11476983971)) (node (lf 127007083520195) (lf 1022401787740766228) (lf 127007083520195) (lf 127007083520195)) (node (lf 108203214782563297027211302) (lf 8560262110191096102934) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3162439))) (node (node (node (lf 7379454317793767374980) (lf 113258757996572) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318390292645) (lf 112162400469046) (lf 97318390292645) (lf 97318390292645)) (node (lf 1071970524325265550) (lf 124806381682736) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 679987) (lf 990895278423507004) (lf 679987) (lf 679987))) (node (node (lf 1812127763) (lf 981897977524863054) (lf 1812127763) (lf 1812127763)) (node (lf 101716973740181) (lf 1135019264605880396) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108003719927611542) (lf 6936669403027247153164) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1139548161054703804)) (node (node (lf 18143888236565) (lf 918836583665713180) (lf 18143888236565) (lf 18143888236565)) (node (lf 68723570745373) (lf 138553766936676) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332690051161) (lf 882783598598979598) (lf 53332690051161) (lf 53332690051161)) (lf 3277089)) (node (node (lf 125906229502117) (lf 9371927868729675431980) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047028807) (lf 1022407285433204758) (lf 7047028807) (lf 7047028807)) (node (lf 128108541542600) (lf 8560036935707285307424) (lf 128108541542600) (lf 128108541542600)) (lf 3227993))))) (node (node (node (node (node (lf 155655) (lf 3391835) (lf 155655) (lf 155655)) (node (lf 8412526040113757855876) (lf 11543707692) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7047094345) (lf 1022425977131155478) (lf 7047094345) (lf 7047094345)) (node (lf 128108407095464) (lf 7674692299359418548256) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 9597722763) (lf 123151744991239) (lf 9597722763) (lf 9597722763)) (node (lf 103915460010125) (lf 119858981978166) (lf 103915460010125) (lf 103915460010125)) (node (lf 12396576851988690042896) (lf 1022431476971077688) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007219) (lf 1044953867785797694) (lf 2007219) (lf 2007219))) (node (node (lf 10403111059) (lf 1008923973335646294) (lf 10403111059) (lf 10403111059)) (node (lf 6936804533563976614036) (lf 8412679181188222074958) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12691900407449987498008) (lf 693631314737446924) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 8523735135)) (node (node (lf 33537051025429) (lf 1026932871938015260) (lf 33537051025429) (lf 33537051025429)) (node (lf 139100906021037) (lf 139653412798566) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510338137) (lf 6789095454835348815892) (lf 6510338137) (lf 6510338137)) (lf 3227941))) (node (node (node (lf 1335443) (lf 3506535) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 9298086850338686091310) (lf 1384489) (lf 1384489)) (node (lf 6107521091) (lf 1022438072027676698) (lf 6107521091) (lf 6107521091)) (node (lf 1941675) (lf 8560036937906308562980) (lf 1941675) (lf 1941675))) (node (node (lf 112711552868493) (lf 1026915281966759980) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318524477583) (lf 927843785873408058) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107619411) (lf 6644547646) (lf 6107619411) (lf 6107619411)) (lf 2072821)) (node (node (lf 10256777027746147745798) (lf 15033491552) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 135802102669463) (lf 138552290541646) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825608357357895706) (lf 792710504392294412) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3260675)) (node (node (lf 85837127663780156267462668) (lf 14630469660) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12617973936) (lf 1022418279878557708) (lf 12617973936) (lf 12617973936)) (node (lf 123709890961569) (lf 747678906165018644) (lf 123709890961569) (lf 123709890961569)) (lf 3244337))) (node (node (node (lf 581639) (lf 3252619) (lf 581639) (lf 581639)) (node (lf 12416524453) (lf 1144009971320422446) (lf 12416524453) (lf 12416524453)) (node (lf 121509793849541) (lf 1022408385884373028) (lf 121509793849541) (lf 121509793849541)) (node (lf 16980484325) (lf 91265773846566) (lf 16980484325) (lf 16980484325))) (node (node (lf 13892706443) (lf 1026919680013271092) (lf 13892706443) (lf 13892706443)) (node (lf 11879686289) (lf 12483231802) (lf 11879686289) (lf 11879686289)) (node (lf 16443482329) (lf 1044959922079203408) (lf 16443482329) (lf 16443482329)) (lf 17114783975)) (node (node (lf 3825475609) (lf 126451891093511) (lf 3825475609) (lf 3825475609)) (node (lf 12416622745) (lf 138552827412566) (lf 12416622745) (lf 12416622745)) (node (lf 53332555702301) (lf 8560280119092047478796) (lf 53332555702301) (lf 53332555702301)) (lf 3260685)) (node (node (lf 1297089471455658008) (lf 138546787581980) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 15369543875) (lf 1022413881966198798) (lf 15369543875) (lf 15369543875)) (node (lf 57731139018789) (lf 6936723451720333836310) (lf 57731139018789) (lf 57731139018789)) (lf 3473723))) (node (node (node (lf 1646727) (lf 3506559) (lf 1646727) (lf 1646727)) (node (lf 11745452171) (lf 9371954894725486215220) (lf 11745452171) (lf 11745452171)) (node (lf 100949364644900102929465414) (lf 1022431475763118118) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114718415) (lf 1044936275599540280) (lf 17114718415) (lf 17114718415))) (node (node (lf 14026940559) (lf 12483338298) (lf 14026940559) (lf 14026940559)) (node (lf 12550824083) (lf 981896877006602316) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151174) (lf 6124985642184786214924) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2072827)) (node (node (lf 50031738707979) (lf 139646903238776) (lf 50031738707979) (lf 50031738707979)) (node (lf 1126002723126591642) (lf 9372081016405773746266) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332690034767) (lf 8117315068041846112270) (lf 53332690034767) (lf 53332690034767)) (lf 3277079)) (node (node (lf 55528894308389) (lf 9371783753541599313964) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023044291) (lf 1022418280415428628) (lf 127008023044291) (lf 127008023044291)) (node (lf 8781695141208057757862) (lf 7969714100451206758426) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3375437)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539291) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 1144008871808794668) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270279) (lf 124804636852246) (lf 14564270279) (lf 14564270279)) (node (lf 892971) (lf 972865486348337184) (lf 892971) (lf 892971))) (node (node (lf 10403045515) (lf 126450682527751) (lf 10403045515) (lf 10403045515)) (node (lf 8707709976289488486540) (lf 9371954895824997842998) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912858316945) (lf 1044959920468590648) (lf 114912858316945) (lf 114912858316945)) (node (lf 2056419) (lf 891820484667686980) (lf 2056419) (lf 2056419))) (node (node (lf 1220629) (lf 14362402902) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 9298122896727891165262) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384969) (lf 6789122472035066576908) (lf 14564384969) (lf 14564384969)) (lf 140204511772910)) (node (node (lf 51131384569883) (lf 1135019264605519900) (lf 51131384569883) (lf 51131384569883)) (node (lf 139100905971885) (lf 139654889193596) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510338081) (lf 8117261028144852451348) (lf 6510338081) (lf 6510338081)) (lf 3211559))) (node (node (node (lf 106501) (lf 3391851) (lf 106501) (lf 106501)) (node (lf 7046766631) (lf 123156980039726) (lf 7046766631) (lf 7046766631)) (node (lf 13893198019) (lf 1022408385615937568) (lf 13893198019) (lf 13893198019)) (node (lf 1958059) (lf 1044925280483524644) (lf 1958059) (lf 1958059))) (node (node (lf 918828891648401540) (lf 810743599364210734) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1071953480082866318) (lf 963872582892437562) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1794259) (lf 1022431477776384068) (lf 1794259) (lf 1794259)) (lf 2007221)) (node (node (lf 12282159251) (lf 1035953267681312868) (lf 12282159251) (lf 12282159251)) (node (lf 1107986675685277846) (lf 8265123247394833252438) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1126020867820241050) (lf 828739303558807564) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3514795)) (node (node (lf 10403111055) (lf 1026943867054456860) (lf 10403111055) (lf 10403111055)) (node (lf 103366442483872) (lf 1022431474018287628) (lf 103366442483872) (lf 103366442483872)) (node (lf 1013430876934635680) (lf 8560081965106489327636) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3473717))) (node (node (node (lf 1630343) (lf 3219847) (lf 1630343) (lf 1630343)) (node (lf 15637881001) (lf 8265060178308352278580) (lf 15637881001) (lf 15637881001)) (node (lf 121510062301325) (lf 124805576114212) (lf 121510062301325) (lf 121510062301325)) (node (lf 16980484269) (lf 936839988267057190) (lf 16980484269) (lf 16980484269))) (node (node (lf 1140973581) (lf 837769595174993974) (lf 1140973581) (lf 1140973581)) (node (lf 3959857203) (lf 9372080998813587701818) (lf 3959857203) (lf 3959857203)) (node (lf 1098999269854691524) (lf 124809334472796) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 16577781943)) (node (node (lf 10805780631) (lf 1089656) (lf 10805780631) (lf 10805780631)) (node (lf 94905178124558541550665770) (lf 123159932829786) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101305051) (lf 666610814337318926) (lf 15101305051) (lf 15101305051)) (lf 3244303)) (node (node (lf 1319065) (lf 6862972516317008347180) (lf 1319065) (lf 1319065)) (node (lf 8412634141899923931268) (lf 1022425976594284558) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041039229124) (lf 7674674279463350894614) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3350935))) (node (node (node (lf 1646725) (lf 126452897726469) (lf 1646725) (lf 1646725)) (node (lf 26941055082509) (lf 12080578612) (lf 26941055082509) (lf 26941055082509)) (node (lf 113813078204559) (lf 1044959919260631078) (lf 113813078204559) (lf 113813078204559)) (node (lf 974965) (lf 103360401752124) (lf 974965) (lf 974965))) (node (node (lf 11879587985) (lf 1135009369605242938) (lf 11879587985) (lf 11879587985)) (node (lf 33538930286629) (lf 123158993305676) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311441649815) (lf 7969660049559096819724) (lf 119311441649815) (lf 119311441649815)) (lf 2072701)) (node (node (lf 10404369013426366930954) (lf 1135001672419213340) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 68723570860085) (lf 9298194964217533874272) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825498701903) (lf 7674674275065304383502) (lf 69825498701903) (lf 69825498701903)) (lf 3195163)) (node (node (lf 88255274414891845003001860) (lf 8265105209906579554348) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466154191170060422) (lf 1022431474555158548) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500755045) (lf 6936714446720102334490) (lf 66527500755045) (lf 66527500755045)) (lf 3244369)))) (node (node (node (node (lf 1597573) (lf 3342687) (lf 1597573) (lf 1597573)) (node (lf 100617059360931) (lf 8264961095818015064110) (lf 100617059360931) (lf 100617059360931)) (node (lf 15638012101) (lf 1022408385213284378) (lf 15638012101) (lf 15638012101)) (node (lf 811083) (lf 7969930276531855818784) (lf 811083) (lf 811083))) (node (node (lf 7453250302387237781643) (lf 1105948) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34637904994343) (lf 138550679928886) (lf 34637904994343) (lf 34637904994343)) (node (lf 123709085556881) (lf 1022438074309378108) (lf 123709085556881) (lf 123709085556881)) (node (lf 9224480056518695862450) (lf 1044953867785846872) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10182836929063844724740) (lf 14630821978) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638441930775) (lf 981897976518230094) (lf 34638441930775) (lf 34638441930775)) (node (lf 15101272265) (lf 7969714092754625363980) (lf 15101272265) (lf 15101272265)) (lf 140204511772910)) (node (node (lf 33537319477261) (lf 1144027563506122780) (lf 33537319477261) (lf 33537319477261)) (node (lf 69823216705583) (lf 1022399588180606988) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510321745) (lf 6789122476433113088020) (lf 6510321745) (lf 6510321745)) (lf 3375405))) (node (node (node (lf 1155205) (lf 3285391) (lf 1155205) (lf 1155205)) (node (lf 3825606697) (lf 125356003328046) (lf 3825606697) (lf 3825606697)) (node (lf 14698504331) (lf 124805307678752) (lf 14698504331) (lf 14698504331)) (node (lf 9224444023323630321834) (lf 6936804525309719674918) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 9961448974183116652550) (lf 95666438078510) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11215841098488869093392) (lf 9298140900131284402234) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430134467) (lf 1022431477910601798) (lf 14430134467) (lf 14430134467)) (lf 8121147479)) (node (node (lf 7896026202252887867526) (lf 125353252028516) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1515577) (lf 9371927891819419615318) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 8560136003903971360780) (lf 1810525) (lf 1810525)) (lf 3211529)) (node (node (lf 10738679950) (lf 1135030259721961500) (lf 10738679950) (lf 10738679950)) (node (lf 13624729795) (lf 124803965763596) (lf 13624729795) (lf 13624729795)) (node (lf 1013430876934635680) (lf 972858889278570516) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3473719))) (node (node (node (lf 598033) (lf 3441021) (lf 598033) (lf 598033)) (node (lf 3959775267) (lf 113261777895476) (lf 3959775267) (lf 3959775267)) (node (lf 8707854109071898132620) (lf 1022438072698765348) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449927759) (lf 1044931877553029168) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214731789) (lf 1144014369836744758) (lf 2214731789) (lf 2214731789)) (node (lf 12282405043) (lf 927853681478058060) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269451923604) (lf 6124958620587021942796) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 8121032761)) (node (node (lf 12416393365) (lf 16912523388) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124557991190806554) (lf 125358956118106) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16980353243) (lf 6051252710184853962766) (lf 16980353243) (lf 16980353243)) (lf 3195157)) (node (node (lf 2617548835) (lf 8264952087519248678956) (lf 2617548835) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 124804099981326) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273252903) (lf 990874387568115734) (lf 57731273252903) (lf 57731273252903)) (lf 3260741))) (node (node (node (lf 1384601) (lf 98965106622492) (lf 1384601) (lf 1384601)) (node (lf 90673421238059478307651596) (lf 9372080995515052818484) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8781587041621250719886) (lf 1022431476434206768) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 974947) (lf 8117504244514963456060) (lf 974947) (lf 974947))) (node (node (lf 1204243) (lf 13691297868) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337380) (lf 13691191372) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108004270019068054) (lf 5903651734897633214476) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 139104664395965)) (node (node (lf 14698111115) (lf 98964099989532) (lf 14698111115) (lf 14698111115)) (node (lf 33538661785629) (lf 9372081019704308629600) (lf 33538661785629) (lf 33538661785629)) (node (lf 69825364418639) (lf 78071634313230) (lf 69825364418639) (lf 69825364418639)) (lf 3178785)) (node (node (lf 125906229436579) (lf 8265123224305089069100) (lf 125906229436579) (lf 125906229436579)) (node (lf 4899528773) (lf 1044959918052671508) (lf 4899528773) (lf 4899528773)) (node (lf 108807751456828358694338600) (lf 8117306070738196004896) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3490135)))) (node (node (node (node (lf 1597575) (lf 3457381) (lf 1597575) (lf 1597575)) (node (lf 6715398561535624495238) (lf 102266258800686) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1663051) (lf 124804905025562) (lf 1663051) (lf 1663051)) (node (lf 1958125) (lf 972865486751203360) (lf 1958125) (lf 1958125))) (node (node (lf 81000834017446539126980612) (lf 783720902088310828) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91277957943850287122169894) (lf 9372080996614564446262) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1008921229322190992) (lf 124807857881150) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 8389566565)) (node (node (lf 12147957909) (lf 1144034161046044762) (lf 12147957909) (lf 12147957909)) (node (lf 93696104730989123407855638) (lf 9371954909019137376334) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52233044189211) (lf 6936714439023520940044) (lf 52233044189211) (lf 52233044189211)) (lf 8389599329)) (node (node (lf 51129237020685) (lf 117655797940252) (lf 51129237020685) (lf 51129237020685)) (node (lf 12685090977) (lf 1022405085738827788) (lf 12685090977) (lf 12685090977)) (node (lf 53332287299617) (lf 8117288049742616723476) (lf 53332287299617) (lf 53332287299617)) (lf 3457327))) (node (node (node (lf 1105927) (lf 3424627) (lf 1105927) (lf 1105927)) (node (lf 11879653543) (lf 11677925422) (lf 11879653543) (lf 11879653543)) (node (lf 51132727140365) (lf 1022435873407041568) (lf 51132727140365) (lf 51132727140365)) (node (lf 7315693613) (lf 7969840207837843128358) (lf 7315693613) (lf 7315693613))) (node (node (lf 96216999387275) (lf 918833288956182580) (lf 96216999387275) (lf 96216999387275)) (node (lf 11879702701) (lf 8486529196882861523002) (lf 11879702701) (lf 11879702701)) (node (lf 14832836819) (lf 1044959921408114758) (lf 14832836819) (lf 14832836819)) (lf 8523800631)) (node (node (lf 5972893719) (lf 15436128358) (lf 5972893719) (lf 5972893719)) (node (lf 12416639157) (lf 125358687682646) (lf 12416639157) (lf 12416639157)) (node (lf 68725718605901) (lf 1044912086343729164) (lf 68725718605901) (lf 68725718605901)) (lf 3326217)) (node (node (lf 53328528777241) (lf 15435874332) (lf 53328528777241) (lf 53328528777241)) (node (lf 11953832472922519257092) (lf 1022401787338113038) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1892579) (lf 8560181044298291658772) (lf 1892579) (lf 1892579)) (lf 3309881))) (node (node (node (lf 79791760605869320014184452) (lf 3383707) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550774955) (lf 8265123228703135580212) (lf 12550774955) (lf 12550774955)) (node (lf 44535523106831) (lf 1022418281623388198) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449731119) (lf 8560136028093227171896) (lf 7449731119) (lf 7449731119))) (node (node (lf 5436219409) (lf 963872583899070522) (lf 5436219409) (lf 5436219409)) (node (lf 12550856883) (lf 9371909871923351961676) (lf 12550856883) (lf 12550856883)) (node (lf 52232775720983) (lf 7969633027961332547596) (lf 52232775720983) (lf 52232775720983)) (lf 1024123)) (node (node (lf 14564139161) (lf 17046741118) (lf 14564139161) (lf 14564139161)) (node (lf 1126003273486450858) (lf 138553095848026) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 139103322218701) (lf 7969714093854136991758) (lf 139103322218701) (lf 139103322218701)) (lf 3326229)) (node (node (lf 12013854883) (lf 6863008545114027376684) (lf 12013854883) (lf 12013854883)) (node (lf 118211393167559) (lf 1022405086275698708) (lf 118211393167559) (lf 118211393167559)) (node (lf 128108608413863) (lf 6125039693076896153626) (lf 128108608413863) (lf 128108608413863)) (lf 3211591))) (node (node (node (lf 1138699) (lf 117656670355484) (lf 1138699) (lf 1138699)) (node (lf 103915728511141) (lf 9298077847537477845046) (lf 103915728511141) (lf 103915728511141)) (node (lf 1712209) (lf 1044959919931719728) (lf 1712209) (lf 1712209)) (node (lf 111830139851395718072385586) (lf 8560280145480326545468) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10134659219) (lf 1008919575289135182) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447589) (lf 1144026463994839116) (lf 103916265447589) (lf 103916265447589)) (node (lf 1777753) (lf 693631312589963276) (lf 1777753) (lf 1777753)) (lf 1139548161054572732)) (node (node (lf 18143888236557) (lf 12482723868) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685107381) (lf 139653278580836) (lf 12685107381) (lf 12685107381)) (node (lf 53332690051153) (lf 8560181040999756775438) (lf 53332690051153) (lf 53332690051153)) (lf 3293473)) (node (node (lf 6641602578041397330052) (lf 123156845821996) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5436416069) (lf 1022408384944848918) (lf 5436416069) (lf 5436416069)) (node (lf 128108541542568) (lf 792721499508572192) (lf 128108541542568) (lf 128108541542568)) (lf 3277145))))) (node (node (node (node (node (lf 155659) (lf 3440987) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 138550008840236) (lf 1368103) (lf 1368103)) (node (lf 7047159881) (lf 1022431474689376278) (lf 7047159881) (lf 7047159881)) (node (lf 893027) (lf 8117414157129253093408) (lf 893027) (lf 893027))) (node (node (lf 10403029131) (lf 125353251864604) (lf 10403029131) (lf 10403029131)) (node (lf 6936768500368374268044) (lf 9298140897932261146678) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12396644407632502259728) (lf 1022435875017654328) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023651) (lf 120952588042302) (lf 2023651) (lf 2023651))) (node (node (lf 12013756563) (lf 1026938371845161046) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424759972) (lf 8486466157483194499150) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12691900403601495359512) (lf 8559982881516640485388) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 8523735103)) (node (node (lf 51129237069845) (lf 1035940071326973980) (lf 51129237069845) (lf 51129237069845)) (node (lf 12685058221) (lf 1135033558257041510) (lf 12685058221) (lf 12685058221)) (node (lf 53332690018337) (lf 6936669407425293664276) (lf 53332690018337) (lf 53332690018337)) (lf 3260709))) (node (node (node (lf 1597587) (lf 3539303) (lf 1597587) (lf 1597587)) (node (lf 2751782949) (lf 117659421818926) (lf 2751782949) (lf 2751782949)) (node (lf 6107521035) (lf 124804905287706) (lf 6107521035) (lf 6107521035)) (node (lf 1958115) (lf 846766894060372004) (lf 1958115) (lf 1958115))) (node (node (lf 774698310208405636) (lf 11543814188) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 792729753094504590) (lf 8043744288718243676218) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 5839151171) (lf 15234482238) (lf 5839151171) (lf 5839151171)) (lf 16980549813)) (node (node (lf 84023517546404981246148614) (lf 1135030260326170720) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135801968320663) (lf 139651802185806) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584816600607743361050) (lf 7969786150348663422988) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3326211)) (node (node (lf 10805797015) (lf 119854821228572) (lf 10805797015) (lf 10805797015)) (node (lf 12617973920) (lf 1022420478901846028) (lf 12617973920) (lf 12617973920)) (node (lf 123709890896033) (lf 792714902438805524) (lf 123709890896033) (lf 123709890896033)) (lf 3260721))) (node (node (node (lf 1171591) (lf 3424633) (lf 1171591) (lf 1171591)) (node (lf 15637749925) (lf 9372080992216517935150) (lf 15637749925) (lf 15637749925)) (node (lf 121509793849485) (lf 1022413883442593828) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906676941) (lf 1044926379994890278) (lf 15906676941) (lf 15906676941))) (node (node (lf 13892968591) (lf 1035926879402246196) (lf 13892968591) (lf 13892968591)) (node (lf 797232803100295312) (lf 138550948364346) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14832836757) (lf 1022438076188426328) (lf 14832836757) (lf 14832836757)) (lf 17114783959)) (node (node (lf 5972959257) (lf 1144040758115811430) (lf 5972959257) (lf 5972959257)) (node (lf 833265998702641304) (lf 139652339056726) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 68725987057693) (lf 1044912086343991308) (lf 68725987057693) (lf 68725987057693)) (lf 3326221)) (node (node (lf 1297089471455658000) (lf 139646433427484) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 13758963909) (lf 1022418280012775438) (lf 13758963909) (lf 13758963909)) (node (lf 107598678076773038304280644) (lf 7674593214670058078230) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3506491))) (node (node (node (lf 1187973) (lf 3539327) (lf 1187973) (lf 1187973)) (node (lf 12550758563) (lf 125356405981236) (lf 12550758563) (lf 12550758563)) (node (lf 114912858300615) (lf 1022435873809694758) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114718383) (lf 972878680890736696) (lf 17114718383) (lf 17114718383))) (node (node (lf 10805715085) (lf 12482723847) (lf 10805715085) (lf 10805715085)) (node (lf 6863008549520194945170) (lf 9298140910026889052236) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 103367511432038939215151126) (lf 6789068428839538032652) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2089211)) (node (node (lf 10404224881745549475850) (lf 1144052852743716988) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1548349) (lf 125359358771296) (lf 1548349) (lf 1548349)) (node (lf 69825498701915) (lf 7969786151448175050766) (lf 69825498701915) (lf 69825498701915)) (lf 3293463)) (node (node (lf 55528894341157) (lf 112161729380396) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023109831) (lf 1022420479438716948) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076843046387410583718) (lf 8117288053041151606810) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3457357)))) (node (node (node (node (lf 1138821) (lf 3277149) (lf 1138821) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 9372080991117006307372) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638012103) (lf 1044959918186889238) (lf 15638012103) (lf 15638012103)) (node (lf 909411) (lf 990879885126254624) (lf 909411) (lf 909411))) (node (node (lf 11476787339) (lf 126452897726492) (lf 11476787339) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 8486529194683838267446) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085573321) (lf 1022425979681292348) (lf 123709085573321) (lf 123709085573321)) (node (lf 1859795) (lf 936856480941473860) (lf 1859795) (lf 1859795))) (node (node (lf 29139004497941) (lf 117656804851798) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424645268) (lf 9371909873022863589454) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564384921) (lf 6936696424625011425292) (lf 14564384921) (lf 14564384921)) (lf 140204511772910)) (node (node (lf 18143888187405) (lf 963883575726948380) (lf 18143888187405) (lf 18143888187405)) (node (lf 1135011022429913260) (lf 1144052852273938552) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 53332555800657) (lf 693635712783958036) (lf 53332555800657) (lf 53332555800657)) (lf 3227943))) (node (node (node (lf 172037) (lf 3441003) (lf 172037) (lf 172037)) (node (lf 3288670245) (lf 9298167915131978907694) (lf 3288670245) (lf 3288670245)) (node (lf 14698537163) (lf 1022413883174158368) (lf 14698537163) (lf 14698537163)) (node (lf 1859787) (lf 7969786164642314584102) (lf 1859787) (lf 1859787))) (node (node (lf 1171471) (lf 837765197128482862) (lf 1171471) (lf 1171471)) (node (lf 1071953480082833550) (lf 9371909862027747311674) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1728707) (lf 1022438074846249028) (lf 1728707) (lf 1728707)) (lf 2023543)) (node (node (lf 14429642899) (lf 15301910628) (lf 14429642899) (lf 14429642899)) (node (lf 9076626847213796245654) (lf 119861129461846) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1126020867820175514) (lf 7674692288364302270476) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3547567)) (node (node (lf 87971266216078) (lf 1035951066443415580) (lf 87971266216078) (lf 87971266216078)) (node (lf 4765294659) (lf 1022435872064864268) (lf 4765294659) (lf 4765294659)) (node (lf 123709823844512) (lf 8117414150532183326740) (lf 123709823844512) (lf 123709823844512)) (lf 3522869))) (node (node (node (lf 139271) (lf 3375485) (lf 139271) (lf 139271)) (node (lf 3154485291) (lf 112162266251316) (lf 3154485291) (lf 3154485291)) (node (lf 130306960629957) (lf 1022425978070679588) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906480301) (lf 8560262118987189125158) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214731791) (lf 963870384875814966) (lf 2214731791) (lf 2214731791)) (node (lf 3959873587) (lf 8043708269816829296716) (lf 3959873587) (lf 3959873587)) (node (lf 990910679371776148) (lf 1044959922884509788) (lf 990910679371776148) (lf 990910679371776148)) (lf 16577650871)) (node (node (lf 12416393367) (lf 983047) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124558541550665754) (lf 9298167939321234718810) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890977997) (lf 7674512145478718750734) (lf 123709890977997) (lf 123709890977997)) (lf 3260687)) (node (node (lf 1319057) (lf 8264925065921484406828) (lf 1319057) (lf 1319057)) (node (lf 1630279) (lf 1022431474152505358) (lf 1630279) (lf 1630279)) (node (lf 9003074085041039229092) (lf 8117396137233185439766) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3547567))) (node (node (node (lf 1253521) (lf 1105925) (lf 1253521) (lf 1253521)) (node (lf 33538393350157) (lf 138550545711156) (lf 33538393350157) (lf 33538393350157)) (node (lf 131405532684431) (lf 1022418282294476848) (lf 131405532684431) (lf 131405532684431)) (node (lf 958563) (lf 8117450201319434911804) (lf 958563) (lf 958563))) (node (node (lf 14027071633) (lf 1144016568860000314) (lf 14027071633) (lf 14027071633)) (node (lf 33538930286613) (lf 9298167931624653324364) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804250415255) (lf 8117234002149041668108) (lf 135804250415255) (lf 135804250415255)) (lf 8389566525)) (node (node (lf 12550627475) (lf 11677319196) (lf 12550627475) (lf 12550627475)) (node (lf 33539064438813) (lf 15033368672) (lf 33539064438813) (lf 33539064438813)) (node (lf 52232909938767) (lf 7305757407988951777294) (lf 52232909938767) (lf 52232909938767)) (lf 3277083)) (node (node (lf 88255274414894044227608580) (lf 117659287601196) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8486466157489772093574) (lf 1022435872601735188) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 57731273498665) (lf 990876586725834778) (lf 57731273498665) (lf 57731273498665)) (lf 3260753)))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 1138823) (lf 1138823)) (node (lf 127005338427555) (lf 8486322024702932336686) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564335817) (lf 1022413882771505178) (lf 14564335817) (lf 14564335817)) (node (lf 811051) (lf 8117504229121800667168) (lf 811051) (lf 811051))) (node (node (lf 42334217805837) (lf 8926461980) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941189316623) (lf 139650191573046) (lf 26941189316623) (lf 26941189316623)) (node (lf 1008921229322191048) (lf 124807186989116) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 8389599349)) (node (node (lf 10182836931263069331460) (lf 14630838362) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 31339772698647) (lf 9298140911126400680014) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101272217) (lf 8117288045344570212364) (lf 15101272217) (lf 15101272217)) (lf 8523849849)) (node (node (lf 51129505521677) (lf 981902372551442460) (lf 51129505521677) (lf 51129505521677)) (node (lf 69823216672815) (lf 693631315072991244) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332555735073) (lf 6936696429023057936404) (lf 53332555735073) (lf 53332555735073)) (lf 3457325))) (node (node (node (lf 1220741) (lf 3482023) (lf 1220741) (lf 1220741)) (node (lf 7046832169) (lf 9371972905825460846638) (lf 7046832169) (lf 7046832169)) (node (lf 1679437) (lf 1022424878290599968) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 7674674288259443916838) (lf 1941613) (lf 1941613))) (node (node (lf 9961593089371192508422) (lf 1144009971790233646) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1369121227842879528) (lf 9371927876426256826426) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14430134419) (lf 1022435875957178438) (lf 14430134419) (lf 14430134419)) (lf 8121147447)) (node (node (lf 1253401) (lf 125352379449351) (lf 1253401) (lf 1253401)) (node (lf 66524279136309) (lf 8412724221582542372950) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555817037) (lf 972854491232059404) (lf 53332555817037) (lf 53332555817037)) (lf 3227913)) (node (node (lf 10738647182) (lf 1144037459110920220) (lf 10738647182) (lf 10738647182)) (node (lf 14161600707) (lf 1044959917515800588) (lf 14161600707) (lf 14161600707)) (node (lf 827491) (lf 990873288056487956) (lf 827491) (lf 827491)) (lf 3522871))) (node (node (node (lf 335897) (lf 3473789) (lf 335897) (lf 335897)) (node (lf 3959775243) (lf 9371873829932193398836) (lf 3959775243) (lf 3959775243)) (node (lf 8707854107422429315212) (lf 124805576376356) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449927727) (lf 1044931877553291312) (lf 7449927727) (lf 7449927727))) (node (node (lf 3288473613) (lf 1144014369970962486) (lf 3288473613) (lf 3288473613)) (node (lf 12550840499) (lf 9298086866831360507980) (lf 12550840499) (lf 12550840499)) (node (lf 1098999269854576788) (lf 6493893502061884063756) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 8120901689)) (node (node (lf 14563877013) (lf 16912449543) (lf 14563877013) (lf 14563877013)) (node (lf 103916399648923) (lf 9371972930014716657754) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103053766861) (lf 6125039686479826386958) (lf 139103053766861) (lf 139103053766861)) (lf 3227925)) (node (node (lf 11208532131) (lf 98967589650476) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821732469624815622) (lf 1044959917650018318) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563847118798918) (lf 891795195900248086) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3293509))) (node (node (node (lf 1646745) (lf 102263507337244) (lf 1646745) (lf 1646745)) (node (lf 90673421238057828838834188) (lf 8264979114614571089974) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1071971074416656526) (lf 1022435874480783408) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 811091) (lf 972880879913992252) (lf 811091) (lf 811091))) (node (node (lf 1543675923) (lf 112159112495180) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 138552156323916) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076770979996205891734) (lf 6125012663782550487052) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 139104127525053)) (node (node (lf 14698373275) (lf 837769590141796380) (lf 14698373275) (lf 14698373275)) (node (lf 68723570810925) (lf 1035953266674679908) (lf 68723570810925) (lf 68723570810925)) (node (lf 12913153249393756520526) (lf 7305793436785970806798) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3211553)) (node (node (lf 99517413531813) (lf 119858310889516) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436416071) (lf 1022401787874983958) (lf 5436416071) (lf 5436416071)) (node (lf 128108608659657) (lf 738678306127511584) (lf 128108608659657) (lf 128108608659657)) (lf 3178841)))) (node (node (node (node (lf 1204363) (lf 3359079) (lf 1204363) (lf 1204363)) (node (lf 8486285992611741450374) (lf 9371783754641110941742) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5302231115) (lf 1022425977399590938) (lf 5302231115) (lf 5302231115)) (node (lf 1941731) (lf 990879885260718112) (lf 1941731) (lf 1941731))) (node (node (lf 81000834017453136196747268) (lf 810742499852582956) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 91277957943849737030778894) (lf 112162668904506) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1008921229322158224) (lf 124808529051710) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 8389566517)) (node (node (lf 810731505810817156) (lf 15033171973) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104730988573316399126) (lf 1026933972792016974) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 52232909905995) (lf 738667311011233804) (lf 52232909905995) (lf 52232909905995)) (lf 211114689232992)) (node (node (lf 51131384569877) (lf 1135024762163740700) (lf 51131384569877) (lf 51131384569877)) (node (lf 12685025441) (lf 1022407284762116108) (lf 12685025441) (lf 12685025441)) (node (lf 6510288929) (lf 720657310548230164) (lf 6510288929) (lf 6510288929)) (lf 3522863))) (node (node (node (lf 122887) (lf 3473779) (lf 122887) (lf 122887)) (node (lf 12416524455) (lf 138550143057966) (lf 12416524455) (lf 12416524455)) (node (lf 51132458639373) (lf 1022438072430329888) (lf 51132458639373) (lf 51132458639373)) (node (lf 8389501005) (lf 846767995719483430) (lf 8389501005) (lf 8389501005))) (node (node (lf 11745239183) (lf 927840488345157684) (lf 11745239183) (lf 11745239183)) (node (lf 11879702697) (lf 125356808634426) (lf 11879702697) (lf 11879702697)) (node (lf 14564352149) (lf 1022435876628267088) (lf 14564352149) (lf 14564352149)) (lf 7986798679)) (node (node (lf 2214797333) (lf 15436144742) (lf 2214797333) (lf 2214797333)) (node (lf 12416639145) (lf 1026938370838528086) (lf 12416639145) (lf 12416639145)) (node (lf 51133398229021) (lf 8560181039900245147660) (lf 51133398229021) (lf 51133398229021)) (lf 3178765)) (node (node (lf 53328528777233) (lf 983068) (lf 53328528777233) (lf 53328528777233)) (node (lf 97926681079912863791333380) (lf 1022405085873045518) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859779) (lf 990873288190951444) (lf 1859779) (lf 1859779)) (lf 3359035))) (node (node (node (lf 1187975) (lf 3408255) (lf 1187975) (lf 1187975)) (node (lf 11611234443) (lf 119858847760436) (lf 11611234443) (lf 11611234443)) (node (lf 52232238784527) (lf 1022420480646676518) (lf 52232238784527) (lf 52232238784527)) (node (lf 17114718439) (lf 936849882932035640) (lf 17114718439) (lf 17114718439))) (node (node (lf 9731956877) (lf 981886982274367546) (lf 9731956877) (lf 9731956877)) (node (lf 12282388643) (lf 8265123241897275113548) (lf 12282388643) (lf 12282388643)) (node (lf 48934106488855) (lf 639588119208902668) (lf 48934106488855) (lf 48934106488855)) (lf 1040507)) (node (node (lf 7969822190145161576596) (lf 17046683655) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1126003273486450842) (lf 139652607492186) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16980353229) (lf 8560009904213916385294) (lf 16980353229) (lf 16980353229)) (lf 3162391)) (node (node (lf 8338730055520019054755) (lf 9371765739143089799212) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127007486189767) (lf 1022407285298987028) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143297191) (lf 6789122479731647971354) (lf 131407143297191) (lf 131407143297191)) (lf 3260743))) (node (node (node (lf 1006739467) (lf 117656804573212) (lf 1006739467) (lf 1006739467)) (node (lf 97318390243469) (lf 113261912113206) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750412365) (lf 1022420481854636088) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023669) (lf 1044938474623057980) (lf 2023669) (lf 2023669))) (node (node (lf 10403094675) (lf 13825515598) (lf 10403094675) (lf 10403094675)) (node (lf 103916265447573) (lf 9372081008709192351820) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526963769431) (lf 7674539165976971395084) (lf 66526963769431) (lf 66526963769431)) (lf 1139548160517701820)) (node (node (lf 33537319477275) (lf 1144016568389681180) (lf 33537319477275) (lf 33537319477275)) (node (lf 12685107373) (lf 1144039658134372452) (lf 12685107373) (lf 12685107373)) (node (lf 6510338141) (lf 1044913185855619086) (lf 6510338141) (lf 6510338141)) (lf 3326241)) (node (node (lf 8412490009117514285188) (lf 9298167914032467279916) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973286981) (lf 1022413882503069718) (lf 5973286981) (lf 5973286981)) (node (lf 1049465172316979368) (lf 7969786161343779700768) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3293529))))))
set_option maxRecDepth 524288 in
private def p26899 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15c42914d3d9b7634f40c78e1299f730d468781831bc130d60bd818f19f52fa65f48ba9031e30d27e0c6e304a60e441a6481d85ea207441b87ac9f7f1e743e2483d9092128c41e4fbd83ce312a7ddc22718d93eae7d5805c86cb0a8c1b24fb980ba3eac050484b84c60ac23a4c837103902de01f884b0e9202da7dbc03f016d1cde422873700b93ed63f881c30f9a1dfa243c4871f073e0c02e4fb39036212442a4fb18fee1d7e425875e9f23208c404485382b23e4241dc853107619f27d7c4df11f13e5e0e18f970ec51d5642687549f333e640e54fad93b60db44f24fab9f261cd27d4c77903952c7607b8124961f2c742b185650ace2c3a58ecfa9163a15bc59d4fa98ae215cc5814fa7962215d45964fa5966a15a458c47418ad615b458041c183821d027d1c8490f653e863508f9f909220f641e867c8ff721143fd4f9d8eea3e6e42587489f331fec7cbc8450ef13df67cb8f7d16653e5e2b88575162d3e5641187c49f2721343a04f9181da01ea7c7c0ef00f53e362b8857316093e2e284873980ba1ce43fe4f8980ba12247c1cf830e6d3e1e20181470b3a14242448f858ff63e0e42287ec9f03011c158493b8e9a1e164228784927324e449d807a9eff039403d486582ba01ea405c6bb0ae21294291880b102e1f1c43283510c261c2a790c65b0d763c827bec57316193dee1a887c90a51135e11781e8899f133c34184d69ef30edc1d884cc9dcb1b9c77247c98f921f3c406470f8dce1b1432f870e9e371ba478d4f198dca3c627adcf5b0e1d1fce42487f28fd3205c3f44f7781e201ea761c6e302c614fc7614f758f9e1f227b9c2bd0551208e41b88229ee318743894f6f9daa213a7b6c4a50ac61482792c5b91e493dae317868f0a61175e1e885d69d9b151432180971d993cc63758f309ed310a42294f67882a01ea7b2c42b095a154c298476b90961daa7b1c73900b91ee63bc88450f713d863ff87bd90261ef27afc4a509cd3d7628585ae8e631cc43ca4f5b8d160d727acc55b1e6f0e0479b48319062186a79bc6eb0dfe1bf43128f369e671bac34982e305ca3ccc29948518dd614b434983648e531ca44284f5785ba1caa1b0c6eb04c60d827aac6eb04c6199c38a868b06c93d4e06384769ea30f2c229480390ba200a722c2091c893d3e35284d09e9b1bac16e835c89631bac16e835e895f12bc258802a9e971bac38a4f498dd60d927a3c6eb02ee3cb227cc6cf02660cca279c4f90d1213ca786c17b1e193d16218842d0055176e2dc85da9e8710a477c470d8d8e1c327a0c2410476173a79fc5bd0b82087a415c7311056186a79ec6f30c36213c42e882a9e771bac1b04f398dd61bec79bc68506b91cb6396880a900b214c4024f35886a3cce219802a893b12744024f3185ba0d92797c5bf0b8200aa796c4b30a651f9e41b87e69d73157475c4ef98c9e3be2795c6eb0d4a0e0437d4f2983ba0b7411147c1818e098c156479b8b76192477c472b8d9e04cc19644618b721f043e287290e561e6c4108831053e11842ed479f8d2613ea230c4610c351cbe397879e8c530b743144f2784a60a72314c62d0c520e041ae482d905a186a792c3d10bb53c4e3858f1305393c8e316862906b93c863708253072a058c763cec70e153c7e12982cf06a93c7625986cf026613ea78dc6a50aaa1be278cc55b0d4a1be278bc5210882200c42e87e49e2b200c42e884e8f3b20dc3ce4f138f3a20dc4314f11809608743318eea8e7320d439c4f0f87620faa187c0390476075c1004305860a1a1418740a7806a0a0c0534f0d827e03e408881c51e171d540e0c84d0eed05b6259852c82d705b4003816a820703540e041018206040434a4f0985ae0d72783c2d506593a663668e9888d3102c234849a9e0b1a2c34984f09e0700dc0aa807a8bbf16f42ef86349e03075c0ff4eff8d5a0c2277ec5bb0b7e0f3277dcc3907ee30ea77cc6eb04ba18d277bc661085218d277ac04b047e01ea779c0ff023d3bc607f8155023d3bbe026840f00f53bb601a80a68f0721343c14eeb8476012c0eb82208fb7212c3ed4493892601ea774c6dd1dce14941a788030ce61cc442786f29dcf1b743df87c70e621cb4427880b0a461494338860b0de53b96333870e8ee31b8c21081630ee21cc43df88031d870d4c33d85268ee31dc43f28ec303453b8e37286450d461bea770c41900f53b7e76e86f3109e1cc43df8839069a185c33e4edd8c0e183433e834d107a21243e14eb5895a15343748eb49db715547684ed98cd211ea76bc17102ea00aa76ac85d0f7d3b4e0e68129036d3b4637484ad0a551276394885e892f125c039849c9d9f04cc0dc4ecd88fe107c2204e9b9d3614ca765c3e100553b26375825d06fe0d82755c6431d553b1e75783509d4b16dc350863d1d493b1637583810df618941ae4ec38b421102760c6e50c9a1a941c586fa9d7f04cc27a4ebd85ae0c322e6c5bb0b993aee36786949d73192c37f4ea79d4e2e0275bc6e909663ad6217852a9d6707ec758c5bb0796174a757c85f1d5b214c3e04eab812e09da754c2cd06993a9e38d8b849d4b079c2e54ea3882a180a750c74910961faa416c85310591c4e37387129d3f0b3c1a94e9d85ba0b8c110485b90ba216a74dc4b9097600aa74cc5bd0cc6086c2f44e97876a0fc22fec6c90e2917ee2fd80790bf9) (q (ReplayFast.packedGroup 6 0x174a81fc251059a0d4a81ec25106a140ee12e835ca0730b5c34a503784ba40ba81ac26704d212ba7dcc42b1f7140ce3b981a2a0630f9c238502f86fa3c22816cedb0c463c6a173c02105cd40ae33185e0a0530394156502787620fa27f8c55d1fe1409632f86c5081a106c2f040bd84ca02f4156502384820872810c61d0c4611c280fc3790de5407632286a30df10f2632383c90b99406e2aa86fc907720ec42f50198e5a20ca7fac6451fe9405e3638710a02b107c79e5013892216ca808c24d0bfd403e1268602a01b156c268500b855a0abc1308220a01313943f988068c17182c379500782aa047a802c26306b9400e78a8524a003040408f4fff8e6a1ea415c4e958dae1b4c7354e679d2a399a7fec48b0aba16c27fdc1fb060d3c5678a86f29ff31d7c3934ff78d5217327fac6a30b993d4624584290c8e15647a84ff38c8e3d427f8c64b0df13fbe31186f89fdb0b0415f807a906314dc21088308aa7154c7684feb8cce1c4a7f3cfe7152d3fa632386a9079617327f3c71b15253f963638ee49fbb094c7ee4fe387023b8a7f0c6451e313f7e33287129fbb0dcc3798f6f06a13f6e35286fc9fb3192c37d4fd78cca1c3274ac6d51d293f56325855f0df13f0e252853d084214827dcc54f0a553e1e2a6852a9e7b1b7412983731e793dee12182049edb187438a4f5b8846148278fc2c5058601ea15dc7350f520aea78bc0e100f53c4e259852a9dbf18e43794edd8496180a761c24f105111ce31584729d3f0ec41f6482d905a208274dc6650e29118632e84608ee314fc3b84487808a121a6ddc02d1f71364e3718f7a9a071b7c7894c358dc23c5a58ec6dd1dbd21a61708fc290bb1084761480b8dc6202a429c6e91d3518263048edc909b036c7c345d78d7e175a424c6e71eb5211e3678ebe908b064c68143658dd60d92421c191186921063718d92907f010458e48378492214a41ac6df1b7520c63708f6c89af00c426b481f87223c7a1a8c6e306a1171e2db85c6822300bc08841eb806207aa0f6c03103d907a601881e8877f00cc1df43bd80660ef21e0c03307810276016809c813f00b404f4099805a026204dc02d0135028601680a0824f0104093412580820492091c041024504560178114816b00fc05a40b9807e02e205dc03f01750836021820c841f010c107420b8086082a08bc02f022d07be01881ee822700bc08948178dc63a7a1eac04507a90f5e02283d687a701141e943d9808a0f622ecc5b90bb11cf642e873c8fdf217440f4725906a1c923eac8350fa91e4641a87908f0f20d43c34745906a1d123d3c8350f4d1d3e41a874e8fbf20d43f747cf906a1f7a391c8450e451e3e422878e8ec721143b14757908a1d5a3dbc7cf0f6d1ebe3e787ae8f331f3c3cc47f5902e1fd23b9c8170ee520a641b88309037212442347ab90921eaa40ac84910351f363e6881490231f3440847d98f9a1f62400c7cd10011fc63e687f08fc71f343f14813902620a23e5c8130f951ea640987a88f27204c3c9478990261e2241cc81310d11c8642687208fa721343e9476d909a1db233ec8430cf920ce420867c905f20fc33e473d907219f230dc8330c351cee417861a80bb1cf402e47358e760172399c73500b91c9e399805c801b1c9c00647258e4a0032391c72300191c86390800c9d8f0e5432d86df02c6094c763434d8dc60d321aac6e306a90d3e371834e86a71b8c1a946f38dba1bca385c6df0e15149637085248a531b8429445218dc21482291c6e10a45149e37085268b9316dc2e445cb8b6e172a7e2c5bf1f891c36373870c9e53012c7944f1184763c42053c0e9014d3d062dd8f409e1f013478747c18cd21f0275cc6e51d713cb63748f2c82db1ba40b64f098dd63c22780c23b1e013bc601b8ef09de700dc779421d8096087210fc04b043d088602582208447012c11143ed809a0fb21f8c04d07e10fae02683ea87d301341f443ef809a0fba74bc04d1d2d1c4637387108e2b1b9c38a45fd8dce17f20ffc03903fd3a760258e9c8a5f1ba4297452d8dd214b2299c6e90a6514ae374852a8a631ba429846fd8dca1bf2055c035015502a601a80a883bf17040ef43b98b7e0ee208fc037023d032602380c88bd316f42f44135809204d2056c0350159173e2dd85ce8ba316ec2e845e78b7a179a2f2c5bd0bc9178e2de85e28bc316f42f041fd807207f2102c0390409080601c8200840700e410143cd80760f321aec6eb06b90d7e375835e86c71bac1b145d38b76174a380c6e50e011bfe37286fe8df71b9437d46f98dca1be255ac6dd15693f1e36e8fc69ecb1ba47b24f6b8dd23daa79fc04b1e7d3bf601d8efc890f03742434fd38fda1222243c3f7090d3f4634a810b1f953f3e318826904ce1a547e6c4b5096e00aa7e5c6310c5e02547974ab58dc21b8c55a4fc985ba13e27e3c6e10dbe2d92707c04d09e536de25584d29a7334e46db818f1c1d10c621880c501293f1620684130771340e0bd818f1a053f0e7098025020a087c1994ea99d52064c0cb8cf09d5336fc0c78d429d0734446cc819d1c1d35d66ba8e8308ba3a02709c04900960cca6f0c395072223523d9c5b90cae1b043d947bf83a60eaa3d9c2090bb11cc639887be863b1f0c42487b306391e5e41b87969bbb060c6084d9384a63aa2684cddd1a12060c6c94dbb894a) (ReplayFast.packedGroup 6 0x45a28cdcf9b016907060e081c2a2d303f408f49af8b7617048b449ad8b7616f44d785ed135946665b591978bda2d9a8cacc1918260bc45ed4c378b8a30da8c9c13b02491f563ea8764a323036415d518f808a0104602518d8152007c08f518b8d0e1a3c27a5189a3121b4c36a8c86a313323436b8ccaa30f16ec2de89bd0bda26e28c2d1850b3a165c66351859982164c65f517f90ea45fa8c1c5bb0b82091c10051818ac612942914efd9faa3bf28bfcc3b0b3630f243ac59f0b4232fa439c87310ea01ea8bec44908220f328b0c03722c145ee3438691065945e662c8bf505e232328bbcead069d45d62dd85bd00ca018c2ff5173999e310c0c0819322c630a45fa80611de545c68b88bb1031e2fc28b8c193032e2e4a8b7d16f187e2ec40c7817d17e24534612516fa2de2e740c08193173245345c9516f832e062c0ce8c11229a2f728b1cccf0302458a8b6c15d00f60924122828aa2d703ac24c5169848a080288ac13f045a44527d3c703161e3e9a8b3cc3118560bc45ee4c0d9976332426f8c0ca2cb08f410f448788ba121a8b1cc29199e064c0cb8bf5176e458607f915f810e3cba8aec6810df1456e2118524a2b31064078849e8e031a8c3804ab18cca17f2554c5710ace2aa2553caa70ad62ac239cc7390a05192630e86250559173632485cca2af08fc110515583ae07f27eac6a51fa9454e0748eeca1c31294870515185ba1b34196430f84020c3c12385e2a29f0b8c133835ca047054c08f4e238bd2408c2f04ded8ba6091c2e64da39bda34740c18da29b87389c71183191b8545360ab8ef2a29703bc07883a8a293012402381b8a28f05dc799817710a63d22799c6931e65214e319826704d2214a8a2c2450409450e2de86cb1f8542b6269845109a142561c190949f8712ac8564f159f8614f478a45d78b72175a3f7c7ef109d3cce29984351e6545061f386cb09e13ea639b8fa89e8f3d1c0bb86331e911bfe2af86fea27f021c79d513d82ee0d7a89dc3811e993bde2de8ef6a15f1bac8574eb18d523ac289cc6ab03f60e1c1835137826613ca3d1cf930f45040616d81010619404e414882e83a30744809513587121bf2899c6e70d9244c616a8694a25f09441a6512d8c96423a895c6cd0d2944a60eb821c9ed3122c7b44eb38c9e3aca893c68b060d44960fd86490511448e148828d03e6097c0154fcf8dd63f3a753cea716d507a617881e8a243198c1544fb581b63ed4241511f8baa083288ec6490b9d446e06d8fa8a233053c11f8323068d445e3af8122a22b0354016804101ee1ccc3aa910ea22718943198454a223063c050510f831e044a7ccc0f902f6044a02dc05b00ae014c7cc85028ed31f8c3b44479821a134a239c47308f14436301910b80ea1462884c0f10941441e03785188aa710ac2a951059f26027a881c15b0a31440603c8071093d02de04180b6a1ff0fec39b50fd8d921c423cfc6cf02661e7c27c50fb8d9a198c10d85e2a1f30d0c1d143318d4e1c02194c3310d160ca287bc14301ee137c09350f5904620ba083c1070d2943ce07b8112a1e304440038098864b01c42ff4321864a0c8434a50ef81ca126a876c087015143ae18b81d5041d1d2e03f8fb701363e4c3a550cd8222433409240b980fe02e2874c09102f10cbe3488687065d439e21785329d973f3486c84f1025e3b2a872c2430401438e29e854113053d9e01d8f66a1c31ad427f856309c9437e0418fb6a1bb100c66250db996e319c2ea8ccaa1b33f3427a50d78d2613d274fc4091d3d43560ea81e884ff09fc0ff44eb879e13aa75dc6eb05ba3aea869c2631e61434638c89c09e2f3c5c15650cf81ce02b2866c7550ec1432e0f08eaaa193196c38550c78f560bda862c2331ec5430e1c084b0a1830b7485985fca17f1d143ac50bd84c63d22221c421088542ee5318b6703ce27f285cc64d070a1bea85bc21b066542d6551847f153d42ce3168f48a163193437d50af85ba1a52856c6ad0d2942ae55c871b158942a632690a787161bea681c65b1a05429633086cb07ce1782851c41b0c0942860f386a10b91427e1658f9e8c3318641aa509d867a0b5477f509b8e322ae284cc33d20e9425e19e83a6a0770dfc81d50958d4e1bea849c64d20af1a9437d48498702415c42486faa1231b24772508f8d4e0e2437d508d85be087a845c60d06a5422630686f2a10f0964156508583ce0bd27e7c2d71f9e3c227fdc6ab1ff541661b9816320b1420e38b90649e471c44389868b1e4542061b989c2a0ff1b2c34a5031891610a43309030a0fb1aac2e6507b8c2a1482836c69f0c8241b283cc63f15d941de1be87130c5a3c2283ac37d074d41ce15e83a8a03f1a7c80f50718d7a1adc5c54f158c7e3c52837c6cb0bc541b61bb86f2a0d716e43608f9ea0d31c6438e8b8aa0cf419c38e871716e5419e5c590658e322dba761c65d1d85418e1348f3aa0c3108c2108ad29d671aa4759505f84c640ba39ec73d109d41761d884d2a0b70b3c1a750599dce0d3a3d7c7af14de0dac56347af86f20dcc524467d8f5e19f2424c61d0c4a212282bc67f0d0a3c8c38a5055945a28f438e8a3ea0a7414c1bc8375140d414e537837b13ad41464e0871d137d413e20d8602a09b01cc1e6504b89561342824c3e30055411e03784a0a08b0b5c18450438eaa1cca820c1fb0c92))) (q (q (ReplayFast.packedGroup 6 0x14ca890c21b224142de36690b68127024c0438454a5070a3490082a6a5030a349009086a4ff012402381b690a32144319852ea4fb180c2e7527b9bda01e420a81fd0b9d49e606381b49bdb174c6f681fc9ea719a47a952778842186c4148f751012217293ac087015549ce126840f0c09449e33f9126a4e3098c7844f35818211ca16dc69305b63cd429944bb8a5a14bc25d926f886a00aa936c4b9086614aa935c1f303bd124e24a8492a4d3094c32b91a78dc6469a933c63b0b6e079c127837510561e5475552658bda1eca931ce9921f6498620783e8a4bf12cc7dc5003884214f4801525b8dc6108441486510e2944fe36f865b04a60e5441487c510120d5433d85269a3b025c1ba8d1c811302ac044913ea493193412e8f38a25f0b341b4912e8b931a843e287c30e921eac2e486d505e9491e19a83a4800b04fc0024f6182923d82785c13f1e151cd61168734800301140004c35884230d2922c403249144ae20392469f2f03ec7cb510d9e7e44aa3eac3f90fa92aa62c091da852304ec1484aa795522a9a827c24d209d416620d910c9d2b150482c4e679d2a399a786c02f1e1948f6167925aa453101c92251f7828248f27c7c0491f1d47a612492288107034c04151bd81ae46f28f2c0d323d10f5620083d4a3bf04f48ef50d5844e43528d0c1472341457e01a915ea3b3038c8ec510f827e443a3a5c0cd0e95447e116911e83d308c40f450e38a72438a839c37f20e513be0a884eea363106476e519b82b647da2ebc6550bad02e606680b884ff090c13f483f827220fa40fc6e3103d1e8606882b923361e82894c08523c9410611d9128811f038c047502781be46c2355c6ab20811bfe32586fe9e23102481341d783ae3c42787c4091e1d3c0601c8f00a4bb19a406382b0a4b709441c9834ca4670b6c91952598ae6149292bc7c906a5495624e870aa2730b5419e9138a4a71b342f44865952a2b1c1c88a3e8a0b092443244ef89de04d2280c50100b21412928c0eb0159493e35485d0a0fb07f483e81fea49b08b42e281d503d502ee22f80baa497188c23b52498b06117c24152478472052439b524582921b64284524381d243ca920cea1090548fe316863308f548f61788116a47703ac22690ec901f1d1440752398c3a18b414447a78f4e1dea91bc0e501913b861258ee0a46b03c412582c6a3ff03ac8ff523385b200aa918c24b0c0948be078849a9f1f05347c750398dd640e239ed01f05961cf2916c5bf0b7a1a3c34384f12457102c1f55229848a0e741435107899e13343568ef2855f01cc88342a7855e18b415347018c8a1c02913c2dd2075489616e90049e0f0cf4783522386d60d3a910c0e721e7021c7764109827243ca083c109020d487e03f921e9d63191c758521f819a026a2bbc57d0a3a15da90ec1d50415486e00c801102ae105c03d5219881a01ea041c08323d1485e8cb8ea6a42b1b4c28451bf81d646fa148c17b03850a1e1438625052143de3b483d68fab0ebc87b87d5078144ae012821d043e0b8489550f1839643c43bb521382ba0d1a8f0d1e10781484622880a8a41f1d547cc520d8102026a8edc13f23b53e5e09d8f970249482e126807aa41303347db520782ba3bd2902c75524071ddc0e551db81ee476a900c08501be02a28ffc44b015147f60e983a8a3f70ebc27183d2a3f312b429651f7882e16a428c51f5808a43fa8f9c011003201ea8f8c00f002e01ea8f7c3f708b6120a878cf9321e10ece1d983cca3db19842f14f99827e3e628f5c2ff1de1001601781cb0eee1de43aa8737000a044a7b0c5091ec20cea8aac23b22a947a622e8fb6a38300bc8e043d5875e17541ea51e78ab63f6a8f2c0df1dd9478e25584fa87eb0fd41d783d3077a47863e987dc88db11b42378634a3bf137c09251bd84da027213cc02907c6087a115c22b237909ce139860d04f11cd602183fb0baa1cd43c9820ea18b00c409e8041080e43128eec22703aa07b2151c24d048a173a000c7cf1ec600041e9408f811e0a8c06451db83263c2e0e18f0b02253b860788ee0a3b30a9410f80210191475e04180b49087210c670817f19d1429e3268681214d4756144828f01d202a28e9c4df181d444606a9110a3a3332c2c38cd0a39f023479751cd98461674610515fa372457a197c04900960cba176c2ed189231fc1798be4a397033c5e751c98d1e1a041dd84d2a38f136c5a14a538baa294a8e2c13901ee048a8dec313067132ce2dd8a66995b32b465983fd19893eee8de8fbb18b1435617990d4a387051c09f8beea3833d8c3ac81128133020404c50e58b76170487242eda3822f9c1768bdea3830bbc1788c4aa37f113405451bd846608b46224cad880a100465651bba37606440bf8bdaa3772f9c0bd8c1a9367035406d8bac935b26b44d950f18eaa43c24c2c9870bda26128d7d1af174e063c5f351af832246ba8dcc01700be02a28dbd187185146ae313862f08e246ac5f94301860226ba8daccc50b3a332a8d9c043007e2f0a8d8c085019146be0ca8b9298b7316c63e822918d9316e11b822d18b546b65f7859d17d946ae2de8bf517da2f845f5845b0baa2c828d4cc3b02f630828d3c8290f8a0d4a8d2c29717ad468e0c98c0aa34304ec09f8c0922d22fba8cfc5a70df13ec60928fb10a05461e8c389bea33b1ff428451698296) (ReplayFast.packedGroup 6 0x1ab4256895512b214ac8fc86230c6610d40b091d506aa07840f981fb0c1a49bc5bd80ff0d32172c1dd84d493af45dc98b470593ae1a9c85487050e3627e44d8836f13f9275e382871b13f2298c1b589b093ab27544eb836b12d527561b4836f12e51c1638d860913aa406c353908f2152192c8f389fd169a26c4576923d0f921c1280dc71b203627e476089fca0371824771871b059e48f44fc8a630b922d9a4fcc60923cd275630489718d4a406a304c71b0c1125b606382bd0cd2421a307c1d324f11826304870325fe183c38b860906ce0e4c35b82cf12e20e1c75a8a0716ba27044b681630f8a1f0c3e3861110463e8c3968b450956142c8a08b830b724bdc51f928d13aa2bda308cf7510ce1f1c39684a50ae21c2c308852892db0d9c91e838713f225b28bbc50b03a616ba307c7170c122dc438b860912e23ad45ae8a6f0d360cdc1b383930d6e0b3c3718349071e27040b1834f0f8a1f0c4118fa30636081c3078b450956142c8bb9141170545de304871707260b3c97b8a3f04b20af433482a88c1f3dd443387c3094a15c43078f9e92e3182438b836707261adc16789c10a5b1c5c592852d12e22d72296c71703a612b42a6852d0b5e0584285834f1d5e4c5a52ec4ab0a1613cc27a867f0d963c3c269497192e24c624f3c4ab13cd29362aa91f893cf142c8a0497190be058c8bb47058a7e058c21089710cee149a304c71b06ce0e2c1c486090cde1a6434d89e70aaa156c38249e7a03a299a304c38b0e360d9c816860913ce19dc5a689fd136248f47ea87c715da1cb44eac53f12e3058c12886e30842190c94c4705859e25c44ea8a5d1faa058c128923d149a1f1c29f84210c861cb438291a693cf182433b84a307120d9c1c982cf13ce0cdc7ea855b0d4a3c6480e8637254627dc4b584a502c627bc1a7850b0f8613443d592c6a5470e4c3718251247a4b8c3e38b5513722bcc39681630a7e108494cc70524ed279e371897313ae297c7ea8f1902c6094491e8a4f0c6e1f1c29f842124ee1cb4382c7050a49182638d83930d6e0b3c3048b4d13623f540b1929915d9182635b8367059e0e4c304838925463f542ad901d263e27dc4b589e702c64a6298fc393247a4b8c3e38b5513722bcc396931d82c64a3a951c97314be3f540b18a4f25334a64947c53f251d0ade0b192a2845308a415b531b87ce13ea2e4c1e70c7a17224fcc39320b648f40b189f8a63319642b9870aa62f2d1459293158cb215d4385531386920e3a986c65b26194c4698783aca06740cc3e3530f80e201bc1a3428184f60a0431a530d8cb22892985c2bd23f943d62dc90f50f6541fe27e85b285b712cc37486cb20fe0b6c2785309829604d2983c253069941fe2de907ea5f74bec37c434d869a3dbe7b786f2a60b1eac17a52898c5a4a22981c06f058d4c061f083b8a5ff419c5b852fd8cb22c6a863d0c710a9449615e9124a5071934941431f836e081c090831e85b70b6416d83e51dad41fe259907ea5f71a0c29552f986de48f2941c2bd250541ee10487c31f460c6a0e3c855109e3e7c401907a838b071402881c6a5ef1adc10487b325eb1b5418d50899d5a1ca4844834ca5e7053c09a449988321262892c2592249183e307870aa5e310ac2ab8f12a53f107c94f4f3382ee3ccc7a352ef8a664256315871287070e0c784862521294af636692bca5db0acc19a83aaa5d70e2477152e986d60dbc4ea52e78c7a4b8a972cf530c660ab2971c2cd06d244bc0f385c8a0271b7c2dc865320254b8635386fca5bf3c0419452dd85aa0cf419552b588464ad296dc0c7036d49be936926f0a5520ae2dc882aa5b317b485052d78e421f741e9527d859a094c1a9512184b20af4890527b83fa49ec93e51d9847a4762934c5b924d14b5611e82c69d7f1a042dd8f01060d0b8636784b31d7d0b7e16f82e0871b1a9c326838d0df54b4e3638694a5a300e401b830ca59f3d243458714a59b08242ed423b8476087a24ec49d1eb54b2e0db81b3011a0322964c5b9084620aa6c9c1631b254a4e0bb9292a5131b1c7a54e0d833633d26dad2891c45174e01d80390ba534de69b8e0d031e36d2963c10d05ed4b162dc8655084620a2961c6cd0655384e34382dd1e6205cc709816f1e5d4b0616d92bf8c5e1a5216dc2d905b54af633085e0a57748cc34a43bf8b8a0efa95ccfab243d4ade0c18d16a51b122c94650158c7e197480a52b58cba20a23c8c04b009a17a2105c20b0f221d92959c42108814ac67ce81c2a54316e495052af886a10cc919802b03e60c1a956c0bf01e520ae32a882aa55704cc0d943c380520f0c6f642e185c200aa954c08702f149ce87d92731d314a9e06d8f96a54b200c29352a38a4e18547cf528384b24a0c94081d705114a8635f8f9ea4d70b6493552998dc6201c4068f9f1eea185c1aa511b8e6e446a935c25b24d510a62149298a13f104c2d64e07891610a422a4daf8d6e427a13ac0970c8609d2698cdaf1a62063c703529f8c8620a294ec19b033a381a94dc4230a514a66245847690a7214c79983628a5f14b429786930c660d8a94bcb89252b2dec2f68b82a5273d2431686330e2a1a24299529183220654679528f8842149a946c4291ea54a2e07480ac9d0710543024d399a723a0c0c9819719d54a2602683e500554a1e16e872b1f9208fc10f52858c56)) (q (ReplayFast.packedGroup 6 0x26fc6998e09012e065c57a85591cf539de0d4853b0ace39ec6998e09031e36c4263859f1ced1bbe51e8a93072e1c4c5c54673811e0ea2336c46116b61bbc7ef8b2320e21b743368feb147919b633793210f8a1c4443386c91525118637790710cde19b436e8951129a19cc87e9147248e2a4c562870f1fd61f145c08a3d0f3a208c32b82090722094c2ed829f08c220a41e780af16461074332847a8ce71bbc34f8a6d0d3a2de483886730cde2e2c83385531d6a15348fc8af516464bec0b0841f0cb22b148d3825104a628148928a3ca48f25444a690fd228e2a4c5628feb10ce28f2838c69f14da1a745bc86410c7e28147598af48c232e2c83886bb152604cc5a1452d8ae21294308852d06aa217c309870a8ca31c3c5c08feb0e261c4487e8a3d0c561944332868b0d121abc3638a9316462d0c1048f251042209c75687290e5e1edc7938ac5109241dc81d8b8914da28144df906d0a8214d42958b5a9e4f0e441678f2710ce0c6c1598367248d4d463888b8aa69f148c29284a508464d365a18fd716454a6e252929aa697102c1f65349895a14ca792c6bf1e494aee35686e90c5e10d495d52bf8dd24afc29952c18d5a1ba425986c725823cb283dc6c120f519ee320837104a2149c29286710cf61c241a653478cee19bc33a867916394d162de85bb0c014ace31f853d25654d0e128836f1d554d061c686c90d5a0e2419e92dd060e3b8c780531b86e2190412887c710b215040b186f30ce60d4a930c6730de53efe19e931a9ee717a42f183b524c10a761c8886704123efc14e425984b23dca99fc24d068d4cf63569041043a08fc1834247848e07fa835c2e304ce3d2228fc5b920d6147c414533b85ba1ab419e837d060d4ce607682c69c4f079c7134f258caa3c9299bc433077149662119258a66b152431f901e9ee7199c7b95333810e00aa998c38b1fb50be60f0810d05f14cbe0d9808d036d4cb63568039006e0c2a7d2cb0f1f494c5678085e9262a178a972c2d525c944ce35685fd0c4e44ca942d2850e293b0e2db8ec2a6570df41b147a38d0619fc289812b09e913a609084e887cf19841f387a3035a11ea543c1f3150d391e1048e46a65304843f98f5ea64f2a540f98ac69d8718f476153258d0619fc27847b9828a072c3dc83389a07094c681532384a2205a990c25325693ba62a083731dd14c7e2b98ec6a6370e1c1d24a2986e60e4c514531786fa44f280ac54920294126330821908ee11c40629048a62b103c1238604a60b0df41af52e5867a1caa92ac57124aa20d2905c66508e140462388f87881a0fb276dc419241530d629f8643012e30d2217c42f1db53d062a092a29d9f12b47c3412982520d041964ea3818e3d4c76c848f07d9211e7a08ea2906f1aa42e7479f82661b3c33480c71d9e06dc423879f042a08447ce90d9226e13d404883dd0d260ab441b832c9f3b056c03d840d082e11ca3cfc79f09f249741f0826505bd211e063866901de03b497244b788324042150c4b702f1009628584ab108d0086010802502f1076e11e81db0542087205ac07f0169110e209803b008e038c28244418506490a148c0cf05223e748eb43fd8842190c04b844107fa110a97dc17723f14bce2a691f90b5a4b8e0a98ef2905b20b43d952d98dc220c42529018a5930dd440e4d238bda082469152c7a0da0ddc0f3930510a94a8e252856f1eb53dbe2a691f883471f143e387e70e5a1dcc2a2816308423dbc292858b0345456e0b1853b0aca456a221c53f08854a7e2b78f14a53b03dc8e05299884220a2937c63d25b13afe3488ebea4931b8496443bf88020efa922c18f25390f0e32383c2a47b034c92240bb81a602ea892c3872249488e35d93149c2718c470950a18c7a42821c2c38524913bbe777807b008e11ca39ec69f0e7947f603886049edf108429b8440903b18f485081e7103928ee2f68b7c94533dbc82d4a25945228ec1e88a24a3ab3fac80b871303a618ac332871107520e9c344853302e24bcc8bbd2cb01c606da89ac36b06de276a754cea91c3e367c0ce8d18a0f70b3c83d88669057154441586f925f619fc31587149057187431187150d1214aa3f2cecd10561f92866c387261540c638887130cfe155e30e86fa885710ac325855725f5406e403880d1f3e3dd430b83529f2b0da450749f980ee27e2353c6a7226919167ca881e8ba719142e94fc18e623aaa7d8c0c71db10cc61c4833093f301bc24d49d78722284a433c2cf1f81218e07b90cc8f471b2c98d43b187620f32296cead100a14b22e6c6a90b9903ce06080f28e0b12b487346198cb24a7a15ac7a30569182609e8fb083f71ab426684d1078e07ea2e5c163244514b630c8528893b4c642b9849c83e71c1438d870303e64bfa0fdc11d00f507ce38287170c120e4c16789c103e62d740b181fb15ee14b438b86b70f8a1f0c7ba861110463e8c4338b4526322c948188b8325ee4a3451f41fb82c61c1438b860903f614b697c881f140e4c2c51f41fb8a7e10840b187170e0a25544ac860907261adc16787c50f861f1c7ba861110463e8c3968867168a149c98c84a3164a142c8a081d3170616cc97b848f147e47f406381b702563fb20f9c7050e2e0e4c35b854d1d6a275c431885f0e923ab42a987050e2e270416786b707263ad4296836f140e0d243d7854d0c12) (ReplayFast.packedGroup 6 0x2b144df846f02c23b248358a050c820dec7aa90c10e1e28f45498b810446093c1048e3f06fa0c6c5368855109e1a7c212446f84ba05c44df853b269d0d6e12e8171137e14ec0b1915b16463f5c8c08b4284bb26fc1ad8ac502c605c45c5856720d22e2412e880d1eea11bc38384a30a270d9c1c58389140a40fc53644a3937e058c3708ee316f216dc7608a0506de094431e835324ee0b3457a912d14d911be4df816306c228141c68a6d059a172a1b0c36f20790d6e4df817106b641a45c483811dc62de48a78383070a29b4502820306ea389a1adcb8b06b628f41cb8a9305ba05c48348b890d4a3b121adc1711716159c4df905f04c629b41b0846f200a489479d868515260d6c8348b891dc63ce4854825d16f2192c3248a051012079c57a82b306ea1e5c04b827288df11bc0b8436182e205841b0846f87021c645c4425d82e226fc29d852508420972213cf911e491096370870f170249245918fd715622d0c54982cb094a4a821a7d06902e10c6e1b3838106fa0dfc5c48a6d140a26fc320869f0a821bca169c66d0de50a7632b829c82e32dbc0b889be84bb3f5457a4171863605c45ad825d158a058c1698a05069e2bd4210853f084a2e241b9863f084e28f44b682bd164615cc77490030d3e0e4c5368fbf1525109e1ca9347227d10960b88b5b08420974562838b1dc64c2c5bc8a3d0b6e18ec89f434f85a628141a78b8907163ae21a7c2d3140a05c45ad825d158a058c2a08373069e0e4c1ca8a93147a4a3415e8b230ae64964773872d10b23efc53682cd06a3422c80f434f84ba2b14212880d0e5a3dd442c8351069e1834930442582e22d6c0e992591646107624583e78ab216c2169c17116b60974562816305a62e242a0864126361cb492c8b2307ce2bd49468a3d072a3f7434e8f5116f10f9e98d872d0a82058c210867a85a70b4c536831f8712479a169cfd515ea09441b7817116b6058c16683530f8a1e5c2ad8eab203a079c5bc42d184a20dbc370931d0c8619dc93b425d82e22d6c168841d17160b4c51e825d164626fc0e983e7244e281412785730dc21504320909914da41b442b884f256a200c33b8f5a84bb26fc168841d17160b740b88b5b063e3cc41af825d06ce28140e990c3260a4aac0d98b8914da2d0c09086110a821a7c83685711e2a215457a87f3091641fc7af431f863e0f9e7ac8b88863f0b449138a0503a6058420e8b8b02e22d6c2a08641063e2d0c41a872d10b2426480f8a6c863f009416842d385a210745c5817116b625444a6922521a605844df838120be489c5c48a6d140a1504836884f100620d492c8b430f3e2c8a168c2d105a63fac5c542d385a23d645c481d304c605c45ad8951129a26fc1698361200a453c0b0816f02e60f9c0158b23085a1f0433480c724ba11ec15f83e31d390b4e7ac8b8902e22d6c4df854115260b441698a6d03a60b2c131837f140a41b44278803063e109459192a324b22d0c0b0850b1e9206d42d785b31e0a02fc2ac840b09351096536817116b626fc1bf8a050c820de40e9869f251a49e457a81610e12400a18fc84f10b621547d186bd02e22d6c98c8b23018e0c7c92e42d3a0be0b4618d82d11712074c1c083a707520e0c1c282d2863719445c542d185a226fa169c249261e0b1a168ca3d15260e5c32d86bd02e22d6c2a082d10ce21a7434f849d16f229b459182d712a225341be902f260a453c3198269206a05840b7925500562d0c1f083c507710b460b88b5b0a8228f454983970cb61af43708951129e25344a581d306364c643858b230ae22d0c2378a050c82093c230885710aa208c4f38b810b721ecc104851f1052176c16882d3084a109c1fd92d688df074c1bf903b1d9240dc8a783a9074e1a2c0b982c31d96144c1a3431b8a820e5c35e86eb10c2217c7d188050e521184502825d06fe40ec7649037074e0b240b08a6d066a0c6c92c9335203e08245918af50c6e3bdc5c044618c820dec37941718a9a154c8fc8177158a05844df846f17162bd40b8902d171218fc2a480251526118451441719d6a2d0c57a91f902ee2b140ba8171137e11bc5c58b230aea40b45c483730a9239ec25181d30b5e16c420b8517070e126c08f80eb1d51128e57a89bf140a025c0558d4288df4254767441d8e061b249a8435b86b6031c59181a9035a05840bb89bf16b619445c583e717120e048028685229e417c53690b91dc60ea45028b7904060a941ba81e71b850f9e82f8a6d0a824964396907310b241b4502435b835206b451e835b15260e5c1c88b8b158a1c4c3168665205e0f769659177261e0eaa1adca3d06b60f74562839521fa2e2a1eec62d035a05840bb82dd244e18a481789bf16b628145c48a6d0a8241b4427880307ba3d5c1968b430d9220d45c543dd92a2253419f834121fa2e2c92c883516462d0c060846f00f644dc288906486b728f40d68161129a17f45c58395158a05dc16e9227137e2d6c502835b205e44ec5368b890a8241b4427880324b220d45918b4301821b3c39584f902523bd41ee84fb226e128c20b8527083a11c21add227140a26fc0d481ad04ce0d641ad837514da0cf499d915107460ca4121821e86b7098c12e8a0506b6099c319862d011a25444a6913d035226fc8948b5b0ce61bbc5588b8b1cee2dbc838857116863f341f39286a0e3)))) (q (q (q (ReplayFast.packedGroup 6 0x310a4dfc16f02e63cba4b3c61f1e311b6e5be86db14e11e664eb8a4a896f16ec2de84b684ef1e6413b495f8836256a48ec91d031e05f45ed495b84964d124a8c5bb0b821fba4a7c0970ee10dde7d6837706e2292a4a5c5bb0b7a09344a5494da15a0f324a5c4150c0124e65ce8c2f04da30aa494c1ff05fa0a32493cc13182e09b45cc491d9bba2f7248dcc7918aa09b45d848e9846208d462348ab88960f32430ccb90b2e32d2276c5bd0b7e13b41f6485b8ab20f3240ecc371855176635f85d89037037c03d480f84823cfa192c5bb0b7a01cc192427d8b76170413e87ef848607fa36dc1e714110cae62a85c5195d0aee347868103cb104c268414d800e443a05fc5bb16fa16f45c286310c3e17040a680bf1e9a2b240f283ad067e0cf415d82010fdd07960f28631017e3d3456485bb16fa16f45c286910b821a0415f82bd03fe282415d830714e20da47de41e58c6202fc7a68ac90b762df42de8b850d0e1a442e081e514120aec8b2832a85770cd419e825d14e21a642f68369059a20720f2c8530c6202fc7a68ac90b762df42de8b850d0e429c1618b8d1e7e4b74538825d06da17b464c40bf8b7a16ec2fd8367029a16ec5be895b12be25742de8b850d2202fc19a833d101e0e6c12e89af14e21acc34c85ed18b2079463e81e701b2282481d90a71592270c5c682cd22e618e429a86f30aca215c42a810f0e92206c15d85c707fe1b6a05fc851017e01e42068417082616ec5be896112ba16f45c286870c4e18bc31886910e5645ec1958b47025a3cfc79780c3055a11d415e8b271e020f446278cbd0b8a32aa428d18904b91ece08291ce817f25844ae86870c4e18c434887b310a23cfc196815100f63fb405f82ac90a31a1c348832a8f6705343438691065608f41d5414d8b762df44b0895d0b7a2e1434386910376203c428839f065a0cac0a6885304ba17b442d8861042229040d587b290c3189c3188f171e7d216e1cf86270c6201e479f81ab0559214e2dd85bd0bf5214612e86311e9a2b242dd8b7d0b7a2e1430f86810bda17ec423cc990df642045c6480f8b762df42de8b850c62187c19e85fb04ba26bc53885ed18b2310c0f3839d07421fbe1448a088f672f5c654829918f91e8e8d28c6c8f3f105c24f470788324d12377c25d0e3a4a5233dc4ab0a161a9480646738d5a4b447e745cb804a172a338c603209e10642d945cb8b96384c2d6866da02e19163228651a0ce2e32322c25d0c6b1c6c97f461184d205cc798460d882e3dfa2e7c61d2495172e30686110b9604cc16e90b71fca01a4033806d1f923d5c11f905f244e173c31489471136232c4b288ab127215048368fb324dd18a638b871902e118362e592251fca0e044b3860d12c518462e592251fca0b747a3891d0c220e0448d46118e2e24622e7c039007601b4807924e8b97004c7e48f57047e087c38785cb0b9e18444b3871d004a24a2308c7170c1b1c6c01289268b9f172c7ab80131f9208fc10f870f12c6259438c802516dd172e7ab8fc9047e3cfc2d6c4ab0d4a3aea2b6c4ab1e9d159686386f28aa31b1c25983b28a67197c36287908a5f103420b84708a4b3d4c9a58fb0897749b476b84ba88df12944108825100a1fd4951859109c911a60ce809b101e152a233c23f043910d616b931683eb07d42b58571169907d659c8567165d05b6233816d03ea10d4234846f12aa25648a3446f870205dc297855108de15ac485890d10a511be490892510a510d621a896112ba3cca21ac4b3084a05dc8738a4d16e215b4592442582ee3dba1d9c049009a13ea16dc90111fe00aa0fac46708de05b40bb8719229221448a3854d124105b62338ac90a4a2b1c84d854d11d223942338ac91d6a2a8c2ba8aab076649b40b68ed71e2610d431786330c4612cc28586a9099a1344212923305b607d40ef88470b9d1096285925f0dd245a477992f309e601bc21243b382da12cc78988e911ca142c29983b3099a1e8c88343b38a1605b492f84b3076601dc2048ef3264a1342299c50b02da497c2598f130d5a0b6c26683b31e1e104427981a70b5914962338ac90a4a2aac2ba842f1545149629286a50aa23fbc789452588ce42ac564451f8e360972289cfdf1635119e251897d0e221b1c2338aab0a261c3c2518ac30ad22ae47dc882b153e2b1c31f85490e2209743648feb0d2e29e48ea8a1d06ce082437987ef1e49144e3448710894705dc949868b0d264a12237cac908d325844ae914688cf1c4438986890c56199429981771545109620584690936119c31a4361809a48621adc0e901e2444a1a7c2d726090b4e1c086fe84bb0b4c562825d16b625444a6914686370dbc04b903306c10b4e12e8b5b095a0b4c5c485551e363f5480e8fdb0c46193457a8b7906ce0e242988a05137e29b40b0825103ce3f0428942d3869e09745ad90fd15261c3c5c08feb147a082480b87110e262d0c344862b0cca14cc59181610c8a3c9212ec9bf04ba0b4c4248ac502c61094237880d1eea144c81842d397120d6c396885904ba128c1698ac506363c8a169cb43094a0d6c3968859101a3dd4403825d02e226fc29d86e102c60dcc98d8a050e1e2e042dc86bf05a619b430686391f3e205c5bc82cd152644e453644a3a02e0972212c25d084a05c21adc25d02e20d6c212c5650ac64d321adc25d06b6) (ReplayFast.packedGroup 6 0x12122bdc68f0b7616fc340841512990cc66218c3d22fe3112049c8cb0662024a0a4cccf18161b4c26f8b428127052407f84cb099200fc05786270c5e1a3c2dd85bd0b7e33246668c410a56330c23b858f0806034c7878cbb08ba024c1e6915f082a2ed4668802d087a06842418c970fda47ac8958c8a8127054c77980ff0c5e187c22a8093164640dc0bc41498996132401f85bb0b7a16fc20883cd086e112c2bd8f0f199233345da8c41197600b403f80cd0342054c1fc8c971de647ac1818c8b18ae052411887370e8646f41cf8c7a8af702bc26486870c4e18bc34785bd11f63102198c8cb0996132405786870c4e18bc34785bd066230fc2bd880f11f711ec0d384f51d3d203e2648cc70b7a3c3c9168cb908c6136c584457b8c5e132c05786270b7a11dc7878c9b09921a3c34385bd1e1e13c407f803b0b76187c2df8cc71972136c5828b0711f23cbc04983cd082a333c2f68b0a866303fc46586870c4e18bc34785350a560cc48b08087009a0ecc8ff817908e2326c7a588f911f615c405f43318a6a232c26485bb0c3e16fc6588411079a0cc470385af245a18bc34785350a561a1c313861f0d02467c38a80bf1efa150458986870c4e1c5405f848d8aea2cba198c411099216f42468f0f0662118c61c80ef093d123620885bb0b7e0f34264803f015e00ec34386270c5e1a3c318861f0b7a11ec246804d1d3e136427a814b22d201ec11281a7187a2e742bd802d019a068461991eb060630c40a48739080e310c770880f185e0a2c49c82ab185a0a5c4e743318c5e1a3c29a852b01fe48b42a3857b0662408c61e45478d0e189c7d38a1e866318bc34785350a56187c2a3853b066132c6317868f0a6a14ac46584c9015e189c30f85bd08ee11547878c9b195e2b442bd857d197d2b46568853f162132be29a85aa9937117c2318cb498ff10342764c458da605c261bc6870d1e012402684f6978b43148ce47a185321e825c4c157082e1462577c5bb0b7a46624d4c0fd1e5d263687189a9131926162dd85bd130926d62cb8197130526a629d853f15dd263687189b50a6e26324c0c44d24a1150e4d4854313012b9e2a2854715cd2cce30f915c965b2cb44cb854716652d6e27684cc86630cc458b4af58d1e1a042664ad9808e32ba560c5bd0b7e4d2a535c9ed012e2b6252dc5c10b7e00d49994a57847a0a9479f4a3b846e47d251bc6270e29287e38a80be9427036c0e149c9808608b43994947873e1bea184c6910d0209f418490e491af021405348cb99361a1c3138cb10e2a22e638480be901f189c31882ad101d211e06780d917891e6612e871b16cd1c1e3148b7a8483090438346db8bda09721bbcbff01fa2f8a05fc5bd0b8202fc3cc83770db622e411089c900d6235c75f46db86ee1e6450f8e771c2630dc42386270c621a44103831906260ac45ad8c01035a3d221bbce13186e211c1bb820710a638fa1bbce770db6287c1a48847186e384c1bb80bf1172377431387990c620ab446583a318fe06ac18a8c029197287c36d8e77262522e64298a3b18d91e662e08e770b76287c1018e13186e02fc2de822311723114465834907222e243cc48b98b8239dc2dd8a1f0406384c61b88470626312450985bd017e22e47098c370c621a4457a82091e92251c4df48cb8b7a170405f82231cee16ec50f82031c2630dc42386310d223174622831517fa012451b8f4922d226fc5f082f1119528de3cc8a3703ce279250fce771c2630dc42380bf0d2216f42e0903b14ae088c3cc8a5b143e317419b8aca94b730dc709839114ae290251bcac1072228da52bcc371cee384c42380bf0c4e18c430f85bd0b8216fc74e8ebb057a25b484382a90516030c11089c9006a00ac03c83eb1c4e39dc7098c37108e16f45358a571476323465e831507a2303c0978a5a9d7f02fc61b8e771d3a384c4238a4b1c4f28ec7134a139712284a75dc6270c62011c02582b09d3b189c31885bd1dd643941544e7790a6211c61b85bd0b8202fc73b82231c2638fe51d8e3e9cef39dc36d88470756074c3284e77908e02fc31386310d221a046ee82bd056239dc4a88047073e0c2c8948a3b10a6310c65789c3185205f45db46db8c3e423c36d4e27991a45e418a9169181d1b6e2e090a70b76080c61b8e13108e02fc51d86db1c4d2d6e4f285bb1582211c2e0820316b6292a73bc6270c621a443408ebf060e25441544e3f991a0c4c6364e279892316418989c91889384e05f8a96986f16ec2de8a3b186d37762de85c1047a088246bc8d70096189c3188f8111af1a4446b4dc3822e01141fd9042995f00dc2e085bf011a03fc0154cab8c722df261bc5fb19512e2e0c0817b0ac92e2651b81e713a52e060c78b9e939316f42e08241044125fe4bf837906d62b324bfc9c906da25fa1bbc377159a3e5453a4b7997fa303c2ea8c0496b7079c6244b23a2c2017c8794af58722287e5618209143d211e4298681147602fc4a48c6d0c3e16f45c28a97041229045918ac9108e189c3188af49647189c3188691200a2bd61cd82a8958b28a465a4a05940a30e2558c4591e1d28ee2dd85bd04ba28ec5c24a939526101c2028cbe952743746654a6d87f60fe46654a3d8b7616fc8be4a29998a17546324a05985a175462149498b7a17048ab48d7937e42f245cc8d71292082445c49d7903a)) (q (ReplayFast.packedGroup 6 0x15ec198413d98222e7448e818b099630fa073c0931196039c09e84cb119602bc09e84d70576171c3178a3d0c4e11d42bb88cb147a130c3e68183175e2eb40b88bb48f9b232c51e84c317da2fcc5f7817188ba05c22c1cbaf175a2ed42c18fa68b8f135c26186870d1e13c22bbcbab03062faa26bca3d090f189c31785bd0aed0aee465813d147a30842618c23015e00ec34386270c5e1a3c348868d0d0211d460f845d09960aec27b8fd11f5e2fda15dcc1f0c5e232c51e862708ea00ec0248fcb025e232c51e8c210986308c613817189b6160c0b8413d815e00ec2de85c71e1e04f403283f3082a104420982bb1f9603d407e84d70af2187c31784550d021be4243814903162e545d58baf0c13137c30444d78d1e1a1c27b861f0c5e115429886810df2121c0a4818b131a2e545d58baf09be2cb20a4c68f0d0e13dc65c8149198d121e347862f0a62307c6108c25024f1174093413d8b8e18bc2dd861f0b7e0f3422a80ef027a0fe62d4849e828723ec407413d8b7a171c787868f007e02bc01d868109a2050c03182251f9603d407e83f918462e6460f813d17ed0fe6243818b172a2eac5d784df07f216443044487807e32e45d88cc7181604f601680cd07f204f47fc91de82871a3c34084d10c3e18bc2dd85bf079a115407784d70b7a171c787853100763e3c243807b23161f344678cb9198e302c26f81431206058c46e48cf809606340c58ba7172a2eac5d78ba105fe137c5d2832f062e233a3e6c68f0c5e14c401f8c231732307c6128bf707f200b406681a1027a137c60d890305fe0c0c29d8c19182608c439c44d780761a3c2dd85bf00ee01d4030806f02b6135c1e645c78c5e189c057847b0c6218bc04a803b0d0e1a3c348868d0b7a1704340804d1d3e3f2c0978ecb09923f42073c0af1196189c31785bd0176039c2bbc4771e1d039e04980e689af07ec243c68f0d020f1c268815323e6047a0a1c6310d224caa093c12715ae150456741278a7e152458b40e78c5e232c05d8627015e11d409386870d1e1a4434092bf0286039c26484cb09e2121c26b8437139e171c46585bb0b7e0f3420a80830e9a1d443fd87cd0aee331c28e857d195e2c422bbc5bb0b7a136c2c18577160a2c1c28085ed199d273e65a8cb71972160c6578ad089af1a3c34384f10d221a0495f862f0c4e02bc23a84d7196a32dc4e78ea12479135e26b85c7997e330426d851d1601135e06980830ea21fc491e91ef0afa331a243c68f0d0e13c43178627015e11d46118c1f1842309426d857d0b562c0a073c8cb028618bc05d8627015e11d409380e7007e16ec2df84870b8e104c1e68437143e307c6108bdb184a034c2be83f7033e120c60d87ed0fd61fc43c28f9b23ca00bc03e80091dda029c1358285182e304c11784d7021e017250fca1f1972330406980830ea21fc42c491ee943f061c5f68beb01a615f41fb88aba482020a2e3c6810d1e1342243c6910d021a1c34792bf1196039c31384c308a213c405690a70e2a253405f41438d221a04343868f257e02ec0738c271976330c2e38c9711562fcc0178187199a130c2288cc9015a050c85382850506158462b8c7b0af208bc24348ab984e32ec05d8cc307ee034c34886810d0e1a3c95f862f0c4e02bc23a81270992132c6648ccd0b1e273c3a887f1090610dc45549cf81a6437a455cccd198633242c785ab15a1171e0c2818d17e6132c6664127817616f422c8f0f0fbd02ee2dd85bf082222aa049c0af1196189c31785bd0126049c2e3808723fe11dc78787df0d0e171c242868f0b7a232c313862f015e021c8ff84771e1e13ec2a3852b2442429c01d80bb129628844e78a1e94431a1c242868f09f648848538bf31976067c64b844118f602bc31386310b7a329c1568299144a150451049cf8b7a232c78786870d1e13ec317852b129b18a47be494b999a32e42718c0a8177189c31780af08ee1a3c295868711f22c04586854117e233346608c0b107e1d944df874f0e2a328c55080bb11fb0e5405f45c7815e232c34386270c5e1a3c2dd861f0b7a16fc34085c70a560aec1e684d108aa16a40d38715017e203c47d845908f63a7c26c85fb11fa15fc384879921061be465486db16d923f65f88bb1181620fc03f80cd0eca1d3c7db48fb817e1a1c34785bd1e1e13ec58787418e823e9a407cbf3199a06745da45c7815e232c313862f0b7a28f423b8f0f0b8e1f7e64d8cc308ba32ea2e3c8cb098616f4787868f0d0e13c40d384dd161105c629a8b0312ce05c226ec4dd181905c63188691161a05c41b9836706ba2a8226ec5c709b6137460245c7996e138c60441718b7616f45828b07161a18e434e86f310ae1d242e385ed02e1049e04980af11961a1c313862f0d1e16f46208bdd089611dc61d8f0f01a6117c61c8127098630f48bf84f109b616cc58145478b7616fc0438451209a4842093c5bd1e1e30e45ee844b18763104317868f0a5630fc0ce857d173a151c2428bf909c6427c2de8f0f1df62f74347868109a2142c0934485809212122a3c6870d1e151c47e84fb090b041452d444b8b7616fc2088a3d079a30fc225819d1739045601785bb0b821d5c39b8115044a08bc17482011855049e2de8b070b762c1407b81390b7e0f3421b8b0b090a17b43ac876518860454093894b066e30c2242cc3b0fbe) (ReplayFast.packedGroup 6 0x10dc01d86270b82487c3a18737044a3eec1fc804b005601ec07880bc8ff316f4465841123163a7c3a2918f0b7616fc1e684370d1e1a0426880bb012600ec2e08301090e171c02380e500563c0c03e822504921dec3f5c0d901aa2e8a3bdc6351f521ccc7c9809b0e8f2ebc2c98bb08e8b29b465b8407197918d60a3813b1811171e243918f17ae2f445e98bc117222eec5e68407028e164c11980d509be1ce22cac0450086318a2c7ccc5087a2eda093c1271971160e0a38145190d121e018802d173d112e01f8093119616f41e381c305261dd43bd8f9b21be116478783f91ec600c46288083189d0fe61128f3f1f750f1e95891d68663036c8e542bb97722fac5f681e988ba3ed20a1c02f00622f7a0a0cc29198a303c95381399996474c65e4137981e0fec6024115984630a436c8c18813f16f465986db14d10266023803b0c5e16ec30f85bf0826130c0ae83cd10361152049c09311961a3c2dd85bf0d02050c5df8047022a104451e80bb01ca0f3461f8b9d086e0264621809f028209ac09c8c3d09a2164456c8301182230c40c58081026e48a209cc141188600ec318861f22da04e20a0cc430b7617040ff82450271027e08a80991886104407280bb0d221a04615814109922f74225809f1272110c618916706161b544ba409f89922f742dd85bf079a10dc5ce803b05761d643a287870142027c06b8009185e07a42218c3085772f7402386310c3e16f408491f717f230c4276815122da3bd450289688283045404c8c4301762e7451e8c3f0d1e1a042688ad91822062c8c34137a20a1fe204cc0bb173a16ec2df8411079a10dc51e8c3f0d1e1a044ad8c2f01ae04dc0a08c3d09a2164456c8c11031602643a388110a96147462041498606460a0a0c0bb0822256c09b8b9d185e035c2dd85bf079a10dc26484b717ba30c4225814101421d0c3ab811705d2460c8b341378b76170413582471271045642981151876011c01d862f0c3e17042df8c430662132420984c317ba039c61f84550b2a037c042802b01ea04dc6178443027330c436a825c826f10dc61d8c43080a16f406e84890fda1d5c0898109026e05045fc807b186213b411f8a051379045661d8047007618bc30f85c10b7e214c6218331080a13242618bdd01ce30fc22a8187033e10dc2ca8085182230cc01587b3088203d45fc8c2f0272037402081151fa5050e46583f90292121c42987eb02860aec265803b0d0e189c317868f0d221a0438a85c709e211c405f8635078e06ac0d488ab09ba4afc2c1858f11f6429c6618cc90b3629aa243c8cb07f205243f581430c4e232c42d86870e2a02fc4b3862f0d1e16ec2df8ecf0ab20f3420484f1090d216e2dd85bf082a216a3f5c1430d1e18bc295861f0d021be4429858f8d0e189c317868f057606ac38a85c709f602fc243c4710f9910c666780d3198d052646584110d1e0fe40a18a3d1dfa16ec2df83cd0d0e189c317852b086224740a487150916214c3f544318d0e189c38a8bd511722f2a0a4c8cb123a16ec2de85fb0291050e01d86870c4e18bc34786310992130c46780bb0b52163c02381ab0352121c2958715028610c479748cf88263bf426184c901ce00ec313862f0d1e16ec30f85bd08aa14ac455885317ae1bbc12e8aef0a1610a446e48ab8b8216fc455458f97722f4c0ce8b9087f3232c1fc88cf10a6466c2c7891d8d0e1a3c2de81ab09f6240e2358f0e919f214c26184c901ce00ec317861f119e115246ec6870c4e1c5405f894d17a9233e2e085bf0b1e22ae02380850056121e3478691035606a408543f990a6232c24382bb0c4e0fe431785c708e2264a407caef16dd18d634386270e2a02fc2dd85bf079a3bf42a987cc8b8f1a1c34785bd1d3e06ac27a45398812216a243c8cb0d0e189c34785bb0c3e16fc2088a3d01760f3477e84871c0e3ee440744879196104407786870d1e127c2c7846b09e205262de88cb1d3e1044077849f147a3bf42dd85bf079a189c317847b0aa606ac0a484dd090e2cc45b785391691121e34386270e2a02fc46584111dfa18d21fcc68f0b7616f42df868108b23c3c2438411147a0f3477e83f909a2214c2e38ad91eca11643438627101f48b438a87eb817e1f362dd85bd0e0e18a47be8cc919a21b4c36d8b868b8f2f445e68bd70da648b48e38bd487f30fe4243458fa30e2f5a243c8530b7a11647879187198a32f422d8cd085772f5c5e880d38da60972049c8cb0126034c15d88cb090e16f422c8f0f0b7617ec8c38577998a117465e44879196121c3478a3d0d020fe426844d7872602fa1fcc41101de11641fc4487919602ec057803b090e012407e81a71f95121e46584c90b7a1164787868f0d0e13dc20886270c3e1a0426e8487233e1c5405f8629133d121e0778459093d0aee2de84591e1e30e42318c4081a7024c46580d30b7616fc20883cd0b7a10dc05d874b0bf607968c38bb681a7232c05786270c5e121c069417182724a7209ec3231291049e66384df1815039e34785bb0b7e1a040f283cc81a711d44c94093919618bc347809301ce304409e80bb1876034c0b88c3f0a62061c5ee84c9187a163c2018127086e02dc61c845d115502de06985bd1e1e116424180b70fd5049e05d8c3b015e189c31785bb0b7e0f340398409015a11d461c90a7024d05c605d84c30996))) (q (q (ReplayFast.packedGroup 6 0x16fc1e6885303f602f4049843d028e04542de81e5005a0cbc4818893026215de2bb8faa865f024c08a83f30b7616fc4658411079a10f4429803b017a079401681fb028e1d142ca87270e6e1d0c09840bd90a61a3c34083f309a2012400c8061065e1fe418080bc8263214c1888093087a051c2dd85bf11960fcc20883cd086e045401d85bd03ca1cd404d8e9f00fa462c0988f2e83f71a3c34084d10b7617041128fbb18b60c04100917b009203c40fd4735805a026c90f800917ae2f0c39a8bcc90371a3c2dd85c110351c9e4298311012610f40a385bb0b7e232c1f98411079a10dc347868109a2045401d85c1008e03940f280d50e4e206e1128fbb03f6080205cc8530622024c21e81470b7616fc46583f308220f3421b868f0d02134408a803b0b7a03642c780b912061d1440d859503ca1c9e56c802d0e6e1c9c3a1809b00fa001c040823b222e2fda40dc8530b7a232c1f980b912061d1434786810822134456c858f0126036421e81470b7616fc1e68437022a07943d180451112223444c85ed19791e8e01685bb1b761cdc135826d0e863c049068c1281731a3c34088cb07e6104426888530b1e024c06c843d028e16ec2df83cd086e045405c889303ca15dc2f9477b8c3e381c4d84577880e15dc5eb45f3805a16ec39b8dbb0e8609ac136921f1e022f022c7c237045e08d462c8301191915de2dd85bf119610441e684370b7a1d1478784590e9502e604980d90566214c21e81470b7616fc46583f308220f3421b811518b646cc26d802d017231b45e18407257102e6049811507e616ec2df88cb08220f3421e885309b600b48d982b318b603640a3843701722f5c5e984070b263ea205cc02d0b7a487c14b87430e7e1cdc7cd8745156202e226dc6310c4e0acc1558b9117420a5c4b7443d90a61a3c34088cb07e6104426885bb0b7e0f3421b8115175e024c06a858f1f2610f40168ccb09b61d1486d8c670aee27222c7c09b243e02045e88ad9184515de5d786310c3e16f48d0858305fe0c041478c9318a609c44b444db87e604545d7843d0e8a332c65b80450126035401685bb0b7e232c20883cd086e1a3c34084d10076012c2bb8bd101ca2b6452b8c2318ee020411b809b0ef61d0c8b484db03f515de06a802d0b7a170490f87430e7e3e6c26d821f052602d226dc225047e160c8fa443d8b7616fc4658411079a10dc2de8f0f120611643a58bd0882b189c31885bd0b8208fc10f8ef501e240a21f9c115012606ec317861f08aa136c1f98cc7175e10f42da89b487e7024c26d80db119616ec2df861f022a18bc22a83cd081210541f9807701ce46140a385770a061ff43fd87790b1e284c2f98197030206645d58b99174e01147798303103517ce5d88cb9005a05f40ca8045184a32547b191eb047232222c7c09301b6232c2dd85bf0c3e18bc22a83cd082a019401d9163039515de049814709b6232c2dd85bf0c3e04543178455079a102420a83f300f201940739185007616f42bb9163199e32f42c7898707a23ed22bbc61f0c5e11542bb8239046617c42f98c89032e10f431ac985131517ce2de85c106023eec627822109be0c8c5fd45f1973e0c045d245778c3e18bc22a8577230a16ec2e085f1005a121c1808201174a0ba436c8f608aef011465c8bab0aee065c44c45f1828e036c8c2857b9ec61ff490a457799722eac0cb843d1309136e46585bb0b7e187c08a862f08aa0f34204841507e6039c0499185197e2eb46628cb5028e00b406a804509b6046439c44db847208cc642830118a1046626d8cc2822b024c465803b0176045406580db01b20cc46608c75008e021479780a71922066408c80bb0a13461c66241198af6092c08c8f66822b1a3c340811509a110c62188c2502f62fc2218c18103262f6a0a0ccc103262fb208ac853119602ec04986270c5e045456c848522c2013461b91b908ea10dc0a0843117ae04e42bb88f88863013424286351526461421885090fe220042448cbf196a301c26f85028a1300f42dd85090bda17c4435805c8a1300f42dd85bd125a21b42f9805c8863013424286351526461421887f11002142465f8bd1196e11742414431809600f42428635152646142188c5b10de0172218c4850c6a16ec2e0827f08823eec42d805d033200c46254141986e013402585bb0b7a223c445887f21b62b1409c85ed1099045646580bb10a6024c8c28115060205048b488ab0126468454991850376232c01d91730862112e2de8c2318262fdc018823300821ce426c84df1d3e307a0a0c11501260bfc0a083c7919e06040bf8c948283214c8db81150602232c05d8853012646148c38140847701244d44141919602ec5498093007617042df8ccb0282051c02480fd089600ac0428bd6822b232c05d88531526024c8c2803b0b7616f42e085bf0b0604544559187009203f4614802b010a2f5c1e3844b052609fc63e823b0f4504560498853022a10c60c08430822b214c08a825c919f30940cc8c1a915746dc8c381418126232c2de8c0f02823e5c26c8e9e90b7331c62a8bc51815100e20184831f0a140a40dc487176e2ebc5d88b9f028e164c40d40bd8126033c2de88cb23163a7c3a28635231e02ec24380bd176e2ebc5d88b9517562e7c2c984df103708cc39c40bd919602ec2438093019e16ec2df8411079a) (ReplayFast.packedGroup 6 0x32fc06d8a93037a308c02e8547175d017600080931196020451e91c317de32fc06d8031005e332c65b91f50ef204541204031822a024c4658081147a000465f80db007e0cd454985bb0b7a16fc787840908b20f342658559086e11448e18bef09062ebc018818f0fda221439b40019196020451e8093037645fc01f88cb010228f454981270172024c000843700ba04640a48147066a00c42bd41198102232c51e8a93007e049c2df85bb000210dc265805d02320f3403981490172024c0a38547240202a403e8131005e06f439b8c1f177a1d348f24131828e2fac5ed8bb9010607943a641198292024c0a388cb147a04645f6802f0e7101764658a3d01260cc490089b28003232c0408a3d012604c404088cb147a2a4c05c81270002017415a84cb17d50ad651e84cb17da116c5f9405d8102232c51e8a93007e049c0a48093028e00bc02e87f10e72122408c4241831e072a0fdc17d241900c60178031005a17c45c941498b2a04f48c740018126051c4658a3d0002052408c84830fda07963fd92148233232c51e8119196906f60bd81fa8293232c51e80930263032c19889b3010a4842000c1470a061fdc3ed800101b603641988cb518ea0f6452b8a288003140c3fe8403000232d2093c8cb010228f404985bb0b7a16fc78784091d3e11641e684d9099610dc2288559022a26cc0a38503080620045d68bed005a063c442805c8173024c0a388cb010228f42dd85bd0b7e33148da80db01723c3c2048e9f08b20f3426c8437080502e604981471196020451e91b501722edc0988cc501b62a4c65e8045005a3ea205cccbd008a024c4658081147a331406d91b5028e2a4c2658bf5005e02e201fc8cb010228f454980930b7616fc2c18149024e00fc6658cc5176e46d406d84cb08a22fd41e6802f081232f402280b98e721ccc09c8755090a3e64614403f919602040a481270126160c51e8a930b7616fc265803f190e32145d28be50b3a036c228802f079a102464180450e721ccc26f875518023e642428c18807f232c0408a3d099602e40a481270126160c549803f0102232c2658a3d0126079465f8bef175e036c2a381bd0e66483c8e641e58102232c2658a3d012606ec36c81e50b3a46b45d684510a8e48048d491cd066207ee07c91c083cb020446584cb147a024c0de8b6f01b60cc42ac9201175902e62dd85bd005e2fbc36c80b8807f232c0408149024e16ec2de803f03ca1b6449b86db128907965d78bd108a248020dec0810126232c399805d0eaa20049148bef175e3e642a38c22829306f411b8239046631bc0a48c48837b323411a823118fa31640a4c4cb0611049e08a809301aa232c0408a3d1526049c09884cb000a2fd2098c0931196063c2658bf4824f020404988cb0262049c0c784cb17c9049e4658081147a04c408a809301aa00b42c18a93024e320c0228fa88263045404985831196020451e8a93026205242658bee8293024c06a802d119616ec2df86d916de14e42658f8b008a2faa098c093031e461a093c5bb0b7e10241e685591359045604988cb010228f443a40bd9196132c040c0930d1e1a0408a84d1010202f43a3819702fa06546128c9523d604c40408093017a06f40df868f0d02232c26885bd005a065c0be8cc7199e322461284070db208e456c8bd3007e01fc895805d1ec61d3440087bb2412141c19d845905d23c3c8b48126817b0204347868109a2024c05e802d01aa065c0be8195198e309464a814715b247ac5e98c89007e04c466784070db208e47c54131812602040cb868f0d02232c1f9841109a205f46128ad917a601fc0ca8c9523d6322406a85bb0b7e0f3421b895b0482052463c8c6911d2315414b826d056a46f205ec0810d1e1a04268811501262ebc5d88147030206645cc8ba715b247ac5c8803f019e214c5d28baf0b7616f45db84070db208e47c580b992821b6c499408190a602e421e85bb0b7e232c1f98411079a045404985bd0b8202f403880f101ca07ec110808109b502f605c8093087a051c2dd85bf11960fcc20883cd086e1a3c34084d1022a16f42e081310fd602f4110822503ca0cbc225918b1d3e1d148c787a315b217ca225c093022a0fcc2dd85bf119610441e6843d0d0202e405e81e50b7a3bac24385c10442089411181310fd6051c21b868f09a200ec11d807d0186026c4498576817b04c408a81e50103316c04981150fd610f40a385bb0b7e232c1f98411079a10dc347868109a200ec2de85c1005a02f48c58e9f0e8a16543998dbb1f2609ac04d921f00fa02042258f2f023603fc1018926889716ec2e08063008e07fc2e34131817210f408a85bb0b7a37742258049009a30dc447888b10fe2de409c84df0bde04c45d5444b8172377446583f3082216ec2df83cd022a00ec40d81e5026302e46ee8093087a051c2dd85bf11960fcc20883cd086e1a3c34084d1022a16f401680d5017a462c74f87450b2a1ccc6dd8f9304d6026c90f89510102171c56c8c251852164c22540bd812603540168147119600ec11d807d01363e4c3bb81c30b26333c6348407139102e621e868f0d02232c1f9841109a216ec2df83cd022a024c01d86870d22214c05c80bd03f6079406a8131065e08f4781807b02960cb2197d18718f907ee078849518f2164c4d84131919600ec1f984110b76)) (q (ReplayFast.packedGroup 6 0xc5c980d5005a104c30f84c301ce18bc22a895b17ea03c401f84370076110c2828bb9009200f4026921f17b22fac3a1813b21fd000e46580010826132402b895b01261a44340800301aa033c5db8b9108860c241858ba5173e0bc404f4003807e000c049813f00b60702001c05b1196000426184c901ce015c01f85bd024e03dc0018bab0ef63c3a001c12701ee02dc049813f0106232c00084130c3e130c26480e70c5e015c22a895b007e10dc01d805d243e026c03e8003000e47040988aa9026e01242768f2f020a307a09bc5bd026e240c5dd413191962f542de89031975049e04188cb0002104c26184c901ce015c4ad803f086e024c01d8bb700ba487c6148bd7008e1ecc08cccd11552303a07bc045012604fc017861f1196000426184c901ce18bc02b845501e200fc21b841300760fec05b81710e6647043aa8007022e026c1748b9521ca01245cf850523ee2e9205bc61f1196000426184c901ce18bc02b845501e2104c01d8239046608b405b8ba5240e2e8205bc8cb0002104c26184c901ce256c01f84370126487c888826b12a23eec52b8bc08107232c000841309861324073805712b600fc21b809317e22ec466780b7027e035465c804507f6020c90f809b22222f4c003826b14ae47044a88fba8107232c00084c30992015c0498bb101aa2fc409f805b007e070202dc0571196000426184c901ce10dc049805901022ec406a80b71972020c02d8c24816f232c00084c300ae2ec430f84c901ce18bc22a803f086e16f4787890308b21d2c5e940838126232c00084c300ae02045d880d508261324073895b199e016409f802f007e10dc1fd808317a6487c3a18f930eae47d44e48109047231a4605813d1911020e46580010986104c02b895b0102333c5d88059012600ec0238a570f6631a488a8c0a81031664049405d81aa016e7cc90bf03f50166465800109861324049859917e1015e02b88cb0002130c04980f70126232c05d805700ba000202bc0570882232c05d803f0002130c26480e7086e024c02c80db19822fb46108f990eba20442a5851d1985016602b8441119602ec01f80010986132407384370126016c5f68bdb01022ee404187511f361fc43ba81c300b2120c05b845d17d5020e4658001099216f404190df15622faa040c5c10b7609fc46580010992016c5ef80bb17da015c2208143007e104c049803b0d1e1a44023808514ae110c7978be117ca042c0218227028a13b45f583f72235016e465803f012600ec02d8047010a3cbc07a8f0a80b7015c22080e90b8216ec13f88cb017600fc0008413012600ec02d8505024e020408a8bf70b8216ec13f88cb00021324074803b0826141402b8441232a02ec61086910d020c2c313862f0b7a0544276807b08ea092c11e8c15183e30a422e8a52822b03e47854081812604fc465800108262f1c5de8bcf17822eec11884ed179a01141fb81bc80b7024c09f8049009a045408c88cb0002130c26480e7086e024c6028bbb07ee07a202bc0e90b8216ec13f88cb017600fc00084130992024c01d86270c5e1a44340830d00ae016c2218505066201240268475010204540938c0517762fec601845d05e622fa093c093023304fc9028108822b024c19888cb0002130c66091db180d02063178627009a11d4025803d0092024c198813f1196000426486810d220c3426185bd10c202046288c91180e0bcc43188c707a222fa040c8cb0002130c049859707ee31546058c69044e05c202dc09311960004261805b010203de2cb80bd8b163332040c0931196000402d80bb00bb130c2cc8cc080b7232c0008057007e024c09f85c10b7609fc26482ed022e1d6c3de80bb00b6014c06d8331190a295c19c8c650626327a02dc8cb0002015c01f8093027e17042dd827f09920bb4902811680af232c00084c90b8216ec13f814301d202ec01f84c30826024c01d8bf117da165c06d805700920544276850500f62fac5f28225008a0fdc0a28fa880af024c4658001099202ec5f680db09862fc42cb85c10b7609fc5ef803f17b2015c8bd82ed17ca37741188be1062e1ee202bc0930276232c00084c901762fb42618bf10b2e03a401f80e7086e104c01d84430a0a01345f583f7057500fe46580010986132404991710062110401f8bf103322f9a01fc8cb0002130c049819303223252018c8cb0002130c26484310125000642980930b76170400080bd007e332c0188237046631dc13f805c807f02f40008225007e232c0408a3d1526024c31386310b76187c2de85c10b7e015c119805b08a20f3420480b9043e04f407b89af03fe09fc17e928081ef2f7c6288bfb189e167407b8608817316ec2e08c5b04fe3eea02dc093017a000402b8233007e089411b805b00bb461c8d7827d17022f7a02dc6310b76187c2e08c47125226ba02bc0bd0002015c0298225007e232c0408a3d012616ec2e091b517ea01744d781ff05d20bf41358c990322016c8788bb680b702f45fa8093010200fc00088cb147a46d402e89af05fa32640c885bb0b8216fc228827f079a316c204894900b60c8c09c405d80a6024c4658fbb07f231644a48293045e0c441918c7d181e295c8e28bd70eca0a443a78c29016a151c5db4031999608cc629400191960204265800117de024c8e1803f006205244658081147a) (ReplayFast.packedGroup 6 0x5945a9402d8d221a04343868f257e000c52b804f000200cc31885bb0b7a31ac62b8c27197633440ea83af0b8a17541ea8b530fba1c847a481651579001e20c895a800b000c0428047006a3cbc2e085bb04fe03d48df800714ae014402a80cb000200b4064845908d600c46358c63075e138c002812480631a3c3488121021603d40018051019600c48c9812309ba0c5c90d82491916138c6414031800601543b2875f0f9e1dd40188181007a32ec2c081c4807b048400083af07a60f5427184dd19a2105c4ad40318002309c8fd8c1e805b170400185bb04fe021402380351e5e03d434786910242042c8df800714ae014c149803d0ece00b43c98c15182600c490e403d81ea000c52b804700a2032c8c9812309b22b0401e8319062e327464091df049205543068ca0807b03d46308c63062a477c62e8c670492486a016c18100060a4c04280a7008e00d479780f514ae17042dd827f00aa014c00087670ec21d7c3c9876d0fa61dd4016803118c2317c1a581c502d6059c29b800b077900c62e085bb04fe00d402980cb06320c5c6268c8103aa092425b8155041a01ec654840b0baa3272016c7cb0f2600c40168c4d243a3182018cc5f243a312a016c34b0731001e0018a5700a2014c0658c5518d2075400380c90526328c18c820b0245001e090805100aa000422c846b129632e409283af000b1d943e783d28007036406d88470fd631d40428003237e31e2001c0d90fd6211c023800701b631d40018035010a3cbc07a800518f5001e0c9818117c6458460b40058b0207143ba875f232613642718ac118e5000e0238035010a3cbc1bb8bff090a305c0bd80031f321d543bb81c48007163463d40019196024c00180010fd602ec01e4001807e232c00084c3012613240038005176245c4016813f0205001646580bb000a024c00084c3006200fe0408004805b001404980071196000426184c90eee00b48b88193017600c605e8cc0805b232c000800701261d547cc8005098613240738437005a042401880bb007e12146038597181500fe00288cb0002130c0498c210b2e3092018c005119600042618093176216045da40058126001c09f802f0006232c00084c30992039c21b800501761fac8b88031007e01143bb8779005a2e8c51d8baa808b024c46580010992130c00280bb22e2000c3f58007027e072a01fc031000a232c00084c30992039c2de8f0f0916203a018c0931196000426484c3000a02ec8b880030fd6001c09f803f0062480c04988cb00021324261917100061fac003813f01ce10dc3aa802d022e2e9417482f123062e7a018c0931196000426484c3000a02ec8b880030fd6001c09f80e7086e00c201fc0931196000426484c3000a02ec8b880030fd6001c09f80e7086e12dc018cbb7240600b67c98755029a026a002c0031196000426184c901ce18bc30f8455007a214c02b8005198a31f402282351919001602b8003005a001411c823718dd00b646585bd080a0fec01f8cb50ef201340168f0e800b00c401e8007000a024a018c03d0c3e232c00084c30992039c31784550126001c09f802f000610dc0188141032612142028c79181608dc24480411f05015e30f8853007a232c00084c30992039c31784550126001c09f802f086e16f402b805d008a1014407850b1d3e05247c44045800e232c00084c30126333c02c8193008a0fdc02d405d8006000446586270c6216f42e0822518b60264156821e80b7024c003813f037a05c46148485181d016600388cb0002130c2098093199e32f4276811880af000442988cb0986132404981410a1100fe01e8093000e04fc4658001098613240a081ca807b000c04980db01b231d2016c7570c3e232c00084c30992039c31784550126001c09f84130076189c2de8e9f09da136423b80851e5e03d408991a30ec6464c04940078b7616f42fd88cb000216f40038e9f0a16024c26184c917e22fcc2c08b6f15de2fd2003c09311960004264861f0986039c3178beb000e11540168031090a2f6409d843700062f8c06c8bed07ee2fc42cb84890fe21dfc0e4402d9196000426184c901ce10dc049800317c603645f5800717da0fdc5f8859709121fc43bf81c4800f024c00188cb000213245f180d90986039c21b85bb0b8202ec8b88b93000e2fd425b8be5028a01640e587771f260284135826d048e2f7a003c8cb0002132405d8b930126130c8b8800317c603640738437082600ec0168be502ba10540038be101ca2ee490f82970e7e3e6c05a402d87f6000c465800109922f8c11b80bb172600b404984c322e2011406c8bf1028a3ea42c08bf2800f000c465800109922f8c05d8b930126130c8b88413007618c430f85bd02ba3bd45f085d5000e2ee4023860d22da09145ef826d12d1001e46580010992104c0ae803b1dea2f842ea8b930126130c8b8800317c6039c21b86270c6216f4057921f052e0aac3a188b10f1e01ec88f824503aa2f7a001c8cb0002130c26480e7082600ec317861f00ae1154078895b00062fd401e8beb000e08e41168be5240e2f8201ec0571196000426480031726187c26180e70c5e115401f84370b7a3c3c48184590e962ee2003c0930006232c00084c9000e2f940a2805717260354016841312b62fd402d803f008a0fec7d440078126015c46580010992))))) (q (q (q (ReplayFast.packedGroup 6 0x35400280031366001c5db80cf1722295c5d0802d1756175401880470f660032018c0010b7616f401c80311255003600280d50006033c5c88a57174226cc0038bb7005a2eac2ea86310d2216f45cc800d174e0d8c561834b175100c62e28b9e801b003401b823b000a035400180cf1722295c5d089b3000e2edc0168bab0baa000413e8b9f0b8a1a1c31386310d2216ec2de8ba91e922b0c061871511fa28ca006c0d5000a2e6400180cf1722295c5d089b3000e2edc0168bab0baa011c00086870c4e18c434885bb0b7a00c413e8b9f0b8a00344958f2f17523d24561812d0e2a135c547400d800a035400180cf1722295c5d08b9f03aa00044d98007176e2e4c07c817b005a2eac2ea83af009e0154019807d001a1c943f1876f07aa0f5c0b4856f176900c65cc8b9302f6295c5d08007176e18c43488ba706c600c45d485bd06962b0c2ea80c5007e2eaa018ca571742001c5db80470b7a2ea41a5887715863cbc2ea812f15822eaa002c00301b6014400085bb0b7a170401a827f000a0cc446b8c51008e021452b8c911e5e319407a80310b8a331401e80571842014c11d804517da327c3ad82f30f7a3c341158c85209e21d202bc5c10b7609fc628916117da4354135924280a7036c0028c0700060cc452b8c6511ae324434386310d2230841b1817f193e0ccc18c834b12ed00f606d80050b82000c2dd827f18a20cc452b8c65008e00d40428f2f01ea235c02887810f0e1d640228c07007a327a022cc91006a0112018c0db0b82000c2dd827f000a31441988a5718ca011c01a80851e5e03d446b8c9100a2327c01887810f0e1d6401e8c07008b121411d91bb17da0bcc088403d80a20c6488b403183aa014c0f5826b22a500162e080030b7609fc0678001000e00145eb8bc10b8a00c45e68045007a2f4402c804b1bba0c4402d813d178e015c36c8b1f07a204cc59f405b97a22f340dd800117761f545dc9161035d01660678005007a2f440188bcd0002000c0038bd70b8216ec13f8bc10b8a16f45e185d516ee001c3698bd680af2f445eb85bb0b7a2f1c36c8b76807b033c0028031179a0004001800717ae17042dd827f1782171401a80cb0b7a105c02b8bbb007a2f0c2ea892d0a0a45ec5e38317151d015e20b8001019e00140188bcd075e000c0038bd70b8216ec13f8bc10b8a00d402a80cb00920544282807b178e08f45e185d500ae1f5c1e0405783aa015402987930f12204c10791dd066e17d2022c001019e00140188bcd075e000c0038bd70b8216ec13f8bc10b8a00d402a80cb08b201140248057082e054403d83c1047a1f445e187db07a9015e01a80050b82000c2dd827f019e2f040188045009211645e68001000e2f5c02a80cb07761a3c340805700b22f0c11e807b029611e45dc405980020ebc2e291e107a9015e01a80050b82000c2dd827f019e2f040188045090a11645e68001000e2f5c2e286310d2216f42478057027a0e6c5e18bc906c60f542ea87dd15861e0c8ee83692499015e067800517a20004001800717ae17042dd827f178217145e3880f0db206fc4dd404588b2033c5e680010006001c5eb85c50d0e1a3c2dd8bbb008a105c2478bd109ee137c59b81bf133101160678bbb00020ebc001800717ae171402a804517a2137c8f083d2808b033c5dd80010b8a000c02980cb0b7616f401e8bc307aa17543f0892d0f2614148758bc6807b012c6ee850522f500c60008003000e033c0028bd70b8216ec13f8bc10b8a032c0268ac1081600fc5ea803d0b1a00c201ec0cb019e000c0028001000e2f5c2e085bb04fe2f042e28ac1081600fc01e844d17aa1364028805500a60eec347868109da2f442c384d30a06052c07e811f0ffe4944174878904d607ba01ecbd5009a00041dd868f0d022f4c2c08b5b006300d40dd86870c4e1a3c2dd8bbb09ea14148bd8bc71bba2f0c18b8a89036210a4876402d88d600fa002c0050d0248ec00083bb008e4584004c68f09a900160238035010a3cbc0018a57000e17042dd827f009e032c3438691000a00b4064829306ca00f401f803100123b9462b88b9189900c607a80010c5e1a3c2de8bf717f62ff46028b79237e07541d7911f158614c4018878c807f16f42df922a8013000401e85c5010a032c01680c90006011c01a8f2f14ae1a1c34786910b7616f4340823b025e4afc7728ac1017e00fc0048bf317c201145f54009810a1a1c06580c91dca02fc34886810d1e4afc00085c5008e00d479780f514ae16ec2de800905e6235c64b8c5f191e01167c685d516a500fe05391ba8013014402985bb02221d4c3ac876b0f0e47740f68c1518d600247c68168807b000c04280cb005a0324003868719523b9445c8cd0805b011c01a80851e5e03d400180070b8216ec13f86870c4e1164235802d007a1c5445c8ca8807b170400185bb04fe1164235803d14ae000434386270c621a442de8c151826307c1ea81d50baa1f8438a8f49183a2b0c3c980bf072a447a01ec0c70b82000c2dd827f000e021402380351e5e03d422c846b005a1a4434086870d1e4afc0dd86270c621c540d98f49017e04b401e8709193900f60238035010a3cbc07a800314ae17042dd827f009e00f43848c60807b00041d785bd0baa0f5456187dd006231341ca8393142d00c600080330b7616f40ea85c50e42) (q (ReplayFast.packedGroup 6 0x4234196406b818e19a4425406985320a5c72140599ad2359414a8d7280af0af484382a703ae48e201dc2cb066e016a01cc023004e05e201bc64f04be028c1454035801e1a2c34983b3260200aa009c98b0a822b92007c0af001e02f402b8037002623bc16788d48027003c01b82c9265a1ab4968839b00d602840098057043a01a42e180bd006a00e4036870f0c0200ec16788af11d602ec56185ed0412348c712826d1c6500ee007805711a100de007805711a200dc064800f00ae0164034869d0c7202bc050803b116e3784129834d06e6226a01dc03701920164034869d0c72028401d837104a20d341c888b2807700dc064805900d21a7431c80a100761bcc4278ed510ce22ca01dc0c900b20d9c1b98871001e1ab4968868b006a00e438a861d0c5a0a3a01bc0590de2003c02b88d10192020c19a80af014200dc4b288b50e1e0e4483d8942806f14d407a80c90d6e0164034869d0b6e1b7400786ad006e00ec433809d0f85032605e88e48107003c02b805900d21a7431c80bd015e028401b8039060a0d9c06488ef115e233447580830de6215c41192650e1e2b0a041c083001d03260078039006e0c141c3836700b201a434e86390246032405088b3001e015c1c888d08193020c1a64069822624bc00786ad007200ec035806d00d21742041c535010502f605e800e8167335c0c78d4a81630a6c6fc405980b22552033cd5f052e37ea018cd6b1caa0a6c71940158d3e049a008c56f1d29003e0078125125e044c387810904b9003e02c8955024a24bc31c85b70026003c008811f002a0b6c05088b3022601ac03681310af21c3c1f585ff127a09740189017121500c635988c90d3e1b74018800f00ce028408f80c9006e00d401c85d707a220844118d3f1b7a35f4714872905d60bcc05980b1105e1bcc2528468826301644aa81191241049e1b69306824b00c447a80391d6100c6018811f11fd00c601880f480d31c3c301403180ce01b408f84370936003c05080c9119200dc01c8031024a35846a782f11ada044c87e806900d60d1a092c03100ce01b408f84370936044c08f80a100260054035806d21fa1c3c10e88d107d624f41048e4908c63932018c113023e0284009801500d601b4018845f08ba43f4387821d11a20fac49e82091c9500c6092812700ce01b408f84370936044c00780a1019200d400a803b0e1e0fac018843b19be116c66d41278226047c0508013002a01ac036845f08ba0a6c387821f07d6392a092c00f00ce028408f80c9006a00ec6b8843b19b1047e0578fdf12b9046638e825c81b71294293409d907a135202cc09d1192044c356805925a21a2c04c409d85d20164089806900d61a9437d861d013a17f41a3409d80b21a9437d864d00ce028403582c7074902667b686fa80b30e2402c408184a60a7202dc6a1210901661c58367022621240408059014201a4033806b00da02747ea805b10e622b446188bb113e230406d88bd04a6253a02dc01102262124007809d02f2020404c8fd500b2046402d82cd0246047c49a88f7024a246202dc1130dda0284457805b11b2237c45084210dc2499c32e8e9b11b5047e0898059006a0b34091812711e622944898643012e058c5cb811e824f044c48a8123059a058c1a981250b92228a092c5b70c76047a091c0a104a6094444e411f82c60d4c92d87c48233044c7ea809d1092020402c8887112e220c43c888110ee16dc35082cd022e405c43e41178d6a4b62089c0af12b904461048f24806300c46bc8d7b08b635da040c0af01022572085c64d1e31020678c855b01023db2084c5ed1279040e3709276815f02bc314895481f30e541298d92815f02bc76088a681ef0dbc0f38fc1225d02be02c80f7015e24ba07bcfd511e902be448863d0b6e027407a824f0cb61b7c0578915084220a440482d1119202f447240af9faa0274127865b0dbe079c93383751d5610843ca80af1daa0e5442040f5814222ca073cda71a4a063c6fe40db917a18ec46240cb84ee186a061c549069902f601b80390d5a0df475e40bb870e0df445040b5a0da3ecc75240af806a00e447888df07023472050c0a104ba02ec05740a1816a156c0509331114d028605a80af017a00dc33d809d00b20c7c48a892f12162324448857103ce025c05040bd815e02f447b8fd50c52258a05ec0af11ea3f5405dc71712a902de131821b24b902d612e80af0e362482057cfeb12b9028601a80391a3d0276256803700761a9404e409f8b6e3e8204cc069006e00ec036867f013102762aa84d48137366c68a81831bc9026634486c70a32134a049c63f2005020e01b803b0d5a4cb434984d4810300dc01d867f0d12135203ecd9d256e379a02ecce91b2e05f46c3405b91c223b402cc6a30ba5015e16a833d2659002e06b826d249a1e2c3c287d90e860efc005809c80ab038c96a405388120ec2028c16f05ca42f2027c4051ffd011611e8328807f1b0487a403d89fa11f42d5403180623a3c22e8e8c8063118c22f8e8a80130024000402d8c3e1a044a3400987761a04004400d80020eec57a4005a3920002001c055000203540678003000a26cc5c8800714ae2edc5d0802d17560ebc2ea800d172a00c45cc80fb007a0f5c3b49192807b00b45d584e3176900c6000802d17560ebc56c8b93176a138c87b883e801b) (ReplayFast.packedGroup 6 0x1282034c18900f9016603480590476394a26dceb109b63fca271c199032e34ba26dd1550295066e271819a88d3136c6c8818f1a0d114e30f862f08a5115e30f862f08ad0c161828efe86bf453c19d8468860b0d7c18244f99c2e39d40ca8d4089ef26342a189a284770a6c718414d829a08ec2a4854115bd03f607e930888bb05442434189908a36340be8cee80bb117402e81891c1a3602276ccf9031e3612271d2911a6a063c6d944df80f2442a26dc17b02fa33ca1fbc24307ed135e61f8c33031a3042034c06900b1135626a84d71a6a06646a244d7832a065c73e44d59a36382c0d08e20833f135c26a819f19c606846ce44d789ae06540c8819919dd135e6988193032e33a20cfc19f248a345a26acd0f248a365a22fc45f1add066e7058da10336346a268cda11a36060c6f544cd881a0fba262c6a9223912ee6e58e59063238d2036d09100d90c8626284bd064107160e2802a89730774111400b8016334a1f6c473081a0fb225bc9d71272280a138c001050e2e8c6388c7d04e2311a25ac4b51cbe374c18b8e40896b12d46e683131b8d12d618a83191c6d12be18a83191c7101b6364806c87db199423b8473085a0fb224dc70f0cce42448054493809608f403d43c18b1a0f02244c50d00f50fde02383f681bf090c1248304819f071c76c40cd819e35640668d0a81ab011c06f807a819f03540678cd68837106c28c42378cc61e42017c02f046e036409f8dc28647053c191813481a3034406b8cd2890f041409a4483852a0a646a4447996de046454c44758af2147c328430986860c22237c241083640aa234d0630055117602e8195108500a674c92631e2200a46f64189830a0624671405d99f60172005cd591aaa357c6ab800b1ab5116e0f989c281331a2c342838901311156095815e88a30f142e8444b82f24cdc01542fb85f63bc2221c4a520124a8a21ec6ad0b7a1b348984433895614342694277808e09da218c08d01220ab2214c45121d9106603a930282e3058c0b8441583aa1efa204c16306a61f2441a43699b12378c0c78cfc86cb0d941b4440783ba0882202c18102f636fa1ebc70307fa0f5a201c07909410f5e1eb89f487fb0ff42b3856b13d50ff64fd856313e50da61b489e487f72abc2b18ab684633cd411843f9830605f46cc415f839a057a1fbc0e300f50bc66788d2d05e2347a15ac25105690c7616786bd063a416a1f9c04900960ca2070d149037206cc070807a807f0b2c01f42e7820e1a54173817887b3066c0ca8d9e87af15c44f643d583520ea21e9c491091e01ea1e4c5710ae6263a1e0c5a10b3e3a421dfc5b706e10ef63988816876334cc6d8818f1c1109c613885c514050ebe0398079058d0e6685a8ab886e30dbc1b84369939a0e5c4ee436586ca0da21c2c38515762a341c88a30870b0e1450d839714ed0e161ca839314290aa68aa8205057e0aa20b5cb0f02d50dde8f891f302f105ae3a0816b16a10dc6128864302050da64ef839113a50d961ca839313950d8681381ae86bf0b640ff43558d8608241e8846f1e49091e2198246869b1a5426683bb00010d2e1ba89e4822f21241c1811714e10cee172816f06bd059632b92cc822f0e047718385067621245af811710922df208bc34d06960ba4424838103ce479c37f811715fa271c8a780890406347208bcb73066e1a842db82cb15f2270c08b837502ca2d1c01d85eb0bda1eb45c287e7214a3b34593434d90922a5c89d86251e550d2e4248a0886770e044b8433986ea10dc1358df1219e3472198c077208d00561c88014865f149431981c7042a4972130c21b04c10c36132812705b208720bfc37d02fd099616a8126809f08dc02742618cc2494c1f180c705620994130822d005604b485b430b872a4322184c3a50486049a183c2cf02c60d5217eca4913c6428455f42f387020e2452442eb871225ca16fc0c1039e06da168d32f04590aee35284d2856b20c40b192568347190c04b816303460d4a155c6e125310a9607891590792127a0e2c1c507710a76075849a8523104424d428f84a2217211dc98d029a2d3a007c00f047509de007860c84c7003c4df425f801e4b02123c00f2575090600783608473003c25d4235801e4122119c00f1f3908c60078eee845f003c6da422d801e0b7a115c00f1dad089e0079146843f003c957420f801e124a106c00f2465082e007850483f7003c77041ed801e458a0f5c00f224507a6007903483cb003c86c41d7801e3f320eac00f1fd9072e0078f1e838f003c7a241c5801e12ba015c00f005501ee007807a82d3196c0b441c38d3a3b7a0e0c6e725a506fe25c84b307e106f600784171eed03de12880f6802b0b3400a417f85ae19ca0b8c6bb0a5905ae2bc8fa482d31aec92a41678d3e4b1a0b2c6a12591028e0bd80a2829b14ec573414b8c563dca0a4c53f07f905161c8907a80ab0a9402a41438d923c1a0a0c2d5268104f625a9300826f1ab482241318d5a40e2093c6ad060d0496356830c82471b7439e411f8dc2071a08ac6b92025044e36f861882131a6c6d741018d5a040207acdd708ba3762064c6ad061502f600782df09f102be16a80ae8177003c76d40af8d9e3f0a051c0cf0229004e00989c516c214fc57d40138026152429e89a6814347fc8df84ce813b1bac16b914281070f44870406d8652))) (q (q (ReplayFast.packedGroup 6 0x155426390b103fa0a5a1d8c6e516de1c040cf90a3229a12fc26a86b3087a16aa0fec5d306de0f5a034d2ff0d4a0abc0368fd503fa42a405683b100d21a9c2bb43b18d4a42a45268535098e01741c48b7316722ae4194c9fd14c62d3412882cd081107f603692ff055e3f5487686a5205a008485481fd0d4e4534327819283fb40b47ea86a509be130c0fe864f065107f637b90a9071237b40fe864f15da27f485d86b886d346ec619430b872a0c2c420435d8e5a4c6a1a7cc4117e6063c5da43298c76131c14b432786d20fe4688817b19d50bc622e92ca85df365468681831bbd0b462e38e00852f0ec41ec8d19032233c213cc5dd04f23e1a116c33b229e40ec0e3822d005508ce93f82d082d726c459c8b730c9e05aa0adc297031e120a036c06d066a440c1ce815b204a26c45b58feb21fa40c47918a2d15162dc455c83730289056e036839d0466440c209840d0a0a137c0ad833b229e0bbc0b98645038a188c82b42ef869e12c41a34233815201b41ce9103082610340ad841b233608cc322902120ad08ce3228fd50d4a42a47fa89b116e62ae45768b4d13fa2d9c97e83be815340b4322408b8aa643b4054808b269101b68cd806c818b189c560847a80db056c036841b018905ae55c8b4d1e4228b2036c4fd0e1e2494881840d00da089c06c866507da482c0d48633259d01b655c8fdf2206103426f870f16d62ce44d884fd16360f4406c816b0aa605840d481a715da01b420f8a8b059e08cc1b3839f093640b45168b7120f249a2119d03116e20dcc739845f1ce105ae25692ee81b32c6c59c8b4d0ade1942062c1cf01b2164c0b5910309be103420982330352031483586b7067606e61c0864482d703642c981cf16de440c26f82330352031c382864f02d60d9c5b989b1157228b45a686b11d8d05ae1d283af2126191206cc2f103720c9c0bb833b229e05cc0b591030a0a103420981c50c4618cc3158ff706ba3c2434580d90bc20bba193c2f116de440c26f83a50c8a3b8c82b902d1fb619340b584c7075e0c142d590fb05df1acc6e08e7f1cd60bbc531422d8d263f120dcc2f102b60e9411684b106763cec09a808f037108b617883a516de440c32286e5005a415c7ed86ff0d4a187431186250c9a12f47e283af219e16ac87d822d03564764194422da29206e41588095045a0c9c34a42f1839e056c2a1864507120e2c1c091031de643cc209902d1faa3fd40b58021040626c44fe8a6315da025c1784543839e19141c4838b149a440c26f816b0826150c7ea8ff515da26c485d89fd040a1ae604b8d1e8d6f071c0e246b3a42e2dba342cb5102c62aea339cb4d0a7e2bb2338cf49071d19464d88b39169a2c6c5b586bf07a2110c2a0853f16e23f54576446788ce0e9a1a6c6810d221a3c1a643c18ce20f043284671878238742c48e148cc7198c507871d1419198e38d8719141507660ec87ee8ca3166c2c28e188c9f07d45b9463b9cf638240cb8d328c7328c438b8a2e8bab17545ba4619867a4b7c132460d8d6a2cea162c2c526210a0612182810fde3c0416381d924b9182614c82951ac50fee55383fa8c0727544f1837514910a96152849686db1ebc4b989c106da25f2300c0eb21d917fe03991fc8bfb086c19445f58d5a44c2201c24300f50cc6198930f08060d1a2f9c41108160ee22f8c341067e01ea2f7cafb03e629f22c8c5910bde16142c68e1a8b2315fc2c845ef9d26167c70f45918b22166470e45d596a215044db45d3954e2aea2e8c25d0e36270a2e4c6310d22098c7a4445b88b609720c9cea921e6064a2e3cdab031e34a2202c545098e101222dc97d08b625e22e1caf1012e28022d5cb73157207cc54545458b56367c68c81831bd114c629d854515c511fe57c847f164d120e241829505323352241c53119b10a5e2418da5052e35322d5c5ab1b1e05f467845ab831e05ec68245a1800210fc21c8bac842304cc10883288b3b0cdc0a24595867e0eaa2c9c047009a11ca2c3c21900550cb686889c285a30b441964583883e499a29cc5391bf90c2e757830a8b032b1c1ca8a3e8af724944b0871912b115de8b481b281f703ec8c9450982de14222b5c6e12589011619f804488a31aa4228425f8aa2097a09ec42d0279159e34f8b8a81bb0934338404f81ba013a2b2c69f0ac908be365822e843f1ab410f426d9c5a09b46a3454ba61e43ca2a3c1b724fe041401545439faa0e2c056453d8c5e189c23b45399a2209b46f94537862a0c4c6e44531852e34821ebc3d707fa28021e4c531079226442ba89968a6326844d5856f132913e62df85bd0c5e189c80844f781fa10f48b444c5845a4b0a0fcc1f90989101627b84050302065c68244059bd2062c68c419389f2064c6f481871b3d064e20281931b1d13e66f78dbf02f6387a27bcd431bde05f470f44e3856201ac874419d89f2138c27b40d981fe453416b817880d301a406c853119ea06746c045318316061c671452d882e43ba0d8d0ed0361149620b922e8a07105c28141ef8e221c4c34590b281a324ec0f740cd81a2033228cc5a3092d13b6276817d02f6339a284c17305c600aa06cc84500d206040cb8ce081a30364068425b8c9e096c1454507a372072c94544f79a260684702414d829a13da282c06500c21462281c3310a3108ee0e5838e83130a0c945407d882e) (ReplayFast.packedGroup 6 0x8c014c1d321fa00a2008cb5915220b3c008402380462d1c1038023837e2e340df8023164e2e1435f83d104ba08545af85410ade08a47a042158126008c0df825d0d2e2b245c285b903a62c9c2a68ecf0aa616bc2d886330c562be4292852d202a0ab452041bf8046024c35d8629158e2c945c1857507a209740df8b5d094a05c4404880710461fcc2eb86d309c906fe563825d03e62a545928b8307a215d44ac81d3037e3a042c0854d1d9e154c11c85af0b6218cc31582150a5a0ac20dfc4cd07e23a5c1f781bf0be616ca011c023168e081e3148b448047008c04941718ade0952013c5750615008e0118027040e2e34563831103a607cc1678393165205c4911857516c2217c7568e1125f2282c1c38e6d032a06440cc8d3b1b723a1c07e854f240206da103c629159218a418881d3164e081c1b982cf0d8612942a081631e8215bc74a8ee7102e06941c882510d3a1a5c5228a0d224a2dfa10dc84f1006215436e84a50a820ada013c0230d860c440e9802704362cac5668a75171e25fc148802916c90a4625281630ade027c12a421b958e07cc12e40278c522b2401186290d860c440e98373164e09745388029004d081e5af80298a9a3dbc2a985b10b5e117429681b6804f2d7c2528163013e3d02011c02900462e3456386bb03a62c942ba8a950d9a4b7419e820704360eac2c08a3f0566340a011c02903a6008c54e8b2b159a29d45c7802712fe1a6c16686b516ca052e25281630ade052a011cac70d76074c0118a9514de0db459280270d360b342ba8b5d094a058c0a5c1a504a9008e35d81d316522a645398575004e0dac1858a4305221aa40114029805218a45648b2703a62a5c013909716be0e1c7a0835d141100a63148ac90c52074c0148a9706e6074c0a586a900462d7c593854102c615bc7738a7124fa29020e1d16906c1052e1b98cab16be15045938f410e5a216480f81c314cd00a654b80278d9a3b3c2a6927f0296086411c4023a4c63a648908023004e00e41db83c3071e00a40558621052e0172148d26321f6448493985fd004600e42ff838f22d23bb402e423b80de0a42061c3a704760eaa049c9b100d301a4049884901850abe7ea83cd0575030e0348fdf1572024c06182af169a2c6c5b586a51faa16e432a90a915da0dc44fe42afa05a024a14bc4f7200e17f2049c0690126128c5b78b3916e22d343878b6b0a2609662a08257894a1ad42b783d11eb608a6221880910461b4c2eb40898c8e0222113d02f03d204c2061c70f00d1024e061809300d1030e5b88ab900d2154c83c8227095a44cc1b98feb16de1a5c5168a8b15da094c16783910185089e03482270127024c5b7422780d243f47f585530e2618ac9a48ed102c214d455c8b7114c628b4545839120f21a7c7ee406980d226c20fec69f06f21bcc091884f0c2a4a92044c3cb0111078609084ea82cf0cdc0b340898d5237b2034c06901120e0c32240898c8a01a435290b913fa298c1c08fe3229e1bfc04490bb04063474576417782ee452411341818a420604294416b83c23ac2034c0691571027e166869b034901a60548b6f03fa1914352806902d62cec3428b51094a027c53283890dfe2bc49478809101a1e5c7ba8229151a207c518928314020dbc991422987120b5419e812703c242a49a18a00813f1b8c1b582cd0d36069498e8af10dfe157c1c58a0104a20d4c3e187ab013e2da41e58eb105f2133a0d2c6e3203505ae5b785ab0c8a05ac353816b0c8a0e2484e80a90dca130421e8645067a2dbc03492eb0c9e17ec733416b8152191435281a526624ba41148fd50df24074339816b2176187431286b30bf60aa471542298c8a1a940348229015205aa12ac163253508a63668e9921f608dc130840f1ef20fa20d2c0a90a6a067497483291671067676086448337129498e411f8da61b5473040d98d0e0d32034c069136101b627682ee80d301b403484fd0e1e40b47ef80d880db01b4034811f16de2ce45b88b4d13fa1a5c2a0819b08c101b60ce806d1d9106760348b6f023e024e55c8b4d02c6024a08fc06d269218ac3898068821b0b54199406d80d21414036810d044e137c5b78b71169a1a5c2a0819d08c2047c4fe419d9672066e42788032546144a08fc37f244e40dc90983a6821b01a40b08b6f021a024e59c8b7115722d3435a869706e61504252811f14c6066c049852315da1cb442c81c326362d9c75989fc823f12942a08373059a066c773811f06a1066e2b78512821b01a41578b6f00da12b42a9808b0e1e2ce45b88ab90a062bb482c8b6b0d2e41e41b985490de6215c42a884f10b21e5c4118ed50ee608a4086819f03360954261919713fa493c12890ca821b058408684c9098e0694737843b033909560cf819b098617348cb42298e1e2dac2dc8b7115720dcc34b86dd0d6a247c4918161052e09ac1c3825914c645341668ea91f3e0d4c26184a70952184c129825704aa17343918a2d232e1e9415e8e570452176214bcab913fa0e3c1289133102e2a2a12cc5b9070e298c1668f9f06a6138430982530bb628b4103825883fb1ac43064069936201a497f86a509be01b41c08ec507060e9c16e921280d34bfc352806906ce1bf497f806906ce07f437f86a5055e01b4263805d216202b20fed2ff00d20d9c37f86a5055e137c03690ed0762)) (q (ReplayFast.packedGroup 6 0x134c11d81688077023c5c680110196417c01d40899fd24a5a01dc08f168a023c0b880110196024c08481e10a7e1aec252851b1efa1b84592842315ee044c08788070a5205840c690bd20d60b2404487070b6e29bc503825d152a1a8433e803a821f1eac5379053140e097454a869b021d044e21186bb094a146c7be82dd21a605842948809100e1d2441187f3022629bc503825d03e22e0c9378b7a821305c4047851b1efa0044065809303c22c9495188070fe61eac25286bb021229bc8298a0704ba1a6c12b8b8302262a54087c03b066e0b2c383816b05e9042695188070fe61eac40487970fce1aec25282930dc22bdc537905312a6255c503825d186a052434d825709022e0c0898a950596042419b861705ee0bd413a810f03c63ffa089c2dd0295032e04781710022024c0658b8d022614fc29a8af705ae074c817837d20760c240c083a882272d1425286bb164a127451f839703a6426454a40cb811e2e340478b4502e2023c008809302262c9421182070a7e1294986851b1efa1b840e98145147e0e5c5038af7152a093c16e80cb0a5220244118ec303e21c1a065d053140e29bc0b0818b20d602245bd85b70c7a079c0654207964a146c7be81d3040e0512089c6bb02e21294047851b1efa1b840088093042a086421192a3093a20244118a3f072e281c54a8ec305ba1844383811303e3256404485591d623fa40f885eb0bae2e0c36684db0252083a089ca07049e02ac57b80971766044a10cc08f1649085635d8171094a023c0088b25093a081e9138a3f072e2a520f0c1d320e5023e008809303c2074c817837d213241d41d4808f068a05a20f0c171002218a45a385410dc212945938f410e5a29c40cdc85920da2824913903b152e0b2436188590d3e407c303883282e300440498171032710945ae418186b60b1a0b8c011012618a42128b5e82171af40c04105a2d23bcc03792ca809f0dfc9138e2307b60ed43cd830f050e0b0c918821d0bc500f690090ed00de05a2008c0271fbe00f4564803d1556024c0088027007a042c0e9842f009e15c4559403d804e3f7c0138011007a024a07bc64301f100f60e98ffd007a058c12e80f7168e2be4352831f094a1ad40cd90a914e244d404f40f783a6042c7fe831f1fc2013c2b8870915b629644f780f71679013e7fe855b063e16c42d7849124a2145c2028ef3032500f675a8b5f0216074c7fe86e50ab60c7c78c8fe1166616bc2d8891713ee2b8c5aa825d14be18743118517092249441e9809703e64b9c0f38a850e1216541408d1e804f00440498027009e3fac38790fd158604145518aab143a29e432a83d1084615bc35f84a504123c944108825100a1fa43fa92a308ca139429a803c820b20ac559404f804e0044049855b03a60c7c8f393311faa3f8478c83670c3a188c3128ecf05e62a8c5648a9f15662aac47388e313c62afc32c86df02e215cc20f853f094a025c61a81e724ce4a8c23e8a1d1012201c2da82a90e921e5c3f984fd1bea0bf413984e70276013a013c0110126009c7b88f1880530dac01440278022024c013855b03a63f5478c85af0b621454917852d0c9103e60b184210a7e020489f40298d6a0a42013c55b063e479c9988fd51fc23c641b386230c6e3b3c12e8027164e290457c865d0051009e35880271612289c98f8b2e804f1ac4081802702c612942b88421033603e404f8a10804f2c4c515802714bd040e5698a4f05222b8a014c6e304a600a40b184210a7e040c040c66f010100a658c8a6113f6160c5ab401180522b1c0828fdf0021071e94b8d3c837f1c242a2410581260044014810482d306dc24381b4820b05a4334928d018e3ad40e9896d0c1e4b6c93f8161004200e4082854709c6071c21883231d460acc13081e1074e0d9c0df8a9d15fe061c50741bf8bde14fc0df81f3152906fe5a481bf153105a60b481d3083907860f08b6082d33ad451f8b5d171a058c1ca8b4502d22bda0f0ca8716c905a629f8168805300447ef8028837f0e4c40540298022024c014862915922a5c5a381d306e63ad45af8163094a06fc3e3872d263a070e20e8af8837f0b3c4338353148209444b68a08830f09441de827483031ac45414029805218a456441718d621aec55640db8d9a05c2014c0db06e6024c0088eb50c522d7c0e98187083a2e145208af90b72094c32b802881b7024c0088eb5030218a45af825d14e22d1c166869702c615041b984a50d6a027c10d860b01b5061e0e9927f0c1e4b6c01c8105065d060636681d324fe0b5496e8f070252086410983d3025a071c11a4171846e09820a5ce9903c242da0a2c423094a1aec911849d10be2014294818102c2061c0c58d9903863442040c6770cea19e40d28526805318fc081402385160e3a008c093004600445638029164a2d145ae8171101a3dd40408feb147d02060b1881f21fa2a52008c093004600440148aab165e09740408feb144d020634b854106e61c3c87e8b4115020b3c1c890890f62208497b40118126008c00880291fd61c3c87e8ac315662a8c50e8a790a824a8c10484268023024c01181bf06e6074c38987110cbe199c87e86af04ba1a5c10382cf042a0044040814b1455020604092ed0289004651c83910021085616783731626288c252854107222c72103ca851522096453f41bf8126) (ReplayFast.packedGroup 6 0x3f540c0c25d0b5605f638d8a0916be2b24067c0cf15f105ee23484d0825b04b4286837682e30dbc0c3416b853638ba0afc16b02be290a0b5c71b0e3a291a0b3ca010e2e27fa0afc7191489053e2c685850135052e25d8315062637120a4c4af0a6e373a0a2c057209504b6287815e825300942b0410b826606ba081cda9031e349a079c1031a11021e279804d03c9015e33f868309e900d604381b7021e04bc242914f207600d493f80f3010e453c19d810b20763be401581ad1e0a0f9402b866a824704cc0db411382661b3c11940e1a4fe04cc36780e0821f06dc0da812f2551042e93f81b7265e44a41bf903b229e1a2c0f24109889e111423685df1e1d04160828ced02fa362a082c18f02f63402081c10319ca05f46c14103831e05ec67b40e1a65e0382079c6cf0b96021c07040dd99ba03746ae40e180420794097817881bb063c6a840c18266435c39540bd80c601841a340aba21a02f204fc47f16e5020e51f8a19146a2744165816680d7453c01040518a6219ca01dc1ef002100a63e4915a804f00ec035802900d23d64013402984ba00ec3528fd5013e00a401d806b00a2212438790a915b62cbc5848aab168227bc2dc865506e1014638d8b468053097401d80ab0e1e014401480831faa027c2988a5f04ae29a2055c05100521c6c538402984ba0144055806b0076020c387902d0d6a21247ea86a5215214c430180c10dc600a408189f716b2107c32182510fc903065598257158502ae01d80510106027c12e871b022e2b240148b5e813f40b401d408380d6295401d80830d4a42a48168fd50e1e2124028806b01821ad434d80dd013e1a6c4f08375015503760358b1281832c545528ad513d20b341b582b48107014412e806b0e362c9a028c09300a200ee01d80dd14dd00ee01d80dd168900ee060806b0076038406e870f01e602dc40387f3010503ce079825d0e1e2e0c56387af21fa3fac54a859d147d03ce2518b5c81072e0c041825c81c301ac59280dd80d6046401d40ab95462c4c0558b20818301ac23a803a81571afc05540b78a764a8a035cfdf00d5027e1b580aa811317ac044406b8182027c035851f016d033e1b780ce816f01ac05b80e1022e292c89a80f314c2033c7ea8a50819f094404b86430ee102de4ec871b13b5027e06080e100d6027c079851f016e045c7ea80dc816f27c438d89f2813f01ac28f80c101c201ac079809f06ea045c05b86b50d36032c5af80ab8a7602aa05bcb630a7602da04fc0f301c201ac28f8117019e27ec50689e50a76027a079c42f01c311d403540dd86ea2b745578b35059a09440d140b796c62b2c05b8a0c8157129416681630155033e89a834a819715e432281171591030603585790339027e252856302c61ad404f8522816f0b34128816306a61f248c040ab834a460200acb8d19562b245c68a711482005454b403f807e0e0400840a7827e0722047c08f0ae615c4584408f891a2c4a035c093007e01467ac8010809f06fc193403f807a3f7c01d403d812600ec008803d03a642640e9927f06fa0cec817826904ce00ac31986310c5a0b5c81d905f267a00fc3688226807f49fc1f185e90bca11ec2388689018248d41dc90f907460d147b3403d80760044049803d00a202dc049803b0022109401e80510c22489c5c680a703a6013c047825d168a2d7450384a50ae201ac94a8419075e00fc23e848b186a2bda053c1d324fe0eac2ca834107a616cc20e8515015603cc2f8406ba0a628fc50381d31d12029c0358299052a35fc728912922aa09b2053ca0714de2dec0f38e2d040a3dec2ca408f81ba0eac1d78edc80d739fc72b80a708320ebc6a3803f012e122c57b404fa44e184416e81d324fe172437586610d9a04a402785eb032601ac98a85ff1dda2dec5378b45140e42840f385711032347c6fb880302fa065c41a406b83a649fc2fc85f707a608c403d85b30b620f8c13c82df06421312028cb8d084a074c06580510f8201ac047810525b616cc19191b116ba09745a285711ccd032e5c6842514de3f1c51f80cb0cb62d7412e8a95168a1a6c1658397094a15c43858ca5107502de05b80ce807f16cc2d884c31fee493c1fb85ce807b00ec0088093007a18a45a384250c522d7c2a0922703a61b74252825d14e2282435a819b0c8241b43fa88570e9200fc0678b85148216e432b824f0556070a01fd22714120b740e9927f0d9a04a402785eb21422df42fc85f700f60f4c79a81d105be0f3c27e84e8807b024c008803b0c522d1c212862916be074c93f86dd094a09745388a970d2e1ad41bc8337021225b481d837f01c200f45208f29170a082401f86d31c79042616583790a822824320812303fa15942b38161030606d48948b9a819f074c93f80ce820b074c307845d25b50386764837f02e60b141d383a9045a082a067c051018e1f04334832f057e3b4c21683d308ed032e35d810a811f074c93f8051018e01ac93c821702e6151c1f180ce809f1b3430892bd23da013c1ef821302de04b4070404f8d9a4af48f683e30b0d00f693f86610b7a3d0c764903b244e00f434582e3009e142201dc03b1fd6024c008803b20ee07bc38881730cfe1a240478f2303de0d5c0b981d320760f9c0e990fd092a48dc96581690832053c1d5408fa1fa074c082808f08ba0f72047c5b3246e)))) (q (q (q (ReplayFast.packedGroup 6 0x2d60478bf2805f33446208c7b197600bc5f940b3800630bc06b8b9c816300041dd861f0b82091483e40ab878e135a053c00107760cac2e28197173d02866668cc10b1630fa045c08b1879008e7a480228137315c3848c4c8087010c0208bfc81172ebc0ca8c92810f0da48dd8c11030a2f72041c06500be128203fc33d04c901d623c8a950e3a2a2a037c3890c89019e921931121e5017631386870e2a191202cd16f01b1015e02286d71cb9011636a86d31cb500e603b8079068d00de09f919080631b4c36b8e64805b01c403a918c804f137c90940258d8e28dc0e0400b8016073c0128159004e00dc0168025001605641a38245006247a41ce8ee303a606ec7ea902d008a002c0e9802502b20d1c01891e9004e405c0c0402b86be05cc015403782661b3c19f80358956478c12084f48063002c0168fd50d4a42a4867402d804e405c005802183a6191200ad2010361002e013800b0a1600c4005802d018200940cf80210702009c00a815d006a0cfc09182770d4a00da016c0210016009401680268063009c005850b0016009c0128021002a0574016803107021bd401a833f024609dc01bc133265e06cc93f86e5095640b42868377007205e495680aa806b008401883810716009c80b81828063009c012800b002a0ea2016c01507520e2c894806f0246152a010c00b004e142c01b401582ba092490981330d9e172c0d981b7265e038c1208f1d054213ea005c0150136002c0128ef1035a009c2d984f308d6297200ac00b002a00b40134015804a009c045930f017a002c2d785350b6615e404d8ef1006a06dc0959119068e02ec1128249048a03341d482a7002a05cc1bf835906ae077c2a384510042097401880830da6015c03340218016009c2bc802501363bc401a84d90041015e0ad814703921e9c15c403181ba34dc30487a1057201fc3d48ced1a2a1df4053402181ce008401886d30a021ffc41c871f0e120b42018c1031bfd00866958dad031e380a00ac035004a009c045930f017a002c2d981b7025602ec1a38249048a026c1d4838f0b5e04bc1b39119054e14d480b854d0ab207e40bc8091051618dc00a400b8136002c0d680251de2009c0a280270136002c0d684f300ae023402380251de200c401086eb02ee05bc1bf826306b20e041ab85610956064c6db8187021202d40154021804a009c04d8ef1001600c40468087035a015c01b838b0dee3f54002805d205a066c3658021054649ea01bc66d004d00c680b8645035a015c7718fd90335002e013808b004a026c7789017006a002c2c88ea9033e0e6c0db8d3922321c241538a31070a15b402c81770ba9002e01280270116026c0b09017066a06dc090812b068e092405083311faa0094013808b036e04ac1a3824d048a0cd401a90170136058477881210492446415380a1089210dc1d48079025e4c3c05e803706fe02c45b7863902ce002c0ad80e7006202cc369816a806f0e3c12d803703ae112c2a383e1093d02861d48367078206e4061409b804e00d401281b5008e02842d980e50aee026c0d9812b0176034c0bd40a1806a009401385770a8a026c0a78b6f03661b4c099812b267e05ea043c1330d9e172c1708086806b00d42d985af2476113490081b4806b03040138035240202840d6818c814300d404280c1014200d48948ec92402009c80b80c1078206345b78027026616aa01ac027004a022c01a854b0369021e010808681872ae45458b7307260c7201ac027006a022e2e5810b05c2038201ac027202e00d49988644806b00949878027202e022c0bb8ec906fe43b421484470069022e012930f004e022c08740c1804a45a477881b28163198c0af800b02b6167c073816b1acd002e0058539053202c205ad14503bd01be89481b480db09343028077068d017637284ab205a0b9a016c55b1eb9009607b8025073e017477181d30376415c7ea864d1ef600b4022c11704ba1c6c85d8a6313fa0ce4576402d81ee00941cf805d1dc6415c3268f7b1faa4a2c3528971005a073c0e681d3004e405c037818300da04cc36780c1008a04b2037c6e5004e4004367818280db0974301817d2176368a02ec18b0049013e0a584bb1ba20c5c71d402581ee009c80b8025009e0174285867b0b6616bc22a80f1033a48ec29a8559092648bc4f391b124fe0e9c06181cb00f60d5c1ac816f02e6090c0ef802b027a0f141dd825d1cce01b45c68b7d141202d4538406d8c521c240e3405d804a009c80b86450d4a40b485483a7070200e40898182809f009401384ab01ee405c8b4914d1de601dc03a806f00ae13cc27a868b0d96013c32285b30b5e1564917846b036d005600a862915ee28fc56380f916b9013e81690a91d8a0b1c01c92db07d5009601380f7202e15dc02e850b004a16cc2d7845501e206742ac8507092601b404d80f30dae0c9c02783131535017680b86451faa1a94854928b00ba0e040d9813303050676255840b082213c433f8432832712ac02b905d09e5061e1e586a909a503de0c383a507160e041b383ab039e07340e98027202e3f54816825d030205f41f9819315da2dcc5a68ab9145a03dc4fe40cf819e2d7a0cdc4ab09e6014c15d4083810628420c9c6cf01820844244418d8956015c856418b820a009a0c3c027075604160e9866c8137041404d4183a05a) (ReplayFast.packedGroup 6 0xeb4893811d080500c631f8988805f0df409b402ba29e00aa016c031023e3a12011c04500ae39e2009c5b914822b2432b8f3c801f09744e187171381003635886bb1339002632c8992800701dc001400784f60762002c56906a9000e03c846e800300145998003000e002400080ef23361e7c7eb864480030014004802300020eec317868f08a614ac0a640098012000c00280010776114c2d480068013008c001800500021a1c313862f0d1e16ec2de80070b52214c29587151666004c05f80430872331438b92968007000c006802e8007001400083bb001e115c0168853188600248b080030156461a001c02d10a6310c8c38001077600b44298c43001200140078457017620748b08f6b0066000c2dd853b16a900ce016885318860034407402d805a00340018599101d00b60168599000500b600280010776003c22b800d000600248b08853000a3dac0f68c29134614746684009800a0022007c005001a000c007800900020eec317868f0d1a16ec016803300822e7421f80370c6a14ec02c81a118660c0c295881d15c10106002800d0006003c004802d006616640068005000218bc347868d0b7600dc4d6843f0a7e01640cc8ba70606029c2958b4a805b003c001800d005a168401b8635008230ec2be8c408083165c0cb8bac805b001400491611ed601448c3400f800600340028009001e00b4621800503da00040198bb7087e16644c14033800a45849288f6b214e0532016c007000a0024006800f1712000c192849916663adc0a6400f8006003400788531885003e002800110a607b466284390b2e260a001c007001a00140008033077630fc001800902ae214c6678401005a10dc2298457082e2e24075916109b201ec6128225001e302c020813b1ff203ea007c4d9000a000463f800f199a32e404283f508c62f4a016c005000e00240ab8853199e30fc006805d082e01c4016806680e3105c8844067800a01740038853199e0034033807300e201f2039c005001216ec30f85c10b7e08040ff811b060607aa016c003000a00041dd80eb0c0245ac900925100f6309422c8bd304d6089401681f721be0ba419580d118a9019e002800107760cac060405d800a214c00680a1000a203c667403796de16ec2de8ae90bda2baa006c0051666214c0118007001a00dc00083bb000a187c7b486270d0e1c5405f85bd0a160174314808880bb189c3438715017e18bc34780050a56253466840378c4e1a1c38a80bf0c5e105c000850b008610fc01b829d2402031201bc5bb0b7a019c5db40238c4e1a1c38a80bf000a33343848ca2801b00142d84007801a0016343868f000a019401180070b4a0ecc8814007800e0012011c005004600be8ba804d00960124343868f0b7616f41d9850509ba243c4828907121217b48e88a048047156c002804d00921a1c313868f0766008c2d184dd0e2a243c06689108047189c00280470c5e013423d868f0d0e0ecc2bc87150a9a23743ef803d10f5001e61b9175009a01242dd85bd121a24c449f86db0271001600280010d0e189c2dd861f0b82001c8538715017e214c8478203013600dc2e28798802b1bfc867400780ba001601780230b4e0e9c017861f0d02008c37d8005002a001c31386870e2a02fc2d1815504920f4c916854d0f99008e0178015000e168c1cd8850802b00bc00286270d0e1c5405f85a30b4e15e40008033077618c42dd861f0b7a1a042fd80150166008c37d828d075a0c0413884b7017a18a42c7808b252e332c5db83ff028e09bc4548fa88047156c2de85bb0bf6168c2d3801510a218c4348861f00450056318861f130200541448301075900564c080eb089a0e1c8b48014800b00bc2d18004805f030c263802e80cf18a494b40438c522bda01bccd10e1232a2017c02f0d0e189c06187150b4a02fc3148037069e1c245f440378ab62702017c0c3098e187c34080a30df61a1c3138715017e1a442dd85c1005e09fc092803705da18a4537403781861a1c3138715014600bc2dd85c104fe1a44092895f01d2169431782490416484c288852f0d0e16f401b8a5b24860af443440378d0e1a3c3488681257e021c8c383c919a100be05180c30b4a1a1c31387150c3e0eb42de85bb0bf61a0437d80bf0c621a4401780b1024a02f41b683631e9a019a017c0c30146169434386270e2a187c1d6815d0b7a16ec2fd80bf0c6217042df8289135e0914174833d22ae03242428a5b008600dc90090ed0a7a01cc285854d011e0fac01780b51882064464b40378b7a16ec31385fb017209ac00083bb195a1a1c38a80bf0b4a00cc317854f014a47cc12085110a5e46ac0478c41006e31ea064c6310d220d8c043845a8147030c26386310d22028c13e818908820a0c1cd80c90aba19c2051c0c30b4a0eac06185a5014644a40da855924e9028e0618853214e0e1c0518a5b01a64c3c2ac90ec81a7057431386870e2a02fc2bc862f0c6216f419f8869055a480406a854f0a2214bc047803d230e3342051c0c30c4e1a1c38a80bf0b4a15e434786910d024afc285855909f2023c90080b51882309c0518bd4819b1c5c05f40bd8b7602f438340c383a616ca045c5bd0b7617ec045819501a62eda011c30105fe47ac01140c18c6216ec30f828b1236280a05ec0011896171464c40bb8b76170414283030405)) (q (ReplayFast.packedGroup 6 0x74c0d3800b06220e7c1d0801d095a00ac0498043057a005c023802700ee162493584b50be60122021c0ed0072002c1cf80430e223fac345802e80870e7c00e8971004100ae1cf801d12e2041200ec03903a6002c00e9017005600d61c68644805703b402881530072069c1cf83a1062201ac00e8035009e12ac005802b1dc64b843f784c7224e13d201ac23d04421b2c01a401d873e00e40e9816100160c441d082b301260074013804300ee3fac322912d04ba1c6c0658a0902e22be2021c1d300a200e40d3839f0742013c049801d004e03fc0bc80910352002c01592e1211e131c30e82b104ba4ce41258e66805700ac01c402783a600e40058311073e0e8415e838d00ee19141c681a90e1e1c4482a868b1ff617ec3778d7f1ca20a6c744401d8072074c02881530126069c0058311073e0e842c2857f0b12010c15e82c3071a01dc25a80270996007402586ab00e6191438786ee808700e40e9805102a6024c2c4857f0b0a069c00586ad073e0e8402184b5009e009c00e84c700e601343878fdf20620a94377404d87fa0dbc1fd40438072074c049839f00160c441d080771fd601a2006c23d09263c0402a8127224e02540ee8407001a0f6c026403983a6010c0e98039136101460e98051136200e40e98051008726c40218003065901460e9839f0742002c77f80df0d160144388864480a33b8c1c6830480870c4422d403980f24142013c149004d00de8549338805700ac1b9836f140d00ae4f1837b158d009e72181491baa0c5c731401b83a6018a00cc4970a32169c00940039eb2000c049851f022d000e7f18003022e014412e871b0702453c2fd8f59022e21243598019044628b47538a8b072e391a00cd271001626c2001c3810d4a000c0138019049608f401c4019804e1b94352800309561b2c01b82e505c60e0400d8fe300560f94278850d0a1e428c00c821d0bcd00e62ab906e804f1b94352800309561b2c01b82e5013a0e0400d8fe320ae18741d286cb095600e4036900720de178411f83e524260aba001c38307023d6437f90570c4a1874352801b1fc6020c02190050d161a4c01383a5074e0afc16092e300a6134c001910280a7014c741902a804f1a4c345802700da0bec15d80530bc1010e1c086a51fc6453c82b861d0036021c021868b1d89021e7f18381229e3d6437f90570c3a189404186a500364b8c762868b0d26388c02984d3081a440a041c3811e75010e71184670bc601b420792310759006e7a686cd0036010a039ce691c9e0c5c6ed40598d9e0162034c57903ea2d7c2b18b4680cb4b9c4dc400d801a029a031c00d011d0186006817e80bf00340434013801a004a015c00d005500060068000809b00340e2404b801a06f2024c00d0455011e006821e803b00340fd401b801a07a200cc00d03a9005e0e5800d808e013400684730032005c00d801d05b6017c44a804b00c2018c2b4804880c7017c486406180be225405d806900c20972025c0bb00d10126023804d001a11cc480804901422254005805f009614cc05980b111a6392c18c8d7480bf02bc02f40618e36258202fc07300be15442bd405f80e62254030805f0016018c032914906ee0df478492890af501ce44a800b071225c48a48061112a017c005806300ca0e0c1bb400d80c2017c0318065017201cc006849f01064bc48a480b506ed003603980b9017a00342d1808c817b01cc2d4808c80e702e444a800b00e644b404140b9817202ee0e9927e8173017c032849f1fbe15ea05ac895009a011c005923f205d02c648680b11201003600685ae8167012c02486c9021902c61e8893e815f142c04640ab8d820592053c6ad041a00da052c079014717444d840a181ea354a04dcb7109fe097204bc00b00f1023e00985ae80ef08f403b408d8092383a045d01701250226972800a810f12cc1238f2c810b12b4899407d8d463fc203cc70f137a01e487e897880f301e403e40819042209c756872f0f6e3c9a03ecec112d501e636085b900f21b8c1288feb12de195c1048fd51312190c03e861b0842107c4d2842f132501f639787b71eea3c9a03dcfdf132501e6424897c80ef4104186400d8a160034039cf590af20042006c55b0d4a1be430e87130ab61a9437c86231d9e193431b86fd1faa3f8428a85170a163d644e1800d06ce097444a89a513360bac4c4896b08b625f421084a50ae21a6c166830b04a204544b789bd24e61052006c00d13421ad44e340718c8625aa033d0170021004e2ad85b3002643f47f590171fbe01c407292372596007c033813480e305a4033c55913f10176046923680270174009854d16b9017631480130a9a2d7a019c5b904a620b2009c00f0ab200cc28d80130af2017401e8129264e097202ec01317190006000822680b300042fa4057800202ba028c0010b59011600081068087000485740418002040201bc0010d2900ce2d980330015004e2ac85b30af214d401e80130c52002c019847d006e058c564403784ba1a5c0058ac915f22c9c83083730c7e0204379901510ae29043f392b3012e4334504403385ae0df482f90370752452c017c309058d004e00584ab0a6a00bc314825d0956450434b8ac915f22e141b9863f08421bcc009884f12da200c76a828f141100be0008491091e04c40178343068a0f4a017c37d005e) (ReplayFast.packedGroup 5 0x2c004400380060034381802e80231b9402b80170125002600a864b0012423c4b94009802a00244b7825d001a1c0c00c838b00220e54011807d0145004600880148033005400687031d72028a00ac0151311002612e800d003a003412e80090712009a004c015001215744c44009802a00240088f3712f50046169897c80134cc480e825d12e600540068989137225ac4ea928d085618f40048993134a108c00840158d4a0974006801d1fc2005400180a52152003412e8009132626e44be807112d6107c8f3836700220baa00bc51f0019005612e800d003a003412e8f59063e479c78c8eb512e642a41b386370e0626e44b589a508b625f421080110cb6194c4b780db1379004612882cd0b6e1b7c00b873a801b003400c89c2801b0084006801916e5001e0038010801b00640068ec1141100360068555003209ac00a84370059006604b83892061005600a801900f2002c975912d15e5005608b80151faa2a7a00ac0191faa01e4371825d0d3216dc04b8141211e1a9c30e8535063e40b43868adb012629ec1678ae302c6129400a40199faa2be200ac6c320324602003c1d3202e02a480b802b03a6001c0e781bb006a028c3228015225a1a9c972838d211e02b429a802f005a1a142e18af11576006450083850635006632480c707aa006404f8cfe805b00b4504403583a6000c322402f84ba1c6c2d5402d819e032a015c1d30056405c051402b83a6002c80b806e804f479c00e402380ca25aa010c55b0019007638d89b0802f20543d590a10daa016a006c6a70015001e003800d03a6005c87e809700e9005e00381d3002b002c051400783a6005c87e8645071a0e7c00b807f0d5a3b8c8478619000e18740d58014802f00340e98075002e3f9c5454017873e40c200ac39f1dc6090c78082b1006d00361cf803903a6014400583a1001a0af41c6801d002e00543878fdf202e00ec82a8119023600845a28b5d170600145924021808e4d2200ac00d0072074c01a800a801b0054010801d0072074c005839f07421914970908f225a003430e862524ba0ac412e8019035612d41cc81f3013d00567f58020801b0c440ed801d002e00e4076805102a6002c1cf83a10dca3b8c970908f002a3c0426584c10c46449c020800c80434ce41cf803903a6014400583a106220074184824b0042026497084c704ba008c0168365070a0dbc38d80ca80430e8401c800b073e0c4403b80510072074c005839f06121a2c1d0824b0486007400b831100421c3c7ef901700761c5488080fd09be187425a88370b361bbc039401d807203b4005839f20be40dc16b802e802f014407f81530072))) (q (q (ReplayFast.packedGroup 4 0x40084029805200c628f802e80531c0c2bc801e80270c4400980038006097200fc03b0059004e38780191fbe008c015801d00263fac01040138caa1b0c088820901010046005802c801300a418340079fd6405c7ef90fd0e22074c00380630b62004400481688023017491b81b3003e13ba002c1ef1fd600147ef86c90d8e004483b801b03a64c3c17840119fd600147ef86c90d8e006c0e9845d22ee0eaa002c08b023200b4362808b0232006436480390022002c82f80211fbe128c0118005002d0046363899b20ee002a003c54d0ab215e4003800f0076074c00940078ab2153480b825d000e0d9c008802d134a26244cd8697253e01ea008c579007d001e7918fdf04ba15342ac8579006a0044003800f005a264c4d2897d12de1c3c87e80310846094c32e89bd12f215ac360820900660e4416787b525e9001e2bc85590a9a019c2bc800680233fac0078007800e004c01d400380060042020c003013500f600193268077000c01e4039800601d201bc00310c900d60018ab4805f000c5b8402d80062702015c0031689009e0018a948047000c5924021800628fa00ec003158d00660018b82801f000c0074013800615842858012802f000c5ae401580062e32004c151036d000e0018021001100469938b8c801b1914001c0030022) (ReplayFast.packedGroup 3 0x184010801d006e094c00440118062003600080058a16006a001c02d000212cc374800b00b2000c00a8435007a0972001c6e9000212cc02c86ad0006128c3638fe504be0094022803702ea0b64002865f045d00160108027003212e47224003805a05b400080031fca00841298fdf00461974363834909661ba4005805f00b205840138037103e1f143ce88230e1e006410480ab08c60a7a001c16d0692000425986e9005a002c02c800280030014000801e800b15e40068001805600040138007005e001400b856304ba1ad40208fdf004600b400580b702864ca440340058002009c0428010800300a400a8013000a)) (q (ReplayFast.packedGroup 1 0xec0074003800a000600180090001000e00180928013405c8334003823200060168011002a00047eb80230d8e00340178003002e02240058fe5004e) (ReplayFast.packedGroup 0 0xc0008579000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26899 : (runProg 6 (evenMask 217) (s26899,get4 s26899 0) p26899).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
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
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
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
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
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
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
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
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h56 h64 h78 h79 h95 h96 h106 h111 h120 h124
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s26899 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3732,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z914,Z5177,Z914,Z914⟩,⟨(R u4 Z1834 4),Z6190,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2716 u124 124),(R Z7431 u111 111),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4018 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1115,(R (R Z5477 u56 56) u120 120),Z1115,Z1115⟩,⟨Z2034,(R Z6498 u95 95),Z2034,Z2034⟩,⟨(R u121 Z2932 121),(R (R Z7779 u95 95) u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4540 u56 56) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1328,Z5717,Z1328,Z1328⟩,⟨(R Z2263 u42 42),Z6774,(R Z2263 u42 42),(R Z2263 u42 42)⟩,Z3209⟩,⟨⟨Z656,(R Z4841 u78 78),Z656,Z656⟩,⟨(R u96 Z1530 96),(R (R (R Z5863 u56 56) u120 120) u124 124),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2458,Z7053,Z2458,Z2458⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3786,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z967,Z5260,Z967,Z967⟩,⟨(R u53 Z1879 53),Z6270,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2739 117),Z7484,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z254,Z4134,Z254,Z254⟩,⟨Z1156,Z5533,Z1156,Z1156⟩,⟨(R Z2082 u120 120),(R Z6582 u95 95),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u57 Z2955 57)⟩,⟨⟨Z493,(R (R Z4658 u56 56) u120 120),Z493,Z493⟩,⟨Z1370,(R (R Z5743 u56 56) u120 120),Z1370,Z1370⟩,⟨Z2316,(R Z6809 u95 95),Z2316,Z2316⟩,Z3319⟩,⟨⟨Z672,(R Z4875 u78 78),Z672,Z672⟩,⟨(R u96 Z1649 96),Z5978,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u64 Z2474 64),Z7080,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3545⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3840,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1006 68),(R (R Z5309 u56 56) u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1948,(R Z6338 u111 111),Z1948,Z1948⟩,⟨(R u53 Z2762 53),(R Z7599 u95 95),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u79 Z316 79),Z4282,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u96 Z1216 96),Z5576,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2169 106),Z6658,(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u4 Z560 4),(R Z4697 u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1426 96),(R (R Z5807 u56 56) u120 120),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2358,Z6870,Z2358,Z2358⟩,Z3373⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R (R Z4899 u56 56) u78 78) u120 120),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R Z1736 u42 42),Z6046,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7170 u111 111),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3883,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1062 117),Z5396,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1990,(R Z6414 u95 95),Z1990,Z1990⟩,⟨(R u117 Z2844 117),(R Z7700 u95 95),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4398,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1277 121),Z5681,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2200,Z6732,Z2200,Z2200⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z599,(R (R Z4720 u56 56) u120 120),Z599,Z599⟩,⟨(R Z1497 u95 95),(R Z5835 u124 124),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R Z2398 u78 78),Z6953,(R Z2398 u78 78),(R Z2398 u78 78)⟩,Z3424⟩,⟨⟨Z864,Z5104,Z864,Z864⟩,⟨Z1802,Z6118,Z1802,Z1802⟩,⟨Z2660,Z7297,Z2660,Z2660⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3738,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z935,(R (R Z5189 u56 56) u120 120),Z935,Z935⟩,⟨(R u68 Z1848 68),Z6214,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2723 53),(R Z7450 u111 111),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4027 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1124,Z5488,Z1124,Z1124⟩,⟨(R Z2056 u56 56),Z6518,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2937 121),(R (R Z7794 u95 95) u111 111),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4604,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1337,(R (R Z5721 u56 56) u120 120),Z1337,Z1337⟩,⟨(R Z2268 u42 42),Z6780,(R Z2268 u42 42),(R Z2268 u42 42)⟩,(R u64 Z3221 64)⟩,⟨⟨Z660,(R (R (R Z4845 u56 56) u78 78) u120 120),Z660,Z660⟩,⟨(R u96 Z1539 96),(R (R (R Z5869 u56 56) u120 120) u124 124),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u64 Z2462 64),(R Z7059 u95 95),(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3799,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z976 4),Z5283,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1900 117),Z6286,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2743 117),Z7550,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z276 u78 78),Z4183,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1177 u95 95),Z5552,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u57 Z2099 57),(R Z6594 u95 95),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨(R u79 Z525 79),Z4670,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R Z1388 u95 95),(R Z5750 u124 124),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2321,(R Z6826 u111 111),Z2321,Z2321⟩,Z3331⟩,⟨⟨(R u79 Z733 79),(R Z4881 u78 78),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R Z5994 u95 95),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2498,Z7113,Z2498,Z2498⟩,Z3550⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3861,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1013 68),(R (R Z5336 u56 56) u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1961,Z6358,Z1961,Z1961⟩,⟨(R u117 Z2786 117),Z7612,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z330,(R (R Z4298 u56 56) u120 120),Z330,Z330⟩,⟨Z1235,(R (R Z5583 u56 56) u120 120),Z1235,Z1235⟩,⟨(R u106 Z2177 106),(R Z6678 u111 111),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u121 Z3038 121)⟩,⟨⟨(R u4 Z566 4),Z4708,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1447,(R Z5814 u124 124),Z1447,Z1447⟩,⟨Z2368,Z6888,Z2368,Z2368⟩,Z3382⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4903 u78 78),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1750,Z6062,Z1750,Z1750⟩,⟨Z2582,Z7223,Z2582,Z2582⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3891,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1069 117),(R (R Z5408 u56 56) u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2009,Z6434,Z2009,Z2009⟩,⟨(R u117 Z2848 117),Z7725,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4408 u56 56) u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1288,Z5687,Z1288,Z1288⟩,⟨Z2213,Z6738,Z2213,Z2213⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R Z621 u15 15),(R Z4763 u78 78),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1505,Z5842,Z1505,Z1505⟩,⟨Z2406,Z6978,Z2406,Z2406⟩,Z3430⟩,⟨⟨Z885,(R Z5145 u124 124),Z885,Z885⟩,⟨Z1813,(R Z6134 u95 95),Z1813,Z1813⟩,⟨Z2665,(R Z7304 u111 111),Z2665,Z2665⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3749,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z948,(R (R Z5204 u56 56) u120 120),Z948,Z948⟩,⟨(R u68 Z1857 68),Z6234,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2728 53),(R (R Z7458 u95 95) u111 111),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R (R Z4034 u56 56) u78 78) u120 120),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1128,(R (R Z5499 u56 56) u120 120),Z1128,Z1128⟩,⟨Z2065,Z6546,Z2065,Z2065⟩,⟨(R u121 Z2943 121),(R Z7834 u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z461,Z4616,Z461,Z461⟩,⟨Z1341,Z5725,Z1341,Z1341⟩,⟨Z2273,(R Z6784 u95 95),Z2273,Z2273⟩,(R (R (R Z3260 u95 95) u111 111) u128 128)⟩,⟨⟨Z664,(R Z4851 u78 78),Z664,Z664⟩,⟨Z1564,Z5954,Z1564,Z1564⟩,⟨(R u64 Z2466 64),Z7066,(R u64 Z2466 64),(R u64 Z2466 64)⟩,Z3503⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3806,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z984 4),Z5297,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1913 117),Z6306,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2748 117),Z7574,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z291,Z4236,Z291,Z291⟩,⟨(R Z1181 u95 95),Z5559,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6618 u111 111),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u57 Z3000 57)⟩,⟨⟨Z535,(R (R Z4680 u56 56) u120 120),Z535,Z535⟩,⟨(R Z1392 u95 95),(R Z5793 u124 124),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2346,Z6844,Z2346,Z2346⟩,Z3341⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R (R (R Z4885 u56 56) u78 78) u120 120),(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨(R u65 Z1689 65),Z6014,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2504 u111 111) u128 128),(R Z7134 u111 111),(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,Z3574⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3874,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u53 Z1032 53),Z5362,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1968,Z6378,Z1968,Z1968⟩,⟨Z2806,(R Z7630 u111 111),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4354 u56 56) u120 120),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1250 57),Z5656,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u106 Z2185 106),(R Z6702 u111 111),(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R Z3050 u124 124)⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4712 u56 56) u120 120) u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1471,Z5822,Z1471,Z1471⟩,⟨Z2377,Z6896,Z2377,Z2377⟩,Z3390⟩,⟨⟨(R u79 Z793 79),(R (R Z5069 u56 56) u120 120),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1782,Z6082,Z1782,Z1782⟩,⟨Z2610,(R Z7248 u95 95),Z2610,Z2610⟩,Z3632⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z3978 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1093,(R (R Z5414 u56 56) u120 120),Z1093,Z1093⟩,⟨(R Z2024 u111 111),Z6454,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z2917 57),Z7748,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4482,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1302,Z5692,Z1302,Z1302⟩,⟨(R Z2236 u111 111),(R Z6745 u111 111),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u64 Z3174 64)⟩,⟨⟨(R u79 Z638 79),(R Z4792 u78 78),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1509,(R (R Z5848 u56 56) u120 120),Z1509,Z1509⟩,⟨Z2413,(R Z7001 u95 95),Z2413,Z2413⟩,Z3451⟩,⟨⟨Z894,(R Z5162 u124 124),Z894,Z894⟩,⟨Z1817,Z6154,Z1817,Z1817⟩,⟨Z2675,Z7401,Z2675,Z2675⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3775,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z958,(R (R Z5218 u56 56) u120 120),Z958,Z958⟩,⟨(R u68 Z1863 68),Z6250,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2735 53),(R Z7476 u111 111),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z249,(R (R Z4039 u78 78) u124 124),Z249,Z249⟩,⟨Z1137,(R Z5506 u124 124),Z1137,Z1137⟩,⟨Z2078,Z6562,Z2078,Z2078⟩,(R u57 Z2948 57)⟩,⟨⟨(R u106 Z470 106),(R Z4638 u124 124),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1358,Z5731,Z1358,Z1358⟩,⟨(R Z2293 u124 124),(R Z6790 u111 111),(R Z2293 u124 124),(R Z2293 u124 124)⟩,(R u64 Z3267 64)⟩,⟨⟨Z668,(R Z4870 u78 78),Z668,Z668⟩,⟨(R (R Z1574 u15 15) u32 32),Z5966,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u64 Z2470 64),(R Z7073 u95 95),(R u64 Z2470 64),(R u64 Z2470 64)⟩,Z3534⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3833,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z990 4),(R (R Z5303 u56 56) u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1935,Z6322,Z1935,Z1935⟩,⟨(R u53 Z2758 53),Z7584,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z304,Z4252,Z304,Z304⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z5568 u56 56) u120 120),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u121 Z2126 121),Z6638,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u4 Z548 4),Z4690,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1415 u32 32),(R (R Z5798 u56 56) u120 120),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2351,(R Z6852 u95 95),Z2351,Z2351⟩,Z3355⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R Z4890 u56 56) u78 78) u120 120),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1706,Z6030,Z1706,Z1706⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7142 u95 95) u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3583⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3878,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1053 117),(R (R Z5386 u56 56) u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1977,Z6394,Z1977,Z1977⟩,⟨(R u53 Z2820 53),(R Z7688 u95 95),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4374,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1270 121),Z5673,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,(R Z6722 u95 95),Z2189,Z2189⟩,Z3072⟩,⟨⟨(R u68 Z589 68),(R (R Z4716 u56 56) u120 120),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1481,(R (R Z5828 u56 56) u120 120),Z1481,Z1481⟩,⟨(R u106 Z2385 106),Z6934,(R u106 Z2385 106),(R u106 Z2385 106)⟩,Z3417⟩,⟨⟨(R u65 Z843 65),(R Z5085 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1790,Z6102,Z1790,Z1790⟩,⟨Z2635,(R Z7280 u111 111),Z2635,Z2635⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4002 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1102,(R (R Z5427 u56 56) u120 120),Z1102,Z1102⟩,⟨(R Z2028 u111 111),Z6478,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2927 57),Z7761,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4520,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1313,(R (R Z5704 u56 56) u120 120),Z1313,Z1313⟩,⟨(R Z2240 u111 111),Z6768,(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R Z3205 u128 128)⟩,⟨⟨(R Z650 u78 78),(R (R (R Z4809 u56 56) u78 78) u120 120),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1519,(R (R (R Z5857 u56 56) u120 120) u124 124),Z1519,Z1519⟩,⟨Z2454,Z7010,Z2454,Z2454⟩,Z3471⟩,⟨⟨Z903,Z5170,Z903,Z903⟩,⟨(R u4 Z1827 4),Z6174,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2696,Z7411,Z2696,Z2696⟩,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3733,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z915,(R (R Z5179 u56 56) u120 120),Z915,Z915⟩,⟨(R u4 Z1836 4),Z6194,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R (R Z2717 u120 120) u124 124),Z7432,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4022 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1116,(R Z5478 u124 124),Z1116,Z1116⟩,⟨Z2052,Z6506,Z2052,Z2052⟩,⟨(R u121 Z2933 121),(R (R Z7784 u95 95) u111 111),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4592,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1331,Z5718,Z1331,Z1331⟩,⟨(R Z2264 u42 42),Z6775,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3211⟩,⟨⟨Z657,(R Z4842 u78 78),Z657,Z657⟩,⟨Z1533,(R (R Z5864 u56 56) u120 120),Z1533,Z1533⟩,⟨Z2459,Z7055,Z2459,Z2459⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3789,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z969,(R (R Z5264 u56 56) u120 120),Z969,Z969⟩,⟨(R u53 Z1885 53),Z6274,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2740 117),Z7491,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z264,Z4142,Z264,Z264⟩,⟨Z1158,(R (R Z5538 u56 56) u120 120),Z1158,Z1158⟩,⟨Z2083,(R Z6586 u95 95),Z2083,Z2083⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z514 u15 15),(R (R Z4659 u56 56) u120 120),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1375,(R (R (R Z5747 u56 56) u120 120) u124 124),Z1375,Z1375⟩,⟨Z2318,Z6816,Z2318,Z2318⟩,Z3321⟩,⟨⟨Z676,(R Z4876 u78 78),Z676,Z676⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5982,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2491,Z7085,Z2491,Z2491⟩,Z3546⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3841,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1008 68),(R Z5310 u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1949,Z6342,Z1949,Z1949⟩,⟨(R u53 Z2763 53),(R Z7601 u95 95),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u79 Z321 79),Z4286,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u96 Z1219 96),(R (R Z5577 u56 56) u120 120),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u106 Z2173 106),(R Z6662 u111 111),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u4 Z561 4),(R Z4698 u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1431 96),(R (R (R Z5811 u56 56) u120 120) u124 124),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2362,(R Z6878 u111 111),Z2362,Z2362⟩,Z3375⟩,⟨⟨(R Z780 u15 15),(R (R (R Z4900 u56 56) u78 78) u120 120),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1744,Z6050,Z1744,Z1744⟩,⟨Z2560,Z7205,Z2560,Z2560⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3884,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1064 117),(R (R Z5399 u56 56) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1995,Z6422,Z1995,Z1995⟩,⟨(R u117 Z2845 117),(R Z7701 u95 95),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4405 u56 56) u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1279 121),(R (R Z5683 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2207,Z6733,Z2207,Z2207⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z609,(R Z4722 u124 124),Z609,Z609⟩,⟨Z1498,(R Z5836 u124 124),Z1498,Z1498⟩,⟨Z2402,Z6966,Z2402,Z2402⟩,Z3425⟩,⟨⟨Z875,(R (R Z5111 u56 56) u120 120),Z875,Z875⟩,⟨Z1803,Z6122,Z1803,Z1803⟩,⟨Z2661,(R Z7298 u95 95),Z2661,Z2661⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3739,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z938,(R Z5190 u124 124),Z938,Z938⟩,⟨(R u68 Z1851 68),Z6218,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2724 53),Z7451,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4028 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1125,(R (R Z5490 u56 56) u120 120),Z1125,Z1125⟩,⟨Z2058,(R Z6522 u111 111),Z2058,Z2058⟩,⟨(R u121 Z2938 121),Z7797,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z436,(R (R Z4606 u56 56) u120 120),Z436,Z436⟩,⟨Z1338,(R Z5722 u124 124),Z1338,Z1338⟩,⟨(R u106 Z2269 106),Z6781,(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3237⟩,⟨⟨Z661,(R (R Z4846 u78 78) u124 124),Z661,Z661⟩,⟨(R u96 Z1541 96),(R (R (R Z5870 u56 56) u120 120) u124 124),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2463,Z7063,Z2463,Z2463⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3801,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z978 4),(R (R Z5288 u56 56) u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1905 117),Z6294,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2744 117),Z7562,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z279 u78 78),Z4186,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1178,(R (R Z5555 u56 56) u120 120),Z1178,Z1178⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6602,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u79 Z526 79),Z4674,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R Z1389 u95 95),Z5752,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2342 u111 111),Z6827,(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3335⟩,⟨⟨(R u79 Z736 79),(R Z4882 u78 78),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z6002,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨(R (R Z2501 u111 111) u128 128),(R Z7115 u111 111),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,Z3566⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3866,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1015 68),Z5339,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1963,Z6362,Z1963,Z1963⟩,⟨(R u117 Z2787 117),(R Z7615 u111 111),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z334,Z4310,Z334,Z334⟩,⟨(R u57 Z1239 57),(R Z5585 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2180 106),Z6682,(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4709 u56 56) u120 120) u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1450,Z5817,Z1450,Z1450⟩,⟨(R Z2370 u42 42),Z6889,(R Z2370 u42 42),(R Z2370 u42 42)⟩,Z3384⟩,⟨⟨(R Z784 u32 32),Z5058,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u106 Z1755 106),(R Z6066 u95 95),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2585,Z7238,Z2585,Z2585⟩,Z3611⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3950,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1076,Z5411,Z1076,Z1076⟩,⟨Z2010,(R Z6438 u111 111),Z2010,Z2010⟩,⟨(R Z2857 u120 120),(R Z7730 u111 111),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4410 u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1296,Z5688,Z1296,Z1296⟩,⟨Z2215,(R Z6739 u95 95),Z2215,Z2215⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R Z622 u15 15),(R (R (R Z4764 u56 56) u78 78) u120 120),(R Z622 u15 15),(R Z622 u15 15)⟩,⟨Z1506,(R (R Z5843 u56 56) u120 120),Z1506,Z1506⟩,⟨Z2407,Z6980,Z2407,Z2407⟩,Z3441⟩,⟨⟨Z887,Z5157,Z887,Z887⟩,⟨Z1814,Z6142,Z1814,Z1814⟩,⟨Z2666,Z7305,Z2666,Z2666⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z952,Z5207,Z952,Z952⟩,⟨(R u68 Z1859 68),Z6238,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2729 53),(R Z7459 u95 95),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R (R Z4035 u56 56) u78 78) u120 120),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1129,(R (R (R Z5503 u56 56) u120 120) u124 124),Z1129,Z1129⟩,⟨Z2067,Z6550,Z2067,Z2067⟩,⟨(R u121 Z2944 121),(R Z7843 u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z462 u42 42),Z4626,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1346,(R (R Z5728 u56 56) u120 120),Z1346,Z1346⟩,⟨Z2275,Z6787,Z2275,Z2275⟩,(R (R (R Z3261 u95 95) u111 111) u128 128)⟩,⟨⟨Z665,(R (R (R Z4855 u56 56) u78 78) u120 120),Z665,Z665⟩,⟨Z1566,Z5958,Z1566,Z1566⟩,⟨Z2467,Z7069,Z2467,Z2467⟩,Z3505⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3809,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z986 4),Z5298,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1914 117),Z6310,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2751 117),Z7576,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z297,(R (R Z4238 u56 56) u120 120),Z297,Z297⟩,⟨Z1182,(R (R Z5562 u56 56) u120 120),Z1182,Z1182⟩,⟨(R u121 Z2121 121),Z6622,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u79 Z538 79),(R Z4681 u124 124),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R Z1393 u95 95),Z5794,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2347 u111 111),(R Z6845 u111 111),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3351⟩,⟨⟨(R (R (R u79 Z754 79) u95 95) u111 111),(R (R Z4886 u78 78) u124 124),(R (R (R u79 Z754 79) u95 95) u111 111),(R (R (R u79 Z754 79) u95 95) u111 111)⟩,⟨(R u65 Z1692 65),(R Z6017 u111 111),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2505 u111 111) u128 128),Z7135,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3575⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3875,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u53 Z1038 53),Z5368,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1971,Z6382,Z1971,Z1971⟩,⟨(R u53 Z2817 53),(R Z7656 u95 95),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4356 u56 56) u120 120),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1251 57),(R (R Z5659 u56 56) u120 120),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u106 Z2186 106),Z6716,(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R u64 Z3069 64)⟩,⟨⟨(R u68 Z583 68),(R (R Z4713 u56 56) u120 120),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1472,Z5823,Z1472,Z1472⟩,⟨(R u106 Z2379 106),(R Z6914 u111 111),(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3412⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z5072,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1787,Z6086,Z1787,Z1787⟩,⟨Z2611,(R Z7259 u95 95),Z2611,Z2611⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z3986 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1097,(R Z5415 u124 124),Z1097,Z1097⟩,⟨(R Z2025 u111 111),Z6466,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 Z2918 57),(R Z7751 u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z384,Z4490,Z384,Z384⟩,⟨Z1305,(R (R Z5694 u56 56) u120 120),Z1305,Z1305⟩,⟨(R Z2237 u111 111),Z6746,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3183⟩,⟨⟨(R u79 Z639 79),(R (R (R Z4795 u56 56) u78 78) u120 120),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1510,(R (R Z5849 u56 56) u120 120),Z1510,Z1510⟩,⟨Z2415,(R Z7005 u95 95),Z2415,Z2415⟩,Z3456⟩,⟨⟨Z895,Z5164,Z895,Z895⟩,⟨Z1818,(R Z6158 u111 111),Z1818,Z1818⟩,⟨Z2681,(R Z7402 u95 95),Z2681,Z2681⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3778,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z961,Z5228,Z961,Z961⟩,⟨(R u68 Z1864 68),Z6254,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2736 53),Z7479,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z250,(R Z4046 u78 78),Z250,Z250⟩,⟨Z1146,(R Z5507 u124 124),Z1146,Z1146⟩,⟨(R Z2079 u120 120),(R Z6570 u95 95),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u106 Z476 106),Z4642,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1363,(R (R Z5734 u56 56) u120 120),Z1363,Z1363⟩,⟨Z2295,Z6791,Z2295,Z2295⟩,(R u64 Z3270 64)⟩,⟨⟨Z669,(R (R (R Z4872 u56 56) u78 78) u120 120),Z669,Z669⟩,⟨(R u96 Z1643 96),Z5969,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u64 Z2471 64),Z7077,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3538⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3835,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z999 68),Z5305,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1937,Z6326,Z1937,Z1937⟩,⟨(R u53 Z2759 53),(R Z7588 u95 95),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z306 u15 15),Z4258,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R (R Z1208 u32 32) u56 56),Z5571,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u121 Z2128 121),(R Z6642 u111 111),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u4 Z551 4),Z4692,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1420 u32 32),Z5801,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2352,(R (R Z6853 u95 95) u111 111),Z2352,Z2352⟩,Z3357⟩,⟨⟨Z758,(R (R Z4891 u78 78) u124 124),Z758,Z758⟩,⟨Z1712,Z6034,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7143 u95 95),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3585⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3880,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1056 117),Z5389,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1982,Z6402,Z1982,Z1982⟩,⟨(R u53 Z2821 53),Z7692,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4378,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1271 121),(R (R Z5676 u56 56) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2194,Z6724,Z2194,Z2194⟩,Z3076⟩,⟨⟨(R u68 Z590 68),(R (R Z4717 u56 56) u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1490,(R (R (R Z5832 u56 56) u120 120) u124 124),Z1490,Z1490⟩,⟨(R u106 Z2386 106),Z6938,(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3418⟩,⟨⟨(R u65 Z849 65),Z5087,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1794,Z6106,Z1794,Z1794⟩,⟨Z2639,Z7285,Z2639,Z2639⟩,Z3642⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4008 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1103,(R (R Z5450 u56 56) u120 120),Z1103,Z1103⟩,⟨(R Z2029 u111 111),(R Z6482 u111 111),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2928 57),(R Z7763 u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4524,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1317,(R Z5705 u124 124),Z1317,Z1317⟩,⟨(R Z2241 u111 111),Z6769,(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R Z3206 u128 128)⟩,⟨⟨Z653,(R Z4814 u78 78),Z653,Z653⟩,⟨Z1520,(R (R Z5858 u56 56) u120 120),Z1520,Z1520⟩,⟨Z2455,(R Z7013 u111 111),Z2455,Z2455⟩,Z3472⟩,⟨⟨Z908,Z5171,Z908,Z908⟩,⟨(R u4 Z1828 4),Z6178,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R Z2713 u120 120) u124 124),Z7421,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3735,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z916,(R (R (R Z5187 u56 56) u120 120) u124 124),Z916,Z916⟩,⟨(R u4 Z1837 4),Z6206,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R (R Z2718 u120 120) u124 124),Z7447,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4023 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1119,(R (R Z5484 u56 56) u120 120),Z1119,Z1119⟩,⟨(R Z2053 u56 56),Z6510,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2934 121),(R Z7789 u95 95),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4596,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1335,Z5719,Z1335,Z1335⟩,⟨(R Z2265 u42 42),(R Z6776 u111 111),(R Z2265 u42 42),(R Z2265 u42 42)⟩,(R u64 Z3219 64)⟩,⟨⟨Z658,(R Z4843 u78 78),Z658,Z658⟩,⟨Z1535,(R (R Z5865 u56 56) u120 120),Z1535,Z1535⟩,⟨(R u64 Z2460 64),Z7057,(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3791,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z970,Z5266,Z970,Z970⟩,⟨(R u53 Z1888 53),Z6278,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2741 117),Z7499,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z270,Z4166,Z270,Z270⟩,⟨Z1161,(R Z5539 u124 124),Z1161,Z1161⟩,⟨(R u57 Z2095 57),(R (R Z6589 u95 95) u111 111),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R Z515 u15 15),(R (R Z4660 u56 56) u120 120),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1377,(R (R Z5748 u56 56) u120 120),Z1377,Z1377⟩,⟨Z2319,(R Z6820 u95 95),Z2319,Z2319⟩,Z3323⟩,⟨⟨Z677,(R (R (R Z4879 u56 56) u78 78) u120 120),Z677,Z677⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z5986,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2493,(R Z7098 u95 95),Z2493,Z2493⟩,Z3547⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3854,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1010 68),(R Z5311 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1955,Z6350,Z1955,Z1955⟩,⟨(R u117 Z2784 117),(R (R Z7602 u95 95) u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u79 Z322 79),Z4290,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u96 Z1222 96),(R (R (R Z5581 u56 56) u120 120) u124 124),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u106 Z2174 106),Z6666,(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u4 Z563 4),(R Z4699 u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1432 96),(R (R Z5812 u56 56) u120 120),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2363,Z6879,Z2363,Z2363⟩,Z3376⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R (R Z4901 u78 78) u124 124),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u106 Z1746 106),Z6054,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2576,Z7217,Z2576,Z2576⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3885,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1065 117),Z5402,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1998,Z6426,Z1998,Z1998⟩,⟨(R u117 Z2846 117),(R Z7703 u95 95),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4406 u56 56) u120 120),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1280 121),(R Z5684 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2210,Z6735,Z2210,Z2210⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z619,(R Z4726 u124 124),Z619,Z619⟩,⟨(R Z1499 u95 95),Z5837,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2403,Z6967,Z2403,Z2403⟩,Z3427⟩,⟨⟨Z879,Z5114,Z879,Z879⟩,⟨Z1805,Z6126,Z1805,Z1805⟩,⟨Z2662,Z7302,Z2662,Z2662⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3741,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z940,(R Z5191 u124 124),Z940,Z940⟩,⟨(R u68 Z1853 68),(R Z6222 u111 111),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2725 53),(R Z7456 u95 95),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4031 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1126,Z5493,Z1126,Z1126⟩,⟨Z2060,Z6526,Z2060,Z2060⟩,⟨(R u121 Z2939 121),(R Z7800 u111 111),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z440,(R (R Z4608 u56 56) u120 120),Z440,Z440⟩,⟨Z1339,Z5723,Z1339,Z1339⟩,⟨(R u106 Z2270 106),Z6782,(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨Z662,(R Z4847 u78 78),Z662,Z662⟩,⟨Z1544,(R (R Z5871 u56 56) u120 120),Z1544,Z1544⟩,⟨(R u64 Z2464 64),Z7064,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3500⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3803,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z980 4),(R (R Z5294 u56 56) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1909 117),Z6298,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2745 117),(R Z7564 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z280 u78 78),Z4190,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1179 u95 95),(R Z5556 u124 124),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6606,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨(R u79 Z531 79),Z4676,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R Z1390 u95 95),Z5789,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2344 u111 111),(R Z6836 u111 111),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3337⟩,⟨⟨(R u79 Z742 79),(R Z4883 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R u96 Z1658 96) u128 128),Z6006,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R Z2502 u111 111),Z7116,(R Z2502 u111 111),(R Z2502 u111 111)⟩,Z3568⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3868,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1016 68),Z5356,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1965,(R Z6366 u95 95),Z1965,Z1965⟩,⟨(R u117 Z2788 117),(R Z7620 u111 111),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4314,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1242 57),Z5586,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2183 106),(R Z6690 u111 111),(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u121 Z3040 121)⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4710 u56 56) u120 120) u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1469,(R (R Z5819 u56 56) u120 120),Z1469,Z1469⟩,⟨(R u106 Z2375 106),(R Z6892 u95 95),(R u106 Z2375 106),(R u106 Z2375 106)⟩,Z3385⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z5059,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1761,Z6074,Z1761,Z1761⟩,⟨Z2607,Z7242,Z2607,Z2607⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3954,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1088,(R (R (R Z5412 u56 56) u120 120) u124 124),Z1088,Z1088⟩,⟨Z2016,Z6442,Z2016,Z2016⟩,⟨(R u57 Z2914 57),(R (R Z7738 u95 95) u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4414,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1299,(R (R Z5689 u56 56) u120 120),Z1299,Z1299⟩,⟨Z2224,Z6743,Z2224,Z2224⟩,Z3158⟩,⟨⟨(R Z623 u15 15),(R Z4766 u78 78),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1507,Z5845,Z1507,Z1507⟩,⟨Z2409,Z6986,Z2409,Z2409⟩,Z3443⟩,⟨⟨Z888,Z5158,Z888,Z888⟩,⟨Z1815,Z6146,Z1815,Z1815⟩,⟨Z2668,Z7310,Z2668,Z2668⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3757,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z954,Z5215,Z954,Z954⟩,⟨(R u68 Z1860 68),Z6242,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2731 53),Z7474,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z225,(R (R (R Z4036 u56 56) u78 78) u120 120),Z225,Z225⟩,⟨Z1134,(R (R Z5504 u56 56) u120 120),Z1134,Z1134⟩,⟨Z2071,Z6554,Z2071,Z2071⟩,⟨(R u121 Z2945 121),(R Z7846 u111 111),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4634 u56 56) u120 120),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1347,(R Z5729 u124 124),Z1347,Z1347⟩,⟨(R u106 Z2279 106),Z6788,(R u106 Z2279 106),(R u106 Z2279 106)⟩,(R (R Z3263 u95 95) u111 111)⟩,⟨⟨Z666,(R Z4858 u78 78),Z666,Z666⟩,⟨Z1568,Z5962,Z1568,Z1568⟩,⟨(R u64 Z2468 64),Z7071,(R u64 Z2468 64),(R u64 Z2468 64)⟩,Z3527⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3823,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z987 4),(R (R Z5299 u56 56) u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1917 117),(R Z6314 u95 95),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2752 117),Z7578,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4242 u124 124),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R Z1203 u32 32),Z5564,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2123 121),Z6630,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3002 57)⟩,⟨⟨Z543,(R Z4682 u124 124),Z543,Z543⟩,⟨Z1394,Z5795,Z1394,Z1394⟩,⟨Z2348,Z6846,Z2348,Z2348⟩,Z3352⟩,⟨⟨(R (R (R u79 Z755 79) u95 95) u111 111),(R Z4887 u78 78),(R (R (R u79 Z755 79) u95 95) u111 111),(R (R (R u79 Z755 79) u95 95) u111 111)⟩,⟨(R u65 Z1698 65),(R Z6018 u111 111),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2506 u128 128),(R Z7140 u95 95),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3577⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3876,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u53 Z1041 53),(R (R Z5369 u56 56) u120 120),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1974,Z6386,Z1974,Z1974⟩,⟨(R u53 Z2818 53),(R Z7658 u95 95),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4366,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1265 121),(R Z5660 u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u106 Z2187 106),Z6718,(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R u64 Z3070 64)⟩,⟨⟨(R u68 Z586 68),(R (R Z4714 u56 56) u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1473,(R (R Z5824 u56 56) u120 120),Z1473,Z1473⟩,⟨(R u106 Z2380 106),Z6932,(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3413⟩,⟨⟨(R u1 Z814 1),Z5081,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1788,(R Z6090 u111 111),Z1788,Z1788⟩,⟨Z2623,(R Z7261 u95 95),Z2623,Z2623⟩,Z3637⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z3988 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1100,Z5417,Z1100,Z1100⟩,⟨Z2026,Z6470,Z2026,Z2026⟩,⟨(R u57 Z2920 57),Z7755,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z387,(R (R Z4498 u56 56) u120 120),Z387,Z387⟩,⟨Z1310,(R (R (R Z5702 u56 56) u120 120) u124 124),Z1310,Z1310⟩,⟨(R Z2238 u111 111),Z6764,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3203⟩,⟨⟨(R u79 Z640 79),(R (R Z4796 u78 78) u124 124),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1517,Z5852,Z1517,Z1517⟩,⟨Z2418,(R (R Z7006 u95 95) u111 111),Z2418,Z2418⟩,Z3469⟩,⟨⟨Z899,Z5165,Z899,Z899⟩,⟨(R u4 Z1822 4),Z6162,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2690,Z7407,Z2690,Z2690⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3780,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z964,(R (R Z5231 u56 56) u120 120),Z964,Z964⟩,⟨Z1871,(R Z6258 u95 95),Z1871,Z1871⟩,⟨(R u117 Z2737 117),(R Z7480 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z251,Z4122,Z251,Z251⟩,⟨Z1151,Z5508,Z1151,Z1151⟩,⟨(R Z2080 u120 120),(R Z6574 u95 95),(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u106 Z482 106),Z4646,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1364,Z5737,Z1364,Z1364⟩,⟨Z2299,Z6796,Z2299,Z2299⟩,(R u64 Z3276 64)⟩,⟨⟨Z670,(R (R Z4873 u78 78) u124 124),Z670,Z670⟩,⟨(R u96 Z1644 96),Z5970,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2472,Z7078,Z2472,Z2472⟩,Z3540⟩⟩,⟨⟨⟨Z88,Z3837,Z88,Z88⟩,⟨(R u68 Z1002 68),(R (R (R Z5307 u56 56) u120 120) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1939,Z6330,Z1939,Z1939⟩,⟨(R u53 Z2760 53),Z7592,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z310,Z4266,Z310,Z310⟩,⟨(R u96 Z1210 96),Z5572,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u106 Z2163 106),Z6646,(R u106 Z2163 106),(R u106 Z2163 106)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u4 Z555 4),(R (R Z4694 u56 56) u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1421 96),(R (R Z5803 u56 56) u120 120),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2356,(R Z6854 u95 95),Z2356,Z2356⟩,Z3359⟩,⟨⟨Z771,(R (R (R Z4894 u56 56) u78 78) u120 120),Z771,Z771⟩,⟨(R Z1734 u42 42),Z6038,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7156,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3586⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3881,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1058 117),Z5390,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1984,Z6406,Z1984,Z1984⟩,⟨(R u53 Z2822 53),Z7695,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4388,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1274 121),Z5679,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2196,Z6726,Z2196,Z2196⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u68 Z592 68),(R (R Z4718 u56 56) u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1495 u95 95),(R (R Z5833 u56 56) u120 120),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2388,Z6941,Z2388,Z2388⟩,Z3420⟩,⟨⟨(R u65 Z851 65),Z5088,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1796,Z6110,Z1796,Z1796⟩,⟨Z2649,Z7294,Z2649,Z2649⟩,Z3644⟩⟩,⟨⟨⟨Z175,(R Z4014 u78 78),Z175,Z175⟩,⟨Z1113,Z5452,Z1113,Z1113⟩,⟨Z2030,Z6486,Z2030,Z2030⟩,⟨(R u57 Z2929 57),Z7764,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4528,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1325,(R Z5706 u124 124),Z1325,Z1325⟩,⟨Z2242,(R Z6770 u95 95),Z2242,Z2242⟩,(R Z3207 u128 128)⟩,⟨⟨Z654,(R (R (R Z4822 u56 56) u78 78) u120 120),Z654,Z654⟩,⟨(R u96 Z1527 96),(R (R Z5859 u56 56) u120 120),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2456,Z7020,Z2456,Z2456⟩,Z3473⟩,⟨⟨Z911,(R (R Z5174 u56 56) u120 120),Z911,Z911⟩,⟨(R u4 Z1831 4),Z6182,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R Z2714 u120 120) u124 124),(R Z7425 u95 95),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3737,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,(R (R Z5188 u56 56) u120 120),Z917,Z917⟩,⟨(R u4 Z1838 4),Z6210,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2722 53),Z7449,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4026 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1123,Z5486,Z1123,Z1123⟩,⟨(R Z2055 u56 56),Z6514,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2936 121),(R (R Z7791 u95 95) u111 111),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4600,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1336,Z5720,Z1336,Z1336⟩,⟨(R Z2266 u42 42),Z6777,(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R u64 Z3220 64)⟩,⟨⟨Z659,(R Z4844 u78 78),Z659,Z659⟩,⟨(R u96 Z1537 96),(R Z5866 u124 124),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2461,Z7058,Z2461,Z2461⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3792,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z973 4),(R (R Z5281 u56 56) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1891 53),(R Z6282 u111 111),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2742 117),(R Z7522 u95 95),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4174 u56 56) u120 120),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R Z1176 u95 95),Z5551,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u57 Z2097 57),(R (R Z6590 u95 95) u111 111),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u121 Z2979 121)⟩,⟨⟨Z517,Z4666,Z517,Z517⟩,⟨Z1387,(R (R Z5749 u56 56) u120 120),Z1387,Z1387⟩,⟨Z2320,Z6824,Z2320,Z2320⟩,Z3327⟩,⟨⟨(R u79 Z732 79),(R (R Z4880 u78 78) u124 124),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z5990,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2495,(R Z7109 u95 95),Z2495,Z2495⟩,Z3548⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3860,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1012 68),Z5312,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1959,Z6354,Z1959,Z1959⟩,⟨(R u117 Z2785 117),(R Z7603 u95 95),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u79 Z327 79),Z4296,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R Z1231 u120 120),(R (R Z5582 u56 56) u120 120),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u106 Z2175 106),Z6674,(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u4 Z564 4),Z4706,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1444 u124 124),(R (R Z5813 u56 56) u120 120),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2364,(R Z6881 u111 111),Z2364,Z2364⟩,Z3380⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R (R Z4902 u78 78) u124 124),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R u106 Z1749 106),Z6058,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2581,Z7221,Z2581,Z2581⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3886,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1067 117),(R (R Z5404 u56 56) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2004,Z6430,Z2004,Z2004⟩,⟨(R u117 Z2847 117),(R Z7724 u111 111),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4407 u56 56) u120 120),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1282,Z5685,Z1282,Z1282⟩,⟨Z2212,Z6737,Z2212,Z2212⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R Z620 u15 15),Z4730,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1500,(R (R Z5839 u56 56) u120 120),Z1500,Z1500⟩,⟨Z2404,Z6977,Z2404,Z2404⟩,Z3428⟩,⟨⟨Z882,(R (R Z5134 u56 56) u120 120),Z882,Z882⟩,⟨Z1808,Z6130,Z1808,Z1808⟩,⟨Z2663,Z7303,Z2663,Z2663⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3746,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z941,Z5192,Z941,Z941⟩,⟨(R u68 Z1854 68),Z6226,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2726 53),(R Z7457 u95 95),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4032 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1127,Z5494,Z1127,Z1127⟩,⟨Z2061,Z6542,Z2061,Z2061⟩,⟨(R u121 Z2942 121),(R Z7805 u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z452,(R Z4612 u124 124),Z452,Z452⟩,⟨Z1340,Z5724,Z1340,Z1340⟩,⟨(R u106 Z2272 106),Z6783,(R u106 Z2272 106),(R u106 Z2272 106)⟩,(R (R Z3259 u95 95) u128 128)⟩,⟨⟨Z663,(R Z4850 u78 78),Z663,Z663⟩,⟨(R Z1551 u78 78),(R Z5872 u124 124),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2465,(R Z7065 u111 111),Z2465,Z2465⟩,Z3501⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3805,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z982 4),Z5296,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1911 117),Z6302,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2747 117),Z7573,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z281,Z4198,Z281,Z281⟩,⟨(R Z1180 u95 95),Z5558,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6614,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z2999⟩,⟨⟨(R u79 Z532 79),(R (R Z4678 u56 56) u120 120),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1391,(R (R Z5792 u56 56) u120 120),Z1391,Z1391⟩,⟨(R Z2345 u111 111),Z6842,(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3339⟩,⟨⟨(R (R u79 Z752 79) u95 95),(R Z4884 u78 78),(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨(R u1 Z1663 1),Z6010,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2503 u111 111) u128 128),Z7133,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3570⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3873,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u53 Z1027 53),(R (R Z5359 u56 56) u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1967,Z6374,Z1967,Z1967⟩,⟨(R u117 Z2789 117),Z7625,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4336,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1248 57),Z5655,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2184 106),Z6694,(R u106 Z2184 106),(R u106 Z2184 106)⟩,(R u121 Z3041 121)⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4711 u56 56) u120 120) u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1470,Z5821,Z1470,Z1470⟩,⟨Z2376,Z6895,Z2376,Z2376⟩,Z3386⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z5066,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1765,Z6078,Z1765,Z1765⟩,⟨Z2608,Z7244,Z2608,Z2608⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z3958 u56 56) u120 120),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1090,(R (R Z5413 u56 56) u120 120),Z1090,Z1090⟩,⟨Z2022,Z6450,Z2022,Z2022⟩,⟨(R u57 Z2916 57),Z7744,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4418,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1300,Z5691,Z1300,Z1300⟩,⟨Z2225,Z6744,Z2225,Z2225⟩,(R u64 Z3171 64)⟩,⟨⟨(R u79 Z637 79),(R (R (R Z4780 u56 56) u78 78) u120 120),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1508,(R (R (R Z5847 u56 56) u120 120) u124 124),Z1508,Z1508⟩,⟨Z2412,Z6994,Z2412,Z2412⟩,Z3446⟩,⟨⟨Z890,(R (R Z5161 u56 56) u120 120),Z890,Z890⟩,⟨Z1816,Z6150,Z1816,Z1816⟩,⟨Z2670,(R Z7392 u111 111),Z2670,Z2670⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z956,Z5217,Z956,Z956⟩,⟨(R u68 Z1862 68),Z6246,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2732 53),Z7475,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z248,(R (R Z4038 u78 78) u124 124),Z248,Z248⟩,⟨Z1135,(R (R Z5505 u56 56) u120 120),Z1135,Z1135⟩,⟨(R Z2077 u120 120),(R Z6558 u111 111),(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z466 u42 42),(R (R Z4636 u56 56) u120 120),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1349,Z5730,Z1349,Z1349⟩,⟨(R u106 Z2281 106),Z6789,(R u106 Z2281 106),(R u106 Z2281 106)⟩,(R u64 Z3265 64)⟩,⟨⟨Z667,(R Z4868 u78 78),Z667,Z667⟩,⟨Z1571,Z5965,Z1571,Z1571⟩,⟨Z2469,Z7072,Z2469,Z2469⟩,Z3531⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3830,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z989 4),Z5302,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1924,Z6318,Z1924,Z1924⟩,⟨Z2753,Z7582,Z2753,Z2753⟩⟩,⟨⟨(R Z303 u15 15),Z4250,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R (R Z1204 u32 32) u56 56),Z5565,(R (R Z1204 u32 32) u56 56),(R (R Z1204 u32 32) u56 56)⟩,⟨(R u121 Z2125 121),Z6634,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3003 57)⟩,⟨⟨Z546,(R Z4683 u124 124),Z546,Z546⟩,⟨Z1398,Z5796,Z1398,Z1398⟩,⟨Z2350,(R Z6851 u95 95),Z2350,Z2350⟩,Z3353⟩,⟨⟨(R (R (R u79 Z756 79) u95 95) u111 111),(R Z4888 u78 78),(R (R (R u79 Z756 79) u95 95) u111 111),(R (R (R u79 Z756 79) u95 95) u111 111)⟩,⟨(R u65 Z1700 65),Z6022,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7141 u95 95),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3579⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3877,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u53 Z1043 53),Z5372,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1975,(R Z6390 u111 111),Z1975,Z1975⟩,⟨(R u53 Z2819 53),(R Z7685 u111 111),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4368,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1268 121),Z5661,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2188 106),Z6719,(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R u64 Z3071 64)⟩,⟨⟨(R u68 Z587 68),(R (R Z4715 u56 56) u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1479,Z5827,Z1479,Z1479⟩,⟨Z2382,Z6933,Z2382,Z2382⟩,Z3415⟩,⟨⟨(R u65 Z840 65),(R (R Z5084 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1789,Z6094,Z1789,Z1789⟩,⟨Z2634,(R Z7275 u111 111),Z2634,Z2634⟩,Z3639⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z3994 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1101,Z5424,Z1101,Z1101⟩,⟨(R Z2027 u111 111),Z6474,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z2926 57),(R Z7760 u111 111),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4502 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1311,(R (R Z5703 u56 56) u120 120),Z1311,Z1311⟩,⟨Z2239,Z6766,Z2239,Z2239⟩,Z3204⟩,⟨⟨(R u79 Z641 79),(R Z4799 u78 78),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1518,(R Z5854 u124 124),Z1518,Z1518⟩,⟨(R Z2423 u15 15),Z7009,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3470⟩,⟨⟨Z901,(R (R Z5168 u56 56) u120 120),Z901,Z901⟩,⟨(R u4 Z1825 4),Z6170,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2695,(R Z7408 u111 111),Z2695,Z2695⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3784,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z966,Z5234,Z966,Z966⟩,⟨(R u53 Z1874 53),Z6266,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2738 117),(R Z7483 u111 111),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z253,Z4126,Z253,Z253⟩,⟨Z1155,(R (R Z5528 u56 56) u120 120),Z1155,Z1155⟩,⟨(R Z2081 u120 120),(R Z6578 u95 95),(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z487 u78 78),(R (R Z4657 u56 56) u120 120),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1367,(R Z5740 u124 124),Z1367,Z1367⟩,⟨Z2306,(R Z6803 u111 111),Z2306,Z2306⟩,(R u64 (R (R Z3289 u32 32) u56 56) 64)⟩,⟨⟨Z671,(R Z4874 u78 78),Z671,Z671⟩,⟨(R u96 Z1646 96),Z5974,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u64 Z2473 64),(R Z7079 u111 111),(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3543⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3839,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z5308 u56 56) u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1942,Z6334,Z1942,Z1942⟩,⟨(R u53 Z2761 53),(R Z7594 u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u79 Z315 79),Z4272,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u96 Z1213 96),(R (R Z5573 u56 56) u120 120),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2166 106),Z6654,(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u4 Z557 4),(R (R Z4696 u56 56) u120 120),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1425 96),(R Z5804 u124 124),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2357,Z6867,Z2357,Z2357⟩,Z3372⟩,⟨⟨Z773,(R (R (R (R Z4898 u56 56) u78 78) u120 120) u124 124),Z773,Z773⟩,⟨Z1735,Z6042,Z1735,Z1735⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7167 u111 111),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3882,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1059 117),(R (R Z5393 u56 56) u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1986,Z6410,Z1986,Z1986⟩,⟨(R u117 Z2843 117),(R Z7699 u95 95),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4390,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1276 121),Z5680,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2198,(R Z6728 u111 111),Z2198,Z2198⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z595,(R (R Z4719 u56 56) u120 120),Z595,Z595⟩,⟨(R Z1496 u95 95),(R (R Z5834 u56 56) u120 120),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u106 Z2391 106),Z6944,(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3422⟩,⟨⟨Z859,Z5101,Z859,Z859⟩,⟨Z1797,Z6114,Z1797,Z1797⟩,⟨Z2658,Z7296,Z2658,Z2658⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4016 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1114,(R (R Z5460 u56 56) u120 120),Z1114,Z1114⟩,⟨Z2032,Z6494,Z2032,Z2032⟩,⟨(R u121 Z2930 121),(R Z7766 u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4538 u56 56) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1326,Z5707,Z1326,Z1326⟩,⟨Z2248,Z6773,Z2248,Z2248⟩,(R Z3208 u128 128)⟩,⟨⟨Z655,(R Z4825 u78 78),Z655,Z655⟩,⟨(R u96 Z1528 96),(R Z5861 u124 124),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u64 Z2457 64),(R Z7034 u111 111),(R u64 Z2457 64),(R u64 Z2457 64)⟩,Z3475⟩,⟨⟨Z913,Z5176,Z913,Z913⟩,⟨(R u4 Z1833 4),Z6186,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2715 u120 120),Z7429,(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3730⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26899 ok26899)
