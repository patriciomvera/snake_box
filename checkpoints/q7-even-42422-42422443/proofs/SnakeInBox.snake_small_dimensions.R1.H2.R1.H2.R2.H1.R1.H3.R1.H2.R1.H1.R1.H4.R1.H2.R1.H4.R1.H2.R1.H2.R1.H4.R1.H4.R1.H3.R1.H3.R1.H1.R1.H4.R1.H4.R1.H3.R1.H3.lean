import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s39036 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506557) (lf 8117288050842128351254) (lf 90117)) (node (lf 10847144907794660253702) (lf 102260353220636) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 15638077641) (lf 1035930175722520634) (lf 15638077641) (lf 15638077641)) (node (lf 132507057660081) (lf 1022431477239513148) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1646761) (lf 1080958477495304236) (lf 1153011675298037792) (lf 1646761)) (node (lf 6936768500368374268044) (lf 810742496161595436) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 132505178579089) (lf 8456536142) (lf 132505178579089) (lf 132505178579089)) (node (lf 1153058410315284712) (lf 5903651734897633214476) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1204243) (lf 1080976069681348684) (lf 7674692301558441803812) (lf 1204243)) (node (lf 1466515) (lf 8855247898978539700270) (lf 1466515) (lf 1466515)) (node (lf 811075) (lf 1135043453995942008) (lf 811075) (lf 811075)) (node (lf 3293463) (lf 1153040261258608652) (lf 3293463) (lf 3293463))) (node (node (lf 33537051025421) (lf 8456536071) (lf 140750105313336) (lf 33537051025421)) (node (lf 16980091053) (lf 918833288486420532) (lf 16980091053) (lf 16980091053)) (node (lf 614443) (lf 124804904976410) (lf 614443) (lf 614443)) (node (lf 3391821) (lf 5903633724897170210836) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1335431) (lf 94566925828124) (lf 1153042460952985622) (lf 1335431)) (node (lf 7046766629) (lf 112158642372636) (lf 7046766629) (lf 7046766629)) (node (lf 44535388872717) (lf 1035940071326990412) (lf 44535388872717) (lf 44535388872717)) (node (lf 974931) (lf 1022431477910601798) (lf 974931) (lf 974931))) (node (node (lf 1155085) (lf 1035923580867362862) (lf 972865486348288032) (lf 1155085)) (node (lf 91277957880799342247591950) (lf 837764097147093036) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 134155184308420) (lf 8456503382) (lf 134155184308420) (lf 134155184308420)) (node (lf 1153060609204256988) (lf 6936696424625011425292) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 10182836931263069331460) (lf 131948912164869) (lf 8117360117232259432486) (lf 10182836931263069331460)) (node (lf 1098981675319574676) (lf 918829988206706734) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 135805324288199) (lf 1022438071088152588) (lf 135805324288199) (lf 135805324288199)) (node (lf 3309861) (lf 5903651735997144842254) (lf 3309861) (lf 3309861))) (node (node (lf 10805797007) (lf 1135043453861691397) (lf 1044938474622795836) (lf 10805797007)) (node (lf 140750106263712) (lf 1035926877187604532) (lf 140750106263712) (lf 140750106263712)) (node (lf 7584194637) (lf 1022424878290599968) (lf 7584194637) (lf 7584194637)) (node (lf 3293529) (lf 6493974571253223391252) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1105927) (lf 9060401180) (lf 7674638252865355120666) (lf 1105927)) (node (lf 3959775243) (lf 6711672860) (lf 3959775243) (lf 3959775243)) (node (lf 121509793800333) (lf 112158642536524) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389566565) (lf 140752723869788) (lf 8389566565) (lf 8389566565))) (node (node (lf 918828891447050372) (lf 98962757812231) (lf 140748226281504) (lf 918828891447050372)) (node (lf 62125695688749) (lf 94564443144236) (lf 62125695688749) (lf 62125695688749)) (node (lf 66526963769369) (lf 131948912345184) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195139) (lf 792710503989641228) (lf 3195139) (lf 3195139))) (node (node (lf 2214797333) (lf 131950321729622) (lf 972874282441310256) (lf 2214797333)) (node (lf 1405189058262794264) (lf 95665968037934) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 62129454243881) (lf 1022438071222370318) (lf 62129454243881) (lf 62129454243881)) (node (lf 3260721) (lf 7969741115451901263886) (lf 3260721) (lf 3260721))) (node (node (lf 1297089471455658000) (lf 94564442800156) (lf 972891874627551294) (lf 1297089471455658000)) (node (lf 1630279) (lf 1116991672091082804) (lf 1630279) (lf 1630279)) (node (lf 7584211047) (lf 1022438072698765348) (lf 7584211047) (lf 7584211047)) (node (lf 3457383) (lf 747678906165018644) (lf 3457383) (lf 3457383)))) (node (node (node (lf 598057) (lf 138546786828293) (lf 7674728324857902694426) (lf 598057)) (node (lf 59926672416781) (lf 1135039055815114780) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535523156041) (lf 6443155534) (lf 44535523156041) (lf 44535523156041)) (node (lf 16712130791) (lf 6124985642184786214924) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214731789) (lf 102263507681338) (lf 1153049058693939232) (lf 2214731789)) (node (lf 16174686381) (lf 8855473077860397006892) (lf 16174686381) (lf 16174686381)) (node (lf 68725718491165) (lf 1135033558256894052) (lf 68725718491165) (lf 68725718491165)) (node (lf 3326221) (lf 7969840193544191967244) (lf 3326221) (lf 3326221))) (node (node (lf 1270030489893355530) (lf 138546787385351) (lf 8560172052492199690288) (lf 1270030489893355530)) (node (lf 33539064504349) (lf 7527109350565335220276) (lf 33539064504349) (lf 33539064504349)) (node (lf 136904835915977) (lf 1044959918052671508) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522875) (lf 1153024868229808142) (lf 3522875) (lf 3522875))) (node (node (lf 55528894341157) (lf 1116988373152940060) (lf 1153042464174211142) (lf 55528894341157)) (node (lf 5973286983) (lf 1116994970222968890) (lf 5973286983) (lf 5973286983)) (node (lf 13577312605488510992464) (lf 1022435874480783408) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3424627) (lf 990873288056487956) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 286727) (lf 3408255) (lf 1153018271696814102) (lf 286727)) (node (lf 11745419427) (lf 1080966172666970140) (lf 11745419427) (lf 11745419427)) (node (lf 5302231115) (lf 9150620990736868098106) (lf 5302231115) (lf 5302231115)) (node (lf 141303419117745) (lf 140752723607612) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1812045835) (lf 94566926499884) (lf 7969741125347505913888) (lf 1812045835)) (node (lf 8707709974640019669132) (lf 8855247897879028072492) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 131955422724240) (lf 126452293746766) (lf 131955422724240) (lf 131955422724240)) (node (lf 1153058410180968664) (lf 693631312187310092) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 5570256915) (lf 1135019264605519877) (lf 972867685371592740) (lf 5570256915)) (node (lf 33538930286629) (lf 7527109347266800336942) (lf 33538930286629) (lf 33538930286629)) (node (lf 57731139018789) (lf 1022401787203895308) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244315) (lf 5903624714399380570126) (lf 3244315) (lf 3244315))) (node (node (lf 33537319477269) (lf 1117019159478976517) (lf 140750642249784) (lf 33537319477269)) (node (lf 174826577149998) (lf 1035926877187457076) (lf 174826577149998) (lf 174826577149998)) (node (lf 1941707) (lf 936833391532834842) (lf 1941707) (lf 1941707)) (node (lf 3408207) (lf 5903651739295679725588) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1335443) (lf 98964972404764) (lf 720660606532976666) (lf 1335443)) (node (lf 11342766245) (lf 126450682937372) (lf 11342766245) (lf 11342766245)) (node (lf 100344237589254090412032012) (lf 112158642389068) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 111830139851395718072385586) (lf 140752723689542) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 80999653353768227677749252) (lf 1135002772669693998) (lf 7305757417884556427296) (lf 80999653353768227677749252)) (node (lf 97318524477583) (lf 918828888695078956) (lf 97318524477583) (lf 97318524477583)) (node (lf 134155184144532) (lf 8456536150) (lf 134155184144532) (lf 134155184144532)) (node (lf 1139544861982818492) (lf 7969714092754625363980) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 810731505810817156) (lf 136347495546887) (lf 936839987327336486) (lf 810731505810817156)) (node (lf 16577257623) (lf 95663954706478) (lf 16577257623) (lf 16577257623)) (node (lf 9076870068535266394310) (lf 1022399588314824718) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3309863) (lf 6125039686479826386958) (lf 3309863) (lf 3309863))) (node (node (lf 1319055) (lf 136347898544133) (lf 1153030368875036732) (lf 1319055)) (node (lf 13624729795) (lf 98964503003188) (lf 13624729795) (lf 13624729795)) (node (lf 7315693613) (lf 1022438072430329888) (lf 7315693613) (lf 7315693613)) (node (lf 3408225) (lf 7305631310497920057364) (lf 3408225) (lf 3408225)))) (node (node (node (lf 581639) (lf 6711115781) (lf 84666556547098) (lf 581639)) (node (lf 11611234443) (lf 138546787385372) (lf 11611234443) (lf 11611234443)) (node (lf 8117504253868195217548) (lf 1135019264605716556) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2040053) (lf 5903597691702104670220) (lf 2040053) (lf 2040053))) (node (node (lf 9961593089371192508422) (lf 1116991672695062580) (lf 8117450185926272122912) (lf 9961593089371192508422)) (node (lf 91882494582086001678942224) (lf 1135001672419557420) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12691900407449987383320) (lf 1080990361923141728) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3383707) (lf 7674638245168773726220) (lf 3383707) (lf 3383707))) (node (node (lf 5972959257) (lf 138547391594582) (lf 846773491130138672) (lf 5972959257)) (node (lf 94905178124558541550665770) (lf 1116988373153349678) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 62129454227529) (lf 1022401787740766228) (lf 62129454227529) (lf 62129454227529)) (node (lf 3424565) (lf 7674638246268285353998) (lf 3424565) (lf 3424565))) (node (node (lf 1319057) (lf 1116987273641295900) (lf 990910671452045374) (lf 1319057)) (node (lf 56630687948871) (lf 918836585008037946) (lf 56630687948871) (lf 56630687948871)) (node (lf 8523735143) (lf 1022420480646676518) (lf 8523735143) (lf 8523735143)) (node (lf 3359083) (lf 81368021663764) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1253511) (lf 8926511132) (lf 8117540254620284813338) (lf 1253511)) (node (lf 90673421238059478307651596) (lf 138546921832476) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 53331750412305) (lf 136347495612494) (lf 53331750412305) (lf 53331750412305)) (node (lf 66528306077785) (lf 666609714825691148) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5436088337) (lf 1135009369605242938) (lf 792723698129174564) (lf 5436088337)) (node (lf 8855234388183685070992) (lf 9150666019036560490540) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16980353229) (lf 131949851967588) (lf 16980353229) (lf 16980353229)) (node (lf 3260687) (lf 936825693676224524) (lf 3260687) (lf 3260687))) (node (node (lf 12550627467) (lf 8456503303) (lf 1153030368069730352) (lf 12550627467)) (node (lf 68723570860061) (lf 837768493448773684) (lf 68723570860061) (lf 68723570860061)) (node (lf 1117024664621465800) (lf 124804636540950) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3277119) (lf 8560172033800502018062) (lf 3277119) (lf 3277119))) (node (node (lf 95119098552483) (lf 918833285130780700) (lf 8560280156475442823248) (lf 95119098552483)) (node (lf 7047028805) (lf 102261292974138) (lf 7047028805) (lf 7047028805)) (node (lf 13577312605488242360368) (lf 124807186710584) (lf 13577312605488242360368) (lf 13577312605488242360368)) (node (lf 3408249) (lf 8117504222524730900500) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548875) (lf 3539327) (lf 8117414151631694954518) (lf 548875)) (node (lf 8486285992611741450374) (lf 112155421147164) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679563) (lf 9298239979323086733370) (lf 1679563) (lf 1679563)) (node (lf 9445818464107209818288) (lf 124809065988158) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 11476770955) (lf 95666437734446) (lf 7231916398394055458848) (lf 11476770955)) (node (lf 26941189349391) (lf 7527109346167288709164) (lf 26941189349391) (lf 26941189349391)) (node (lf 14832836805) (lf 1135043453861691470) (lf 14832836805) (lf 14832836805)) (node (lf 2072701) (lf 7969687071156861091852) (lf 2072701) (lf 2072701))) (node (node (lf 10403111059) (lf 112158642372615) (lf 7969876235535350530084) (lf 10403111059)) (node (lf 93091568025198314593337380) (lf 837765194913890350) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1892455) (lf 1022413881831981068) (lf 1892455) (lf 1892455)) (node (lf 3178785) (lf 7969660050658608447502) (lf 3178785) (lf 3178785))) (node (node (lf 51131384602653) (lf 126452763705446) (lf 990910671452045368) (lf 51131384602653)) (node (lf 17248526513) (lf 98964502855732) (lf 17248526513) (lf 17248526513)) (node (lf 1958059) (lf 1044959918455324698) (lf 1958059) (lf 1958059)) (node (lf 3211601) (lf 6936669407425293664276) (lf 3211601) (lf 3211601)))) (node (node (node (lf 106501) (lf 102258473926663) (lf 7969714100451206758426) (lf 106501)) (node (lf 15637749925) (lf 8456355868) (lf 15637749925) (lf 15637749925)) (node (lf 100344827939109294114897932) (lf 1117004865827684428) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2023651) (lf 990906275485941840) (lf 2023651) (lf 2023651))) (node (node (lf 81000834017453136398098436) (lf 98961281417221) (lf 8560136014899087638560) (lf 81000834017453136398098436)) (node (lf 792729753094504590) (lf 918828890439909420) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 12618104419557713788950) (lf 126452293746774) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1720444884832075838) (lf 6493992581253686394892) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1252047977019793414) (lf 8456355845) (lf 1153024869840420902) (lf 1252047977019793414)) (node (lf 135251876954262) (lf 1135002771931119662) (lf 135251876954262) (lf 135251876954262)) (node (lf 9076870067985174806694) (lf 1022408384407977998) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457325) (lf 7674566188674247294990) (lf 3457325) (lf 3457325))) (node (node (lf 1237135) (lf 138547391611004) (lf 8117540273311982485564) (lf 1237135)) (node (lf 55530505183301) (lf 8855473082258443518004) (lf 55530505183301) (lf 55530505183301)) (node (lf 16980517101) (lf 1022413883442593828) (lf 16980517101) (lf 16980517101)) (node (lf 3375461) (lf 8560009907512451268628) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1630343) (lf 126450682527751) (lf 140747823579162) (lf 1630343)) (node (lf 12550758563) (lf 136347495727132) (lf 12550758563) (lf 12550758563)) (node (lf 8707854109071898083468) (lf 9298194953222417596492) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007221) (lf 7674485122781442850828) (lf 2007221) (lf 2007221))) (node (node (lf 11745239183) (lf 98964973010996) (lf 8117504229121800667168) (lf 11745239183)) (node (lf 11879702701) (lf 1116987273641721900) (lf 11879702701) (lf 11879702701)) (node (lf 1810635) (lf 1117024657037197408) (lf 1810635) (lf 1810635)) (node (lf 3260681) (lf 1153018271025725452) (lf 3260681) (lf 3260681))) (node (node (lf 14563877015) (lf 9060728918) (lf 1153024870511509552) (lf 14563877015)) (node (lf 94905178124557991190806554) (lf 1135002771931299886) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66528037642281) (lf 1022413882368851988) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211577) (lf 846754799298215950) (lf 3211577) (lf 3211577))) (node (node (lf 11476967587) (lf 837765192095219740) (lf 7969885260326791331908) (lf 11476967587)) (node (lf 109964519030918) (lf 9150503897146556252218) (lf 109964519030918) (lf 109964519030918)) (node (lf 8523735087) (lf 1022435873809694758) (lf 8523735087) (lf 8523735087)) (node (lf 3285391) (lf 1044916484390191124) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1253509) (lf 837764097616855084) (lf 1153049058291286042) (lf 1253509)) (node (lf 103915460059277) (lf 783720899605282860) (lf 103915460059277) (lf 103915460059277)) (node (lf 62127843418129) (lf 126450683084878) (lf 62127843418129) (lf 62127843418129)) (node (lf 13872496543863466033208) (lf 7969660049559096819724) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 11879456911) (lf 102263037575175) (lf 1153018272636338212) (lf 11879456911)) (node (lf 3959840803) (lf 1116987274044571692) (lf 3959840803) (lf 3959840803)) (node (lf 53332287299617) (lf 9298240003512342544486) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195157) (lf 140746884104204) (lf 3195157) (lf 3195157))) (node (node (lf 12550627467) (lf 131950321729636) (lf 8117540266714912718896) (lf 12550627467)) (node (lf 68723570745373) (lf 837768495193604148) (lf 68723570745373) (lf 68723570745373)) (node (lf 9150666052579047833768) (lf 1022435872735952918) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3227973) (lf 8560181040999756775438) (lf 3227973) (lf 3227973))) (node (node (lf 774711505958748292) (lf 98962757812252) (lf 1153042465382170712) (lf 774711505958748292)) (node (lf 13490512069) (lf 1135009369000951866) (lf 13490512069) (lf 13490512069)) (node (lf 132507192074417) (lf 124808529051704) (lf 132507192074417) (lf 132507192074417)) (node (lf 3506553) (lf 1153049057888632852) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1204357) (lf 126452897726469) (lf 7969885235038023893014) (lf 1204357)) (node (lf 3825541159) (lf 1035940071326973980) (lf 3825541159) (lf 3825541159)) (node (lf 1679437) (lf 1135009369135480890) (lf 1679437) (lf 1679437)) (node (lf 958563) (lf 1022435875822960708) (lf 958563) (lf 958563))) (node (node (lf 13624270987) (lf 95666572017710) (lf 8560081971703559094304) (lf 13624270987)) (node (lf 34637770743823) (lf 837764095402262572) (lf 34637770743823) (lf 34637770743823)) (node (lf 14564237461) (lf 126450683084886) (lf 14564237461) (lf 14564237461)) (node (lf 14020088513050138345532) (lf 6051252709085342334988) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 29139004497941) (lf 9060483150) (lf 1153042461892509732) (lf 29139004497941)) (node (lf 99517816152213) (lf 837765196658720814) (lf 99517816152213) (lf 99517816152213)) (node (lf 108203214782563847118798886) (lf 1022425976460066828) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326241) (lf 6936651389728249266190) (lf 3326241) (lf 3326241))) (node (node (lf 51131384569869) (lf 131949851967493) (lf 140752253059128) (lf 51131384569869)) (node (lf 17181409456) (lf 1116991671688151092) (lf 17181409456) (lf 17181409456)) (node (lf 1071986468854513834) (lf 1022413883174158368) (lf 1071986468854513834) (lf 1071986468854513834)) (node (lf 3424599) (lf 8117261028144852451348) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1155205) (lf 5234720775) (lf 6936714446720102334490) (lf 1155205)) (node (lf 3154485291) (lf 131948912230428) (lf 3154485291) (lf 3154485291)) (node (lf 121510062301381) (lf 1035940071327137868) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007157) (lf 1022438076188426328) (lf 2007157) (lf 2007157))) (node (node (lf 112711552868493) (lf 98961818288133) (lf 936836688792502304) (lf 112711552868493)) (node (lf 1071953480082833550) (lf 1080958476085739564) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 66526963769431) (lf 1135043453861691478) (lf 66526963769431) (lf 66526963769431)) (node (lf 17249050865) (lf 7969732107153134878732) (lf 17249050865) (lf 17249050865))) (node (node (lf 1677910037) (lf 9060483158) (lf 96761184452656) (lf 1677910037)) (node (lf 66524279119897) (lf 1035923578652639278) (lf 66524279119897) (lf 66524279119897)) (node (lf 57731273498697) (lf 1022424877082640398) (lf 57731273498697) (lf 57731273498697)) (node (lf 3457327) (lf 1153011674090078222) (lf 3457327) (lf 3457327))) (node (node (lf 53328528777233) (lf 837764092583575580) (lf 1153049060572987452) (lf 53328528777233)) (node (lf 11953940561512800755716) (lf 9150666023434607001652) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 16980484269) (lf 1022425978070679588) (lf 16980484269) (lf 16980484269)) (node (lf 3506533) (lf 738671706910261268) (lf 3506533) (lf 3506533)))) (node (node (node (lf 204817) (lf 136347495137285) (lf 1153024869035114522) (lf 204817)) (node (lf 26941055131661) (lf 1117019159478976540) (lf 26941055131661) (lf 26941055131661)) (node (lf 12322920481182758551622) (lf 1080976069211586636) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8121147479) (lf 5534689831825006821388) (lf 8121147479) (lf 8121147479))) (node (node (lf 1140973581) (lf 102263507566650) (lf 8560262115688654241824) (lf 1140973581)) (node (lf 16174686383) (lf 1080958476085919788) (lf 16174686383) (lf 16174686383)) (node (lf 1810525) (lf 136347898544224) (lf 1810525) (lf 1810525)) (node (lf 3195149) (lf 972854491232010252) (lf 3195149) (lf 3195149))) (node (node (lf 1269787) (lf 126452763508832) (lf 7305793455477668479024) (lf 1269787)) (node (lf 846779546229620890) (lf 1080959576537169966) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 108807751488355205353373736) (lf 1022425976996937748) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3359035) (lf 990869989521555470) (lf 3359035) (lf 3359035))) (node (node (lf 8338730055520019054755) (lf 95663954444316) (lf 8560262135479863541828) (lf 8338730055520019054755)) (node (lf 126457193447558) (lf 102261024473146) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040911023) (lf 1022420481317765168) (lf 16040911023) (lf 16040911023)) (node (lf 3457393) (lf 8117414150532183326740) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1384593) (lf 94566926172204) (lf 7231862355198526914592) (lf 1384593)) (node (lf 130304007577741) (lf 9297942734051098345516) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553901283135817486237712) (lf 8456503374) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 141303956283625) (lf 5682272791614206427148) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14026940557) (lf 112159112298572) (lf 990882084149461028) (lf 14026940557)) (node (lf 12148170915) (lf 810743595673223214) (lf 12148170915) (lf 12148170915)) (node (lf 1585320401054597152) (lf 1135033558391292006) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162391) (lf 7969930265536739541004) (lf 3162391) (lf 3162391))) (node (node (lf 51129505521691) (lf 136347495727111) (lf 1153049059767681072) (lf 51129505521691)) (node (lf 139100906021045) (lf 918833286741590068) (lf 139100906021045) (lf 139100906021045)) (node (lf 892971) (lf 1022405086678351898) (lf 892971) (lf 892971)) (node (lf 3162439) (lf 8117540248023215046670) (lf 3162439) (lf 3162439))) (node (node (lf 1368103) (lf 1135006070465789980) (lf 1368103) (lf 1368103)) (node (lf 14027399365) (lf 1080966172667281466) (lf 14027399365) (lf 14027399365)) (node (lf 141303419347177) (lf 17181728824) (lf 141303419347177) (lf 141303419347177)) (node (lf 3391869) (lf 720658407912374294) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 155653) (lf 3539325) (lf 1153009475603660822) (lf 155653)) (node (lf 11745435815) (lf 102261024309276) (lf 11745435815) (lf 11745435815)) (node (lf 15638143177) (lf 1135009369001066554) (lf 15638143177) (lf 15638143177)) (node (lf 141303419314385) (lf 1022435875286089788) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 7379454317793767374980) (lf 1080958476085460999) (lf 6494001599448057430048) (lf 7379454317793767374980)) (node (lf 8707709976289488486564) (lf 810742496698466348) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131955422757064) (lf 1080990361923141710) (lf 131955422757064) (lf 131955422757064)) (node (lf 1153058410315284696) (lf 6051225687487578062860) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1543675923) (lf 1117004865827602437) (lf 7969840206738331500580) (lf 1543675923)) (node (lf 12550824099) (lf 9150395804158429397038) (lf 12550824099) (lf 12550824099)) (node (lf 1892579) (lf 1022395190134030348) (lf 1892579) (lf 1892579)) (node (lf 3326231) (lf 8560280119092047478796) (lf 3326231) (lf 3326231))) (node (node (lf 51129237069837) (lf 9060728932) (lf 120952453578808) (lf 51129237069837)) (node (lf 139100905971885) (lf 98961818501172) (lf 139100905971885) (lf 139100905971885)) (node (lf 109412288176133264657432618) (lf 1022420479841370138) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3457357) (lf 675621311724306452) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1204363) (lf 94560953008135) (lf 1153049058022850582) (lf 1204363)) (node (lf 3825606697) (lf 5772001308) (lf 3825606697) (lf 3825606697)) (node (lf 51132727140365) (lf 1080976068271784012) (lf 51132727140365) (lf 51132727140365)) (node (lf 974899) (lf 1022435875957178438) (lf 974899) (lf 974899))) (node (node (lf 24740957888523) (lf 1080959577006932014) (lf 990879885126205472) (lf 24740957888523)) (node (lf 91277957943850287122137102) (lf 918828887218683948) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 120960776175764) (lf 131948912345174) (lf 120960776175764) (lf 120960776175764)) (node (lf 1153060609204256956) (lf 720652910354235404) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 10268876947) (lf 131948912164871) (lf 8560081975002093977638) (lf 10268876947)) (node (lf 1098977826827436180) (lf 9298077843139431333934) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 128108608413863) (lf 1044959917515800588) (lf 128108608413863) (lf 128108608413863)) (node (lf 3326245) (lf 6125012664882062114830) (lf 3326245) (lf 3326245))) (node (node (lf 1319067) (lf 1135043454465704056) (lf 1153029269363392572) (lf 1319067)) (node (lf 1597507) (lf 1080962874132398132) (lf 1597507) (lf 1597507)) (node (lf 7584194605) (lf 1022425977802244128) (lf 7584194605) (lf 7584194605)) (node (lf 3342681) (lf 720657307998093332) (lf 3342681) (lf 3342681)))) (node (node (node (lf 122887) (lf 6442680325) (lf 7969786158045244817434) (lf 122887)) (node (lf 11745468587) (lf 126450683084828) (lf 11745468587) (lf 11745468587)) (node (lf 130305886822541) (lf 1035940071327170636) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389566517) (lf 140753059471464) (lf 8389566517) (lf 8389566517))) (node (node (lf 918828891648401540) (lf 1080962875541815348) (lf 7305793446681575456800) (lf 918828891648401540)) (node (lf 62125695672361) (lf 94564711579692) (lf 62125695672361) (lf 62125695672361)) (node (lf 12691792317210438467608) (lf 136347495727200) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3416479) (lf 6936768482219049484300) (lf 3416479) (lf 3416479))) (node (node (lf 3825410069) (lf 131948912230407) (lf 990888681219227696) (lf 3825410069)) (node (lf 11511308765289616048152) (lf 95664223289390) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66527500755017) (lf 1044959917650018318) (lf 66527500755017) (lf 66527500755017)) (node (lf 3309873) (lf 8117315068041846112270) (lf 3309873) (lf 3309873))) (node (node (lf 1297089471455625232) (lf 94564711235612) (lf 990906273405468734) (lf 1297089471455625232)) (node (lf 47834058006599) (lf 1135006070600597556) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523751535) (lf 1044959919126413348) (lf 8523751535) (lf 8523751535)) (node (lf 3228009) (lf 7969786154746709934100) (lf 3228009) (lf 3228009)))) (node (node (node (lf 79791760605869320014184452) (lf 138547391594524) (lf 7969930273233320935450) (lf 79791760605869320014184452)) (node (lf 33538124849165) (lf 131949851967516) (lf 33538124849165) (lf 33538124849165)) (node (lf 53331750412365) (lf 6711590990) (lf 53331750412365) (lf 53331750412365)) (node (lf 2040055) (lf 6493920523659648335884) (lf 2040055) (lf 2040055))) (node (node (lf 3288473613) (lf 1035930177802911802) (lf 747687701855387684) (lf 3288473613)) (node (lf 132503030833297) (lf 9150620983040286703660) (lf 132503030833297) (lf 132503030833297)) (node (lf 1810637) (lf 126452293746788) (lf 1810637) (lf 1810637)) (node (lf 3162383) (lf 8117414146134136815628) (lf 3162383) (lf 3162383))) (node (node (lf 1270046982567772170) (lf 138547525812320) (lf 1153029268558086192) (lf 1270046982567772170)) (node (lf 68723570860085) (lf 837768491972378676) (lf 68723570860085) (lf 68723570860085)) (node (lf 136904835915945) (lf 140752723279892) (lf 136904835915945) (lf 136904835915945)) (node (lf 3162431) (lf 990869989521604622) (lf 3162431) (lf 3162431))) (node (node (lf 88253503491431971867082756) (lf 1135002771930857500) (lf 8117540284307098763344) (lf 88253503491431971867082756)) (node (lf 7047028807) (lf 1135009369000886330) (lf 7047028807) (lf 7047028807)) (node (lf 13577312605488510992432) (lf 1022438073504071728) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3473779) (lf 140747420975124) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 548871) (lf 3441023) (lf 990874387568066582) (lf 548871)) (node (lf 127005338427555) (lf 1116994970222805020) (lf 127005338427555) (lf 127005338427555)) (node (lf 5167996995) (lf 9298194943326812946490) (lf 5167996995) (lf 5167996995)) (node (lf 9445818464107210014928) (lf 124807723647038) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1812062219) (lf 810743599364210734) (lf 1153012774809681952) (lf 1812062219)) (node (lf 8707709976289488437388) (lf 9150395803058917769260) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1080978823225868432) (lf 1117024657037197390) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1024123) (lf 6936669403027247153164) (lf 1024123) (lf 1024123))) (node (node (lf 10134659219) (lf 1135019265209892940) (lf 990882084149510180) (lf 10134659219)) (node (lf 33538930286613) (lf 837765193437495342) (lf 33538930286613) (lf 33538930286613)) (node (lf 107598678076773038304280644) (lf 1022405085738827788) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277083) (lf 6051198666989325418510) (lf 3277083) (lf 3277083))) (node (node (lf 51129505521685) (lf 1135033558861054054) (lf 936857579513495608) (lf 51129505521685)) (node (lf 174830805049402) (lf 1080962874132250676) (lf 174830805049402) (lf 174830805049402)) (node (lf 1941675) (lf 1022431474957811738) (lf 1941675) (lf 1941675)) (node (lf 3440975) (lf 6125012668180596998164) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1597603) (lf 98959536390151) (lf 6936696432321592819738) (lf 1597603)) (node (lf 11879653543) (lf 131948912164892) (lf 11879653543) (lf 11879653543)) (node (lf 100344827885064449117683724) (lf 112156629188684) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2023669) (lf 1022435876628267088) (lf 2023669) (lf 2023669))) (node (node (lf 81000833945388945089052676) (lf 95666438127662) (lf 7674692299359418548256) (lf 81000833945388945089052676)) (node (lf 131403519221927) (lf 8855355984270085161004) (lf 131403519221927) (lf 131403519221927)) (node (lf 48934106587207) (lf 1080990361923141718) (lf 48934106587207) (lf 48934106587207)) (node (lf 1720444884832141422) (lf 8117288045344570212364) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1237015) (lf 136348502523982) (lf 1044926379994841126) (lf 1237015)) (node (lf 11946737814) (lf 1035923578652573742) (lf 11946737814) (lf 11946737814)) (node (lf 9076870068535266394278) (lf 1022401787338113038) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375405) (lf 6493974567954688507918) (lf 3375405) (lf 3375405))) (node (node (lf 10403111055) (lf 136348368355448) (lf 7969930291925018607676) (lf 10403111055)) (node (lf 1017924579749298371) (lf 1116991671688265780) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 8389501005) (lf 1044959918857977888) (lf 8389501005) (lf 8389501005)) (node (lf 3473761) (lf 7674566191972782178324) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1171591) (lf 8926298140) (lf 936833390257569818) (lf 1171591)) (node (lf 11745452195) (lf 8456503324) (lf 11745452195) (lf 11745452195)) (node (lf 8707800064226900869260) (lf 112158642569292) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16712114357) (lf 6124958620587021942796) (lf 16712114357) (lf 16712114357))) (node (node (lf 81605370723237347941498886) (lf 1135006071070359604) (lf 1153029267484344352) (lf 81605370723237347941498886)) (node (lf 11216124826914795126800) (lf 94566456410156) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16711885001) (lf 1117019159478976608) (lf 16711885001) (lf 16711885001)) (node (lf 3178761) (lf 7969786150348663422988) (lf 3178761) (lf 3178761))) (node (node (lf 5973155865) (lf 138546787303431) (lf 7674692308155511570480) (lf 5973155865)) (node (lf 94905178124558541550665754) (lf 1135002771931267118) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 62129454227497) (lf 1022405086275698708) (lf 62129454227497) (lf 62129454227497)) (node (lf 3473717) (lf 7969786151448175050766) (lf 3473717) (lf 3473717))) (node (node (lf 1335331) (lf 1135001672419213340) (lf 1044956066809086014) (lf 1335331)) (node (lf 98530627489893313900199942) (lf 918836585276473402) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449927759) (lf 1022424878693253158) (lf 7449927759) (lf 7449927759)) (node (lf 3391851) (lf 936830091722686484) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1384583) (lf 8455946247) (lf 1153040262198132762) (lf 1384583)) (node (lf 90673421238057828838834188) (lf 6641611587432091074604) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 53331750395977) (lf 138546787303502) (lf 53331750395977) (lf 53331750395977)) (node (lf 66527500640313) (lf 7231790286609372577804) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5436219409) (lf 1135009369739460666) (lf 6936768495413189017636) (lf 5436219409)) (node (lf 1466419) (lf 9298239971626505338924) (lf 1466419) (lf 1466419)) (node (lf 53332555800657) (lf 1135043453861691492) (lf 53332555800657) (lf 53332555800657)) (node (lf 3293455) (lf 972854491232059404) (lf 3293455) (lf 3293455))) (node (node (lf 1269899) (lf 9060728928) (lf 7969930285327948841008) (lf 1269899)) (node (lf 33538661785629) (lf 8855274923874838855732) (lf 33538661785629) (lf 33538661785629)) (node (lf 1117024664621465768) (lf 1022424877619511318) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3350935) (lf 1153029266276384782) (lf 3350935) (lf 3350935))) (node (node (lf 99517413499043) (lf 98961281417244) (lf 1153042464845299792) (lf 99517413499043)) (node (lf 5973352521) (lf 1035930175722405946) (lf 5973352521) (lf 5973352521)) (node (lf 13577312604388730732592) (lf 15234220088) (lf 13577312604388730732592) (lf 13577312604388730732592)) (node (lf 3424633) (lf 1153035863748902932) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 286739) (lf 95666437472263) (lf 8560136009401529499670) (lf 286739)) (node (lf 1384489) (lf 112155958018076) (lf 1384489) (lf 1384489)) (node (lf 13758980235) (lf 1080966173606936634) (lf 13758980235) (lf 13758980235)) (node (lf 9445818464106941382832) (lf 127558583386174) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 13624254603) (lf 95662746484743) (lf 7674638256163890004000) (lf 13624254603)) (node (lf 34637904994343) (lf 837764093925867564) (lf 34637904994343) (lf 34637904994343)) (node (lf 16443482329) (lf 136347898544206) (lf 16443482329) (lf 16443482329)) (node (lf 14020088513050675347548) (lf 8117261023746805940236) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12013756563) (lf 5772001287) (lf 1153029267752779812) (lf 12013756563)) (node (lf 93091568025198314593337364) (lf 8855274920576303972398) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 61029942616135) (lf 124803965452300) (lf 61029942616135) (lf 61029942616135)) (node (lf 3211553) (lf 8117234003248553295886) (lf 3211553) (lf 3211553))) (node (node (lf 33537050976269) (lf 126452293746695) (lf 1044953867785797688) (lf 33537050976269)) (node (lf 17248526497) (lf 98962489655348) (lf 17248526497) (lf 17248526497)) (node (lf 1859787) (lf 140752723329050) (lf 1859787) (lf 1859787)) (node (lf 3244369) (lf 693635710636474388) (lf 3244369) (lf 3244369)))) (node (node (node (lf 172037) (lf 112155286536199) (lf 8117288053041151606810) (lf 172037)) (node (lf 15637815465) (lf 6443155484) (lf 15637815465) (lf 15637815465)) (node (lf 114912724082829) (lf 1135019264605601868) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023603) (lf 1044959922079203408) (lf 2023603) (lf 2023603))) (node (node (lf 95117487743115) (lf 98964972617780) (lf 1153024869437767712) (lf 95117487743115)) (node (lf 1071953480082866342) (lf 94563771990060) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 12618104419557713690646) (lf 1117024657037197398) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 14093884496544902529086) (lf 6936714439023520940044) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1253527) (lf 8926511182) (lf 990883183661137958) (lf 1253527)) (node (lf 16510140566) (lf 95665967972398) (lf 16510140566) (lf 16510140566)) (node (lf 1908841) (lf 1022413881966198798) (lf 1908841) (lf 1908841)) (node (lf 3506477) (lf 7969714093854136991758) (lf 3506477) (lf 3506477))) (node (node (lf 87971266216078) (lf 138547525828732) (lf 1153040264479834172) (lf 87971266216078)) (node (lf 11953832472922519257092) (lf 9150620987438333214772) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16175177933) (lf 124805576065060) (lf 16175177933) (lf 16175177933)) (node (lf 3391845) (lf 1153009475469443092) (lf 3391845) (lf 3391845)))) (node (node (node (lf 598023) (lf 126452897726492) (lf 7674692296060883664922) (lf 598023)) (node (lf 12550758539) (lf 138546787418140) (lf 12550758539) (lf 12550758539)) (node (lf 44535523139655) (lf 1035940072937799756) (lf 44535523139655) (lf 44535523139655)) (node (lf 2023543) (lf 7969633027961332547596) (lf 2023543) (lf 2023543))) (node (node (lf 11745222795) (lf 98964502642695) (lf 8560226086891635212320) (lf 11745222795)) (node (lf 132503030849709) (lf 1135001672419639340) (lf 132503030849709) (lf 132503030849709)) (node (lf 1810587) (lf 1135039055815114848) (lf 1810587) (lf 1810587)) (node (lf 3293449) (lf 846753699786588172) (lf 3293449) (lf 3293449))) (node (node (lf 10805780629) (lf 6711672837) (lf 972874282441359408) (lf 10805780629)) (node (lf 103366643826858) (lf 9298194936729743179822) (lf 103366643826858) (lf 103366643826858)) (node (lf 108807456308923179341512744) (lf 124804502323220) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3227961) (lf 78069486780430) (lf 3227961) (lf 3227961))) (node (node (lf 12013838499) (lf 918829986595848220) (lf 7969930296323065118788) (lf 12013838499)) (node (lf 1035937878814244998) (lf 9298077849736501100602) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449731119) (lf 1022438072832983078) (lf 7449731119) (lf 7449731119)) (node (lf 3375473) (lf 140747420925972) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1384581) (lf 918828890909671468) (lf 6493992592248802672672) (lf 1384581)) (node (lf 103915728511141) (lf 783720899873718316) (lf 103915728511141) (lf 103915728511141)) (node (lf 62128917192777) (lf 131948912312398) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303956300009) (lf 8117234002149041668108) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14026940559) (lf 102263642112058) (lf 90164114685988) (lf 14026940559)) (node (lf 3959840787) (lf 1135001672554086444) (lf 3959840787) (lf 3959840787)) (node (lf 1585320401323098192) (lf 1080990362862747750) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3227925) (lf 1153029266142167052) (lf 3227925) (lf 3227925))) (node (node (lf 18143888236565) (lf 131948912345095) (lf 1153040263674527792) (lf 18143888236565)) (node (lf 12685107381) (lf 918833285265195060) (lf 12685107381) (lf 12685107381)) (node (lf 1117024664621220008) (lf 1022438071759241238) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3260741) (lf 1153030365788028942) (lf 3260741) (lf 3260741))) (node (node (lf 810740302977712260) (lf 1035926877187244060) (lf 1153049062452035672) (lf 810740302977712260)) (node (lf 14027399367) (lf 102263037804602) (lf 14027399367) (lf 14027399367)) (node (lf 141303419363537) (lf 124809065988152) (lf 141303419363537) (lf 141303419363537)) (node (lf 3187075) (lf 8117261029244364079126) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 131950455947269) (lf 8117504223624242528278) (lf 1335429)) (node (lf 7046766631) (lf 1080976068271767580) (lf 7046766631) (lf 7046766631)) (node (lf 51132458688581) (lf 112155958034508) (lf 51132458688581) (lf 51132458688581)) (node (lf 958547) (lf 1022438074846249028) (lf 958547) (lf 958547))) (node (node (lf 11476885643) (lf 95666437881902) (lf 1153018272367902752) (lf 11476885643)) (node (lf 34637770711055) (lf 8855274919476792344620) (lf 34637770711055) (lf 34637770711055)) (node (lf 16443449493) (lf 131948912312406) (lf 16443449493) (lf 16443449493)) (node (lf 114852565098911132447113276) (lf 6125039685380314759180) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 83417800140907063963435012) (lf 126452763508814) (lf 1153049058962374692) (lf 83417800140907063963435012)) (node (lf 103915996881045) (lf 918829986730311726) (lf 103915996881045) (lf 103915996881045)) (node (lf 108202919607636519910162470) (lf 936825694951440396) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3195173) (lf 7305586271203111387150) (lf 3195173) (lf 3195173))) (node (node (lf 85837127663781805736280076) (lf 131950321844336) (lf 891816085010497596) (lf 85837127663781805736280076)) (node (lf 17181409440) (lf 1135006070466068532) (lf 17181409440) (lf 17181409440)) (node (lf 1941613) (lf 124805307629600) (lf 1941613) (lf 1941613)) (node (lf 3178841) (lf 8559982885914686996500) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1220741) (lf 9060335644) (lf 1153011674895384602) (lf 1220741)) (node (lf 3959791659) (lf 136347495612444) (lf 3959791659) (lf 3959791659)) (node (lf 114912724033677) (lf 1080976068271931468) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389599349) (lf 1044959922616074328) (lf 8389599349) (lf 8389599349))) (node (node (lf 774698310208405636) (lf 98964972683316) (lf 972865486348337184) (lf 774698310208405636)) (node (lf 1071952929991475342) (lf 1116987273641574444) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53332287348761) (lf 136347898544214) (lf 53332287348761) (lf 53332287348761)) (node (lf 17249018097) (lf 8117306059743079727116) (lf 17249018097) (lf 17249018097))) (node (node (lf 2214797335) (lf 8926298198) (lf 882802288551723056) (lf 2214797335)) (node (lf 1405154423310975000) (lf 1080959575597432878) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 57731273498665) (lf 1022425976594284558) (lf 57731273498665) (lf 57731273498665)) (node (lf 3178801) (lf 747675607227482126) (lf 3178801) (lf 3178801))) (node (node (lf 1297054836503805968) (lf 918828887084204060) (lf 990900775847247934) (lf 1297054836503805968)) (node (lf 13758931139) (lf 9298239976024551850036) (lf 13758931139) (lf 13758931139)) (node (lf 15906480301) (lf 936838889090973732) (lf 15906480301) (lf 15906480301)) (node (lf 3539301) (lf 7231862348601457147924) (lf 3539301) (lf 3539301)))) (node (node (node (lf 335889) (lf 136348368306204) (lf 936833390257618970) (lf 335889)) (node (lf 33538393350181) (lf 1135033558256893980) (lf 33538393350181) (lf 33538393350181)) (node (lf 12322920481182758551566) (lf 9298276018015710412876) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8523800679) (lf 5682263784414951669772) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214731791) (lf 102263641784378) (lf 1153040262600785952) (lf 2214731791)) (node (lf 11879686313) (lf 1116987273641754668) (lf 11879686313) (lf 11879686313)) (node (lf 68725987057741) (lf 138546921832544) (lf 68725987057741) (lf 68725987057741)) (node (lf 3244301) (lf 990868890009927692) (lf 3244301) (lf 3244301))) (node (node (lf 32437539397651) (lf 131950321729632) (lf 7674728336952530599984) (lf 32437539397651)) (node (lf 102816283967642) (lf 9298276001523035996206) (lf 102816283967642) (lf 102816283967642)) (node (lf 136905372803303) (lf 1022431474555158548) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391803) (lf 140747018272782) (lf 3391803) (lf 3391803))) (node (node (lf 1351717) (lf 95664222879772) (lf 1153040265016705092) (lf 1351717)) (node (lf 1646665) (lf 102261292908602) (lf 1646665) (lf 1646665)) (node (lf 131957436235950) (lf 1022424879364341808) (lf 131957436235950) (lf 131957436235950)) (node (lf 3482023) (lf 8560136008302017871892) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1646737) (lf 94566926286892) (lf 7674584212968361459744) (lf 1646737)) (node (lf 103915460010125) (lf 783720901618548780) (lf 103915460010125) (lf 103915460010125)) (node (lf 101553901350691461298454544) (lf 131948912345166) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 136905641238745) (lf 5903633720499123699724) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 11879587985) (lf 112156629106695) (lf 1044925280483213348) (lf 11879587985)) (node (lf 12148170899) (lf 810743596210094126) (lf 12148170899) (lf 12148170899)) (node (lf 12986944727638820388896) (lf 9298276037806919712880) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3211543) (lf 8117504218126684389388) (lf 3211543) (lf 3211543))) (node (node (lf 15944730714125) (lf 138547391594596) (lf 103358254252088) (lf 15944730714125)) (node (lf 139100906021037) (lf 8855355988668131672116) (lf 139100906021037) (lf 139100906021037)) (node (lf 909387) (lf 1022407285701640218) (lf 909387) (lf 909387)) (node (lf 3260743) (lf 1153040261392826382) (lf 3260743) (lf 3260743))) (node (node (lf 10846892702916925472774) (lf 98964502642716) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14564270277) (lf 1116994970223116346) (lf 14564270277) (lf 14564270277)) (node (lf 132507057856689) (lf 1022424880169648188) (lf 132507057856689) (lf 132507057856689)) (node (lf 3416479) (lf 7305631311597431685142) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 90119) (lf 3359103) (lf 792716001547780118) (lf 90119)) (node (lf 127005338443943) (lf 102261292744732) (lf 127005338443943) (lf 127005338443943)) (node (lf 8560262142083443769540) (lf 102263037919290) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 141303419314353) (lf 1022438074309378108) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1138699) (lf 1116987274514333740) (lf 747685502832132128) (lf 1138699)) (node (lf 8707655931444491223180) (lf 810742497369554988) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912656949392) (lf 1117019159478976590) (lf 114912656949392) (lf 114912656949392)) (node (lf 1121531563521933528) (lf 6125012663782550487052) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1812111379) (lf 1117004866700378188) (lf 8560136017098110894116) (lf 1812111379)) (node (lf 12550824083) (lf 9297969756748374245422) (lf 12550824083) (lf 12550824083)) (node (lf 1859779) (lf 1022398488668962828) (lf 1859779) (lf 1859779)) (node (lf 3162395) (lf 1153042460281896972) (lf 3162395) (lf 3162395))) (node (node (lf 51131384569883) (lf 1080990363332509798) (lf 17180377144) (lf 51131384569883)) (node (lf 1135011022429913260) (lf 98962489589812) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1958125) (lf 1022424877887946778) (lf 1958125) (lf 1958125)) (node (lf 3490125) (lf 8117243013746342936596) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1335435) (lf 95666437472284) (lf 6125039693076896153626) (lf 1335435)) (node (lf 7046832169) (lf 6443089948) (lf 7046832169) (lf 7046832169)) (node (lf 51132458639373) (lf 1117004865827618892) (lf 51132458639373) (lf 51132458639373)) (node (lf 811059) (lf 1022438074980466758) (lf 811059) (lf 811059))) (node (node (lf 42333143965709) (lf 1116988373152940039) (lf 140748226232352) (lf 42333143965709)) (node (lf 97318524510375) (lf 918828887755554860) (lf 97318524510375) (lf 97318524510375)) (node (lf 134155184308372) (lf 136347495727190) (lf 134155184308372) (lf 134155184308372)) (node (lf 1153060609204125884) (lf 7231844329804901122060) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 12147925139) (lf 136347495546885) (lf 1153018272770555942) (lf 12147925139)) (node (lf 9002857884217955877012) (lf 918829989951537198) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135805726941351) (lf 140752723214348) (lf 135805726941351) (lf 135805726941351)) (node (lf 3162407) (lf 693632412101591054) (lf 3162407) (lf 3162407))) (node (node (lf 10805764239) (lf 1135043453861691399) (lf 7674737350748855124028) (lf 10805764239)) (node (lf 4765294659) (lf 1116991671688233012) (lf 4765294659) (lf 4765294659)) (node (lf 8389501029) (lf 1022431475360464928) (lf 8389501029) (lf 8389501029)) (node (lf 3318163) (lf 6936696429023057936404) (lf 3318163) (lf 3318163)))) (node (node (node (lf 188423) (lf 6442680327) (lf 8117360110635189665818) (lf 188423)) (node (lf 11611234467) (lf 131948912312348) (lf 11611234467) (lf 11611234467)) (node (lf 130306960629901) (lf 1080976068271964236) (lf 130306960629901) (lf 130306960629901)) (node (lf 7852564533) (lf 5460875833932270125068) (lf 7852564533) (lf 7852564533))) (node (node (lf 1171471) (lf 1116991672560844852) (lf 7674728328156437577760) (lf 1171471)) (node (lf 11215841098488869093392) (lf 1080958476085805100) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12691900403601495359512) (lf 138546787418208) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3482023) (lf 792710504392294412) (lf 3482023) (lf 3482023))) (node (node (lf 5972893717) (lf 136348368306262) (lf 1044931877552980016) (lf 5972893717)) (node (lf 1531963) (lf 1035923578652721198) (lf 1531963) (lf 1531963)) (node (lf 66527500754985) (lf 140752723230734) (lf 66527500754985) (lf 66527500754985)) (node (lf 3326257) (lf 1153012773601722382) (lf 3326257) (lf 3326257))) (node (node (lf 10625756950164750401552) (lf 1035922479140667420) (lf 1044949469739221054) (lf 10625756950164750401552)) (node (lf 56630151028807) (lf 918836583800078394) (lf 56630151028807) (lf 56630151028807)) (node (lf 7584211023) (lf 140752723410980) (lf 7584211023) (lf 7584211023)) (node (lf 3309929) (lf 8117360107336654782484) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1106053) (lf 138546786828295) (lf 8117504225823265783834) (lf 1106053)) (node (lf 90671650296583557193433100) (lf 1135043453861691420) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 62127843434573) (lf 126450683002958) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023655) (lf 666609714423037964) (lf 2023655) (lf 2023655))) (node (node (lf 5435957261) (lf 1080966174076698682) (lf 8560036937906308562980) (lf 5435957261)) (node (lf 16174686377) (lf 9298194935630231552044) (lf 16174686377) (lf 16174686377)) (node (lf 2072797) (lf 1117024657037197412) (lf 2072797) (lf 2072797)) (node (lf 3211535) (lf 8560136003903971360780) (lf 3211535) (lf 3211535))) (node (node (lf 12550627475) (lf 8456503301) (lf 8117459201921619902512) (lf 12550627475)) (node (lf 33539064438813) (lf 837768492509249588) (lf 33539064438813) (lf 33539064438813)) (node (lf 136905372803273) (lf 1022401787874983958) (lf 136905372803273) (lf 136905372803273)) (node (lf 3211583) (lf 140747018321934) (lf 3211583) (lf 3211583))) (node (node (lf 88255274378863047984037892) (lf 95665967710236) (lf 8560262142076933308496) (lf 88255274378863047984037892)) (node (lf 5436416069) (lf 102263037739066) (lf 5436416069) (lf 5436416069)) (node (lf 111225344864161882050265136) (lf 1044959919931719728) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3252619) (lf 1153029266679037972) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 155659) (lf 3473791) (lf 140747555143702) (lf 155659)) (node (lf 15503515811) (lf 1135009369000722460) (lf 15503515811) (lf 15503515811)) (node (lf 5167996939) (lf 1035930177333149754) (lf 5167996939) (lf 5167996939)) (node (lf 9445818464107210014896) (lf 114355853721662) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 9597722763) (lf 837765197128482862) (lf 792721499105919008) (lf 9597722763)) (node (lf 1433647) (lf 9297969755648862617644) (lf 1433647) (lf 1433647)) (node (lf 5839151171) (lf 1135039055815114830) (lf 5839151171) (lf 5839151171)) (node (lf 1040507) (lf 693631312589963276) (lf 1040507) (lf 1040507))) (node (node (lf 10403094675) (lf 1135019264605519879) (lf 140748494716964) (lf 10403094675)) (node (lf 31339638464533) (lf 837765193974366254) (lf 31339638464533) (lf 31339638464533)) (node (lf 107598678076773038304280612) (lf 1022407284762116108) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391773) (lf 6124985643284297842702) (lf 3391773) (lf 3391773))) (node (node (lf 33537319477261) (lf 1135033558995271782) (lf 990906273405468728) (lf 33537319477261)) (node (lf 174830805049390) (lf 1116991671688085556) (lf 174830805049390) (lf 174830805049390)) (node (lf 1958115) (lf 1022435873004388378) (lf 1958115) (lf 1958115)) (node (lf 3457359) (lf 6493947549655459119124) (lf 3457359) (lf 3457359)))) (node (node (node (lf 7158066364012550996100) (lf 98965106622492) (lf 720660606935629850) (lf 7158066364012550996100)) (node (lf 15637749927) (lf 136347495546908) (lf 15637749927) (lf 15637749927)) (node (lf 100344827939109294114947084) (lf 112156897624140) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2007267) (lf 990906273875329104) (lf 2007267) (lf 2007267))) (node (node (lf 81000834017446539126980612) (lf 837768495663366196) (lf 7969840204539308245024) (lf 81000834017446539126980612)) (node (lf 131403519221903) (lf 9150503889449974857772) (lf 131403519221903) (lf 131403519221903)) (node (lf 48934106488855) (lf 1117019159478976598) (lf 48934106488855) (lf 48934106488855)) (node (lf 14093884496544902529086) (lf 8560009903114404757516) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1252013892092182534) (lf 138547391594574) (lf 140748628885542) (lf 1252013892092182534)) (node (lf 16510238886) (lf 1080959575597367342) (lf 16510238886) (lf 16510238886)) (node (lf 8781695141208057757862) (lf 1022405085873045518) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391789) (lf 720654009463209998) (lf 3391789) (lf 3391789))) (node (node (lf 1269911) (lf 136347898544135) (lf 8117504244514963456060) (lf 1269911)) (node (lf 1613893) (lf 1135006070466183220) (lf 1613893) (lf 1613893)) (node (lf 8389500973) (lf 140752723378208) (lf 8389500973) (lf 8389500973)) (node (lf 3490145) (lf 7969714097152671875092) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1237127) (lf 6711115783) (lf 972862187813404698) (lf 1237127)) (node (lf 12550791339) (lf 126450683117596) (lf 12550791339) (lf 12550791339)) (node (lf 8707854109071898132620) (lf 8855473095452583051340) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2072821) (lf 6493893502061884063756) (lf 2072821) (lf 2072821))) (node (node (lf 9961593105863934074886) (lf 1135006071204577332) (lf 7674737335355692335136) (lf 9961593105863934074886)) (node (lf 11216124826914795094032) (lf 94564711661612) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16711884953) (lf 1135033558256894048) (lf 16711884953) (lf 16711884953)) (node (lf 3211529) (lf 8117360102938608271372) (lf 3211529) (lf 3211529))) (node (node (lf 10268893333) (lf 138547525812310) (lf 8117414165925346115632) (lf 10268893333)) (node (lf 94905178124558541550600218) (lf 95665968119854) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66527500738601) (lf 1022407285298987028) (lf 66527500738601) (lf 66527500738601)) (node (lf 3522869) (lf 8117360104038119899150) (lf 3522869) (lf 3522869))) (node (node (lf 2617548835) (lf 94566456066076) (lf 140752253059134) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 8486421110491804434490) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927727) (lf 1022425978204897318) (lf 7449927727) (lf 7449927727)) (node (lf 3457387) (lf 972858889278521364) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1646727) (lf 783720902088310828) (lf 8560280126788628873242) (lf 1646727)) (node (lf 90673421238059478307602444) (lf 7527055302971760164908) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 62128917192781) (lf 8456421454) (lf 62128917192781) (lf 62128917192781)) (node (lf 13872496543863466164312) (lf 7305577262904345001996) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 9731956877) (lf 102263037575173) (lf 8117360116132747804708) (lf 9731956877)) (node (lf 3959857203) (lf 1080958477025542188) (lf 3959857203) (lf 3959857203)) (node (lf 53332555800609) (lf 136347898544228) (lf 53332555800609) (lf 53332555800609)) (node (lf 3326223) (lf 990868890009976844) (lf 3326223) (lf 3326223))) (node (node (lf 1532059) (lf 126452763508836) (lf 8117504237917893689392) (lf 1532059)) (node (lf 68723570810925) (lf 9150422829054728552500) (lf 68723570810925) (lf 68723570810925)) (node (lf 1080992019110232232) (lf 1022425977131155478) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3547567) (lf 7969885230639977381902) (lf 3547567) (lf 3547567))) (node (node (lf 99517413531813) (lf 98961818288156) (lf 1153049061915164752) (lf 99517413531813)) (node (lf 7047094345) (lf 1080966172667199546) (lf 7047094345) (lf 7047094345)) (node (lf 141303419363561) (lf 124807723647032) (lf 141303419363561) (lf 141303419363561)) (node (lf 3449251) (lf 8560280123490093989908) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548899) (lf 9060335621) (lf 1153024868766679062) (lf 548899)) (node (lf 2751782949) (lf 112156629106716) (lf 2751782949) (lf 2751782949)) (node (lf 1663171) (lf 9298276008120105762874) (lf 1663171) (lf 1663171)) (node (lf 9445818463007429755056) (lf 1022425980218163268) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10403045515) (lf 95666437799982) (lf 7969786161343779700768) (lf 10403045515)) (node (lf 26941189316623) (lf 837764094462738476) (lf 26941189316623) (lf 26941189316623)) (node (lf 14832836757) (lf 138546921832526) (lf 14832836757) (lf 14832836757)) (node (lf 14020088513050675347516) (lf 8559982881516640485388) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 801725406134829203) (lf 9060401230) (lf 8117504231320823922724) (lf 801725406134829203)) (node (lf 93091568025196665124454420) (lf 9150422825756193669166) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 57731273252903) (lf 1022420478901846028) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244321) (lf 1153002877996924942) (lf 3244321) (lf 3244321))) (node (node (lf 51129237020685) (lf 1135039056419192944) (lf 140751984590904) (lf 51129237020685)) (node (lf 17248428193) (lf 1035926877187522612) (lf 17248428193) (lf 17248428193)) (node (lf 1859755) (lf 1022407286104293408) (lf 1859755) (lf 1859755)) (node (lf 3260753) (lf 7674539170375017906196) (lf 3260753) (lf 3260753)))) (node (node (node (lf 303109) (lf 112159246352412) (lf 8560009910810986151962) (lf 303109)) (node (lf 1044931881915957412) (lf 6711590940) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 112713566560397) (lf 112158642454604) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859763) (lf 140751447810128) (lf 1859763) (lf 1859763))) (node (node (lf 112709673787531) (lf 98961281417223) (lf 882793492458749984) (lf 112709673787531)) (node (lf 8781442908838841073806) (lf 94564443078700) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1777753) (lf 1135039055815114838) (lf 1777753) (lf 1777753)) (node (lf 141304224751857) (lf 7231862344203410636812) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 1237139) (lf 8456355847) (lf 140748628934694) (lf 1237139)) (node (lf 135251876954262) (lf 95663954772014) (lf 135251876954262) (lf 135251876954262)) (node (lf 62129454243941) (lf 124804099670030) (lf 62129454243941) (lf 62129454243941)) (node (lf 3522861) (lf 8117288046444081840142) (lf 3522861) (lf 3522861))) (node (node (lf 1318945) (lf 783720896249823260) (lf 8560280145480326545468) (lf 1318945)) (node (lf 97926681079912863791333380) (lf 9298194940028278063156) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16175177901) (lf 1022420480512458788) (lf 16175177901) (lf 16175177901)) (node (lf 3424613) (lf 6493992585651732906004) (lf 3424613) (lf 3424613)))) (node (node (node (lf 335877) (lf 131948911755269) (lf 8117414153830718210074) (lf 335877)) (node (lf 6862972516324592599178) (lf 8456536092) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535523139599) (lf 9150666036628746534988) (lf 44535523139599) (lf 44535523139599)) (node (lf 8523817079) (lf 8117206980551277395980) (lf 8523817079) (lf 8523817079))) (node (node (lf 783705509597364358) (lf 918836587491065914) (lf 1153035864554209312) (lf 783705509597364358)) (node (lf 11879702697) (lf 94566456492076) (lf 11879702697) (lf 11879702697)) (node (lf 1663131) (lf 131949851967584) (lf 1663131) (lf 1663131)) (node (lf 3326217) (lf 76969975152652) (lf 3326217) (lf 3326217))) (node (node (lf 14563877013) (lf 8926298208) (lf 990888681219276848) (lf 14563877013)) (node (lf 103366643826842) (lf 1035923580263383086) (lf 103366643826842) (lf 103366643826842)) (node (lf 108807751456828358694338600) (lf 1022420479438716948) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3277113) (lf 936826793187803150) (lf 3277113) (lf 3277113))) (node (node (lf 11476983971) (lf 95662746484764) (lf 8560226106682844512324) (lf 11476983971)) (node (lf 1035937878814244998) (lf 918836587021303866) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16175194343) (lf 1044959919260631078) (lf 16175194343) (lf 16175194343)) (node (lf 3408241) (lf 846758097967349780) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1646725) (lf 918828891043889196) (lf 738678303577374752) (lf 1646725)) (node (lf 97318390243469) (lf 8855220876281263800364) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192721) (lf 136347495694414) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303956299993) (lf 8559955859918876213260) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 10805715085) (lf 112159112151116) (lf 936838887815708708) (lf 10805715085)) (node (lf 1482931) (lf 6862999539014284247086) (lf 1482931) (lf 1482931)) (node (lf 1585320401323098144) (lf 9298276032309361573990) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3277077) (lf 7674737324360576057356) (lf 3277077) (lf 3277077))) (node (node (lf 18143888236557) (lf 136347495727109) (lf 8560280138883256778800) (lf 18143888236557)) (node (lf 12685107373) (lf 918833285802065972) (lf 12685107373) (lf 12685107373)) (node (lf 909421) (lf 1044959918186889238) (lf 909421) (lf 909421)) (node (lf 3293509) (lf 7969930266636251168782) (lf 3293509) (lf 3293509))) (node (node (lf 810742502000967812) (lf 1080962874132037660) (lf 1153049062720471132) (lf 810742502000967812)) (node (lf 14564270279) (lf 102261293056058) (lf 14564270279) (lf 14564270279)) (node (lf 141303419363505) (lf 124809334456376) (lf 141303419363505) (lf 141303419363505)) (node (lf 3219847) (lf 6493974572352735019030) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138823) (lf 138547391594503) (lf 1153035863883120662) (lf 1138823)) (node (lf 3288670245) (lf 1117004865827602460) (lf 3288670245) (lf 3288670245)) (node (lf 42336231399437) (lf 112156629123148) (lf 42336231399437) (lf 42336231399437)) (node (lf 958515) (lf 1044959921273897028) (lf 958515) (lf 958515))) (node (node (lf 13624369291) (lf 95666572099630) (lf 87965091430432) (lf 13624369291)) (node (lf 91276186993368266130636814) (lf 9150422824656682041388) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14832672917) (lf 136347495694422) (lf 14832672917) (lf 14832672917)) (node (lf 141304224653533) (lf 6493974566855176880140) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10182728842672787832836) (lf 126450682937351) (lf 792724797640802342) (lf 10182728842672787832836)) (node (lf 134702322458773) (lf 918829987267182638) (lf 134702322458773) (lf 134702322458773)) (node (lf 108203214755541699262988326) (lf 1022431474018287628) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3227941) (lf 8559964868217642598414) (lf 3227941) (lf 3227941))) (node (node (lf 85837127663781805736230924) (lf 131949851967495) (lf 936852081955291196) (lf 85837127663781805736230924)) (node (lf 140750106263712) (lf 98964502921268) (lf 140750106263712) (lf 140750106263712)) (node (lf 7584194661) (lf 1022420480244023328) (lf 7584194661) (lf 7584194661)) (node (lf 3227993) (lf 1153006176934510612) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1351813) (lf 5771591685) (lf 747682204699901978) (lf 1351813)) (node (lf 3959808043) (lf 138546787303452) (lf 3959808043) (lf 3959808043)) (node (lf 121510062301325) (lf 1117004865827766348) (lf 121510062301325) (lf 121510062301325)) (node (lf 8121131109) (lf 140752723837016) (lf 8121131109) (lf 8121131109))) (node (node (lf 918813498284261508) (lf 98965106901044) (lf 990879885126254624) (lf 918813498284261508)) (node (lf 1450033) (lf 1135001672419491884) (lf 1450033) (lf 1450033)) (node (lf 66526426882121) (lf 138546921832534) (lf 66526426882121) (lf 66526426882121)) (node (lf 141304157634800) (lf 1153011673955860492) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 3825410071) (lf 126452763508822) (lf 891809487940681776) (lf 3825410071)) (node (lf 1405189058262892584) (lf 1116988373153267758) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 66528037642343) (lf 1022431474152505358) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211569) (lf 7305658328797149446158) (lf 3211569) (lf 3211569))) (node (node (lf 10625756950164750401552) (lf 94563234840604) (lf 1044943972181000254) (lf 10625756950164750401552)) (node (lf 13758963909) (lf 1080962875072053300) (lf 13758963909) (lf 13758963909)) (node (lf 1135039063399170220) (lf 1022431475628900388) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3359079) (lf 7969732111551181389844) (lf 3359079) (lf 3359079)))) (node (node (node (lf 598033) (lf 136347495137287) (lf 972862187813453850) (lf 598033)) (node (lf 26941055082509) (lf 126452293746716) (lf 26941055082509) (lf 26941055082509)) (node (lf 12322920481182758518798) (lf 1117004866230616140) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 8523800663) (lf 5903624713299868942348) (lf 8523800663) (lf 8523800663))) (node (node (lf 3288473615) (lf 102263507648570) (lf 8560280130087163756576) (lf 3288473615)) (node (lf 132503030833321) (lf 1135001672419672108) (lf 132503030833321) (lf 132503030833321)) (node (lf 53332555702301) (lf 1080990361923141732) (lf 53332555702301) (lf 53332555702301)) (node (lf 3260685) (lf 140746884055052) (lf 3260685) (lf 3260685))) (node (node (lf 32437539397643) (lf 138546787385349) (lf 7969876242132420296752) (lf 32437539397643)) (node (lf 1548349) (lf 1116988373556199470) (lf 1548349) (lf 1548349)) (node (lf 132506789404873) (lf 1022435872601735188) (lf 132506789404873) (lf 132506789404873)) (node (lf 3440955) (lf 846754799432466446) (lf 3440955) (lf 3440955))) (node (node (lf 29140078338083) (lf 1035923578652311580) (lf 1153042464039993412) (lf 29140078338083)) (node (lf 4899528773) (lf 1035930175722340410) (lf 4899528773) (lf 4899528773)) (node (lf 1974385) (lf 1022425978875985968) (lf 1974385) (lf 1974385)) (node (lf 3506545) (lf 1153024868632461332) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1384601) (lf 94567060504620) (lf 7969732118148251156512) (lf 1384601)) (node (lf 130303739076749) (lf 6862999537914772619308) (lf 130303739076749) (lf 130303739076749)) (node (lf 101553901350691461164236816) (lf 136347495727182) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 141303956185305) (lf 6936651388628737638412) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14027071633) (lf 112159112331340) (lf 140748494667812) (lf 14027071633)) (node (lf 1532083) (lf 810743596881182766) (lf 1532083) (lf 1532083)) (node (lf 827491) (lf 1117024657439916144) (lf 827491) (lf 827491)) (node (lf 3227927) (lf 1153035863212032012) (lf 3227927) (lf 3227927))) (node (node (lf 33537051025429) (lf 8456536069) (lf 936852081955274808) (lf 33537051025429)) (node (lf 12685058221) (lf 9150503893848021368884) (lf 12685058221) (lf 12685058221)) (node (lf 909355) (lf 1022408385213284378) (lf 909355) (lf 909355)) (node (lf 3342663) (lf 8560280120191559106574) (lf 3342663) (lf 3342663))) (node (node (lf 88859811084653856798556166) (lf 918836583665713180) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012101) (lf 1135009369001033786) (lf 15638012101) (lf 15638012101)) (node (lf 141303419347153) (lf 1022425979681292348) (lf 141303419347153) (lf 141303419347153)) (node (lf 3441021) (lf 7674566193072293806102) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 155655) (lf 3383707) (lf 7969786155846221561878) (lf 155655)) (node (lf 15503532199) (lf 1035930175722176540) (lf 15503532199) (lf 15503532199)) (node (lf 1663051) (lf 8855473085556978401338) (lf 1663051) (lf 1663051)) (node (lf 132506789224625) (lf 1044959920737026108) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1006739467) (lf 1135001673023848492) (lf 747685503234785312) (lf 1006739467)) (node (lf 8707709976289488486540) (lf 810742497637990444) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131955422757008) (lf 1135033558256894030) (lf 131955422757008) (lf 131955422757008)) (node (lf 1153058410315186392) (lf 6493947545257412608012) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1812127763) (lf 1117004865827602439) (lf 1153024869706203172) (lf 1812127763)) (node (lf 1482805) (lf 810743598894448686) (lf 1482805) (lf 1482805)) (node (lf 1859747) (lf 1022399588180606988) (lf 1859747) (lf 1859747)) (node (lf 3195163) (lf 1153049057351761932) (lf 3195163) (lf 3195163))) (node (node (lf 18143888187405) (lf 1080990361923141639) (lf 891820483057057848) (lf 18143888187405)) (node (lf 69823216705583) (lf 98962758025268) (lf 69823216705583) (lf 69823216705583)) (node (lf 1941731) (lf 1022425977399590938) (lf 1941731) (lf 1941731)) (node (lf 3359055) (lf 1153003977911222292) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1597579) (lf 95666571690012) (lf 6493974574551758274586) (lf 1597579)) (node (lf 7046897705) (lf 6711525404) (lf 7046897705) (lf 7046897705)) (node (lf 100344827939109294114947140) (lf 1135019264605536332) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 679987) (lf 1044959921408114758) (lf 679987) (lf 679987))) (node (node (lf 42334217805837) (lf 1135002772535476270) (lf 846764695037116448) (lf 42334217805837)) (node (lf 97318524510351) (lf 918828888426643500) (lf 97318524510351) (lf 97318524510351)) (node (lf 134154915709076) (lf 138546787418198) (lf 134154915709076) (lf 134154915709076)) (node (lf 1153060608667254972) (lf 7674566187574735667212) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 12147957909) (lf 136348368306254) (lf 91263626313766) (lf 12147957909)) (node (lf 12013854871) (lf 95663283617838) (lf 12013854871) (lf 12013854871)) (node (lf 135805189808295) (lf 1022398488803180558) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211559) (lf 7969687072256372719630) (lf 3211559) (lf 3211559))) (node (node (lf 1319063) (lf 1135043454599921784) (lf 8117459208518689669180) (lf 1319063)) (node (lf 13356277955) (lf 1135006070466150452) (lf 13356277955) (lf 13356277955)) (node (lf 7315693645) (lf 1022435873407041568) (lf 7315693645) (lf 7315693645)) (node (lf 3375457) (lf 720657308400746516) (lf 3375457) (lf 3375457)))) (node (node (node (lf 319495) (lf 9060483100) (lf 1153018271965249562) (lf 319495)) (node (lf 12550774955) (lf 136347495694364) (lf 12550774955) (lf 12550774955)) (node (lf 8707854109071898132676) (lf 1117004865827799116) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980582645) (lf 5534662810227242549260) (lf 16980582645) (lf 16980582645))) (node (node (lf 9961448974183116652550) (lf 1116991671687872519) (lf 7969876233336327274528) (lf 9961448974183116652550)) (node (lf 11216124826914795126824) (lf 1116987273641639980) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 103972048137830297584074776) (lf 8456536160) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3514795) (lf 7231916387398939181068) (lf 3514795) (lf 3514795))) (node (node (lf 3825475609) (lf 138546787303429) (lf 140749299974192) (lf 3825475609)) (node (lf 34638710399003) (lf 1080959575597514798) (lf 34638710399003) (lf 34638710399003)) (node (lf 66528037642341) (lf 1022399588717477908) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375413) (lf 792711603501269006) (lf 3375413) (lf 3375413))) (node (node (lf 1319065) (lf 1080958476085461020) (lf 140751447654462) (lf 1319065)) (node (lf 56630687899719) (lf 918836584336949306) (lf 56630687899719) (lf 56630687899719)) (node (lf 7584210991) (lf 1022413883576811558) (lf 7584210991) (lf 7584210991)) (node (lf 3342697) (lf 1153018271562596372) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1187975) (lf 8455946245) (lf 1153035864151556122) (lf 1187975)) (node (lf 90673421238059478307651620) (lf 136347898544156) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 62128917192783) (lf 131948912230478) (lf 62128917192783) (lf 62128917192783)) (node (lf 2039929) (lf 6936642381429482881036) (lf 2039929) (lf 2039929))) (node (node (lf 3288604689) (lf 1116994970222804999) (lf 1153012775078117412) (lf 3288604689)) (node (lf 16174686353) (lf 1035922480751755308) (lf 16174686353) (lf 16174686353)) (node (lf 16980353229) (lf 1135039055815114852) (lf 16980353229) (lf 16980353229)) (node (lf 3244303) (lf 1153024868095590412) (lf 3244303) (lf 3244303))) (node (node (lf 1269907) (lf 8926511200) (lf 8560181059691454447664) (lf 1269907)) (node (lf 68723570860077) (lf 837768493180338228) (lf 68723570860077) (lf 68723570860077)) (node (lf 136905372803241) (lf 1022405086409916438) (lf 136905372803241) (lf 136905372803241)) (node (lf 3244351) (lf 7305793436785970806798) (lf 3244351) (lf 3244351))) (node (node (lf 88255274414891845003001860) (lf 837768490630152220) (lf 1153040265822011472) (lf 88255274414891845003001860)) (node (lf 5973286981) (lf 102261024538682) (lf 5973286981) (lf 5973286981)) (node (lf 13577312605488510795824) (lf 140752723509296) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3375481) (lf 8117459186528457113620) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 286731) (lf 3506559) (lf 7674692293861860409366) (lf 286731)) (node (lf 15503581351) (lf 102263037575196) (lf 15503581351) (lf 15503581351)) (node (lf 13758980291) (lf 9150666026733141884986) (lf 13758980291) (lf 13758980291)) (node (lf 8892402629997261095088) (lf 124808529051710) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10403029131) (lf 918829990421299246) (lf 792721499508572192) (lf 10403029131)) (node (lf 34637904994347) (lf 810742499382820908) (lf 34637904994347) (lf 34637904994347)) (node (lf 5839151123) (lf 131949851967566) (lf 5839151123) (lf 5839151123)) (node (lf 1007675) (lf 7674539165976971395084) (lf 1007675) (lf 1007675))) (node (node (lf 12013707411) (lf 112159112544332) (lf 7674728330355460833316) (lf 12013707411)) (node (lf 33538661720085) (lf 837765194645454894) (lf 33538661720085) (lf 33538661720085)) (node (lf 107598678076771388835266596) (lf 1022408384273760268) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3490077) (lf 666610814337318926) (lf 3490077) (lf 3490077))) (node (node (lf 51129505521677) (lf 126452293746693) (lf 140751447654456) (lf 51129505521677)) (node (lf 12685025441) (lf 1135006070466002996) (lf 12685025441) (lf 12685025441)) (node (lf 1958091) (lf 1022438072027676698) (lf 1958091) (lf 1958091)) (node (lf 3490127) (lf 693635710233821204) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1089541) (lf 102263507337244) (lf 7674566195271317061658) (lf 1089541)) (node (lf 11879653541) (lf 138546787237916) (lf 11879653541) (lf 11879653541)) (node (lf 100344827939107644646129676) (lf 1080976068271849548) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2007219) (lf 1022438075651555408) (lf 2007219) (lf 2007219))) (node (node (lf 81000834017453136196747268) (lf 918833288956182580) (lf 8117414157129253093408) (lf 81000834017453136196747268)) (node (lf 96218744414351) (lf 9298077842039919706156) (lf 96218744414351) (lf 96218744414351)) (node (lf 12618104419557713788998) (lf 1135033558256894038) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1720444884832141374) (lf 1153009474932572172) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 10256777027746147745798) (lf 138547525812302) (lf 8117414160427787976742) (lf 10256777027746147745798)) (node (lf 16510238870) (lf 1116988373153202222) (lf 16510238870) (lf 16510238870)) (node (lf 9076843046387410583718) (lf 1022407284896333838) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3440941) (lf 720654009865863182) (lf 3440941) (lf 3440941))) (node (node (lf 1269903) (lf 136348502573176) (lf 1153035866433257532) (lf 1269903)) (node (lf 55530236715075) (lf 98964503035956) (lf 55530236715075) (lf 55530236715075)) (node (lf 7315497005) (lf 1022408385884373028) (lf 7315497005) (lf 7315497005)) (node (lf 3514795) (lf 8117288049742616723476) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1368199) (lf 9060515868) (lf 990876586591322138) (lf 1368199)) (node (lf 11745452171) (lf 131948912345116) (lf 11745452171) (lf 11745452171)) (node (lf 8707854107422429315212) (lf 9150621000632472748108) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980549813) (lf 639588117061419020) (lf 16980549813) (lf 16980549813))) (node (node (lf 9961593105863866925062) (lf 98964502642693) (lf 7969930276531855818784) (lf 9961593105863866925062)) (node (lf 11216124826914660876304) (lf 1080958476085887020) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 136354006106264) (lf 126452293746784) (lf 136354006106264) (lf 136354006106264)) (node (lf 3227913) (lf 8560081960708442816524) (lf 3227913) (lf 3227913))) (node (node (lf 10805780631) (lf 8456421383) (lf 8560136023695180660784) (lf 10805780631)) (node (lf 94905178115550791936065562) (lf 1080959575597547566) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66528037642313) (lf 1022408384810631188) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178809) (lf 1153018271159943182) (lf 3178809) (lf 3178809))) (node (node (lf 11208532131) (lf 810743593928343580) (lf 7674737355146901635140) (lf 11208532131)) (node (lf 98531217821732469624815622) (lf 8855355991966666555450) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8523735119) (lf 1022431475763118118) (lf 8523735119) (lf 8523735119)) (node (lf 3506539) (lf 990873288056438804) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1187973) (lf 810742499852582956) (lf 1153042461221421082) (lf 1187973)) (node (lf 95119232770189) (lf 783720898934194220) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750395921) (lf 6711672910) (lf 53331750395921) (lf 53331750395921)) (node (lf 13872496543863466164280) (lf 7674512144379207122956) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10805715087) (lf 102263507894330) (lf 8560081973902582349860) (lf 10805715087)) (node (lf 3557187619) (lf 9298276000423524368428) (lf 3557187619) (lf 3557187619)) (node (lf 53332555735073) (lf 138546921832548) (lf 53332555735073) (lf 53332555735073)) (node (lf 3178773) (lf 1044912086343729164) (lf 3178773) (lf 3178773))) (node (node (lf 12550627475) (lf 126452897726564) (lf 1153035865627951152) (lf 12550627475)) (node (lf 68723570810909) (lf 9297996781644673400884) (lf 68723570810909) (lf 68723570810909)) (node (lf 1117020816129196200) (lf 1022431474689376278) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3195205) (lf 8117459183229922230286) (lf 3195205) (lf 3195205))) (node (node (lf 6641602578041397330052) (lf 98962489376796) (lf 8560280160873489334360) (lf 6641602578041397330052)) (node (lf 7047159881) (lf 1116994970223034426) (lf 7047159881) (lf 7047159881)) (node (lf 132507192074449) (lf 124807857881144) (lf 132507192074449) (lf 132507192074449)) (node (lf 3473785) (lf 1153042460818767892) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060515845) (lf 7674737329858134196246) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 112156897542172) (lf 3288670247) (lf 3288670247)) (node (lf 1663115) (lf 1116994970625966138) (lf 1663115) (lf 1663115)) (node (lf 974965) (lf 1022431477776384068) (lf 974965) (lf 974965))) (node (node (lf 11476787339) (lf 95663283355655) (lf 8117360113933724549152) (lf 11476787339)) (node (lf 34637904994319) (lf 837764095133827116) (lf 34637904994319) (lf 34637904994319)) (node (lf 16443449541) (lf 6711672918) (lf 16443449541) (lf 16443449541)) (node (lf 14020088513050675216444) (lf 1153006176397639692) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1220629) (lf 8926265422) (lf 1153035864822644772) (lf 1220629)) (node (lf 103915996995733) (lf 9297996778346138517550) (lf 103915996995733) (lf 103915996995733)) (node (lf 108203214782563847118798918) (lf 1022424876948422668) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277089) (lf 6051207674188580175886) (lf 3277089) (lf 3277089))) (node (node (lf 51131384569877) (lf 1135039056553410672) (lf 1044956066809086008) (lf 51131384569877)) (node (lf 12617908384) (lf 1080962874132316212) (lf 12617908384) (lf 12617908384)) (node (lf 1663147) (lf 1022408385615937568) (lf 1663147) (lf 1663147)) (node (lf 3342673) (lf 7969687075554907602964) (lf 3342673) (lf 3342673)))) (node (node (node (lf 565253) (lf 5234720773) (lf 1153009475872096282) (lf 565253)) (node (lf 1400875) (lf 126450683002908) (lf 1400875) (lf 1400875)) (node (lf 121509793849485) (lf 112156897706060) (lf 121509793849485) (lf 121509793849485)) (node (lf 135256306630834) (lf 140752723771472) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 112711552835723) (lf 98965106835508) (lf 891800691847708704) (lf 112711552835723)) (node (lf 1071953480082866318) (lf 94564711514156) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 53332287348809) (lf 131949851967574) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249050873) (lf 7674584201973245181964) (lf 17249050873) (lf 17249050873))) (node (node (lf 1253401) (lf 8926265430) (lf 846773490995888176) (lf 1253401)) (node (lf 66524279119913) (lf 95664223207470) (lf 66524279119913) (lf 66524279119913)) (node (lf 66527500755045) (lf 1022420479036063758) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359023) (lf 1153009475066789902) (lf 3359023) (lf 3359023))) (node (node (lf 53328528777241) (lf 810742494416699420) (lf 1153042463503122492) (lf 53328528777241)) (node (lf 11953940559313576148996) (lf 1035926878798266420) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16980484301) (lf 1022424878559035428) (lf 16980484301) (lf 16980484301)) (node (lf 3457381) (lf 6936714443421567451156) (lf 3457381) (lf 3457381)))) (node (node (node (lf 598021) (lf 131948911755271) (lf 8560136011600552755226) (lf 598021)) (node (lf 1417261) (lf 1080990361923141660) (lf 1417261) (lf 1417261)) (node (lf 44535523106831) (lf 9298239989218691383372) (lf 44535523106831) (lf 44535523106831)) (node (lf 8121147495) (lf 1152999579327774732) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187857) (lf 102263507501114) (lf 8117540257918819696672) (lf 1187857)) (node (lf 11879702673) (lf 1035922479141126188) (lf 11879702673) (lf 11879702673)) (node (lf 14765605018) (lf 1135043453861691488) (lf 14765605018) (lf 14765605018)) (node (lf 3178765) (lf 936825693676175372) (lf 3178765) (lf 3178765))) (node (node (lf 14563942553) (lf 9060515936) (lf 140749300023344) (lf 14563942553)) (node (lf 103366643761306) (lf 9298239972726016966702) (lf 103366643761306) (lf 103366643761306)) (node (lf 108807751488355205487591464) (lf 1022424877485293588) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3309881) (lf 972855590743638030) (lf 3309881) (lf 3309881))) (node (node (lf 12013854883) (lf 95663283355676) (lf 1153035866970128452) (lf 12013854883)) (node (lf 126457260597382) (lf 102260353384506) (lf 126457260597382) (lf 126457260597382)) (node (lf 16175194287) (lf 124806381371440) (lf 16175194287) (lf 16175194287)) (node (lf 3441009) (lf 7674692292762348781588) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1253521) (lf 94566926106668) (lf 738678303980027936) (lf 1253521)) (node (lf 103915728511117) (lf 9150368781461153497132) (lf 103915728511117) (lf 103915728511117)) (node (lf 101553310987325458780586000) (lf 138546787385422) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 136905775456473) (lf 1153002877862707212) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 11879456909) (lf 112159112216652) (lf 972867685371543588) (lf 11879456909)) (node (lf 12550840499) (lf 7527082325669036064814) (lf 12550840499) (lf 12550840499)) (node (lf 1585320401323032608) (lf 1117019159881777254) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3293461) (lf 8117459182130410602508) (lf 3293461) (lf 3293461))) (node (node (lf 33537319477275) (lf 136348368306276) (lf 1153042462697816112) (lf 33537319477275)) (node (lf 16980091067) (lf 918833286473154612) (lf 16980091067) (lf 16980091067)) (node (lf 893003) (lf 140752723296278) (lf 893003) (lf 893003)) (node (lf 3342661) (lf 8117504219226196017166) (lf 3342661) (lf 3342661))) (node (node (lf 810742502202318980) (lf 1116991671687872540) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 15638012103) (lf 1035930175722487866) (lf 15638012103) (lf 15638012103)) (node (lf 132507191877809) (lf 127558583386168) (lf 132507191877809) (lf 132507191877809)) (node (lf 3375485) (lf 720658407509721110) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1204359) (lf 94560953008133) (lf 1153040261929697302) (lf 1204359)) (node (lf 3825541157) (lf 1135019264605519900) (lf 3825541157) (lf 3825541157)) (node (lf 51132727140421) (lf 112156897558604) (lf 51132727140421) (lf 51132727140421)) (node (lf 974947) (lf 140752723673156) (lf 974947) (lf 974947))) (node (node (lf 7453250302387237781643) (lf 95666437914670) (lf 936836688792453152) (lf 7453250302387237781643)) (node (lf 91277957943850287122169894) (lf 9297996777246626889772) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16443285653) (lf 138546787385430) (lf 16443285653) (lf 16443285653)) (node (lf 141304224522429) (lf 720652909951582220) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10182836929063844724740) (lf 126452897726542) (lf 7969786164642314584102) (lf 10182836929063844724740)) (node (lf 1098981675319574692) (lf 918829987938271278) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 108203214782563297027211302) (lf 1022435872064864268) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3260709) (lf 1153003977508569102) (lf 3260709) (lf 3260709))) (node (node (lf 10805797015) (lf 131950456062064) (lf 990895278289043516) (lf 10805797015)) (node (lf 17181311136) (lf 98962758172724) (lf 17181311136) (lf 17181311136)) (node (lf 8389533805) (lf 124805307678752) (lf 8389533805) (lf 8389533805)) (node (lf 3277145) (lf 6125039689778361270292) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1613957) (lf 5771591687) (lf 792718200571035674) (lf 1613957)) (node (lf 3959775267) (lf 8456421404) (lf 3959775267) (lf 3959775267)) (node (lf 130306155323533) (lf 1135019264605683788) (lf 130306155323533) (lf 130306155323533)) (node (lf 8121131061) (lf 1044959922884509788) (lf 8121131061) (lf 8121131061))) (node (node (lf 7527046280383705464964) (lf 98964972798004) (lf 1044923081460006944) (lf 7527046280383705464964)) (node (lf 26941189365801) (lf 94566456344620) (lf 26941189365801) (lf 26941189365801)) (node (lf 66526963769417) (lf 126450683117664) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162371) (lf 747674508118507532) (lf 3162371) (lf 3162371))) (node (node (lf 5972893719) (lf 126450683002887) (lf 936845484885475376) (lf 5972893719)) (node (lf 11511308765289616048152) (lf 1135002771931185198) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 62129454243913) (lf 1022435872199081998) (lf 62129454243913) (lf 62129454243913)) (node (lf 3244337) (lf 7674593210272011567118) (lf 3244337) (lf 3244337))) (node (node (lf 1297089471455658008) (lf 94563771711516) (lf 140750776483902) (lf 1297089471455658008)) (node (lf 918844288368394372) (lf 9298276004821570879540) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1957999) (lf 1022435873675477028) (lf 1957999) (lf 1957999)) (node (lf 3424615) (lf 1153011674492731412) (lf 3424615) (lf 3424615)))) (node (node (node (lf 598041) (lf 136348502523932) (lf 140747823628314) (lf 598041)) (node (lf 33538393350157) (lf 1117024657037197340) (lf 33538393350157) (lf 33538393350157)) (node (lf 1712209) (lf 1135019264740130892) (lf 1712209) (lf 1712209)) (node (lf 7986798679) (lf 6051198665889813790732) (lf 7986798679) (lf 7986798679))) (node (node (lf 5435957263) (lf 102263641866298) (lf 1153042461624074272) (lf 5435957263)) (node (lf 11879686289) (lf 94566456524844) (lf 11879686289) (lf 11879686289)) (node (lf 68725987057693) (lf 1117019159478976612) (lf 68725987057693) (lf 68725987057693)) (node (lf 3293453) (lf 7674692288364302270476) (lf 3293453) (lf 3293453))) (node (node (lf 10404224881745549475850) (lf 138547391594592) (lf 8117450194722365145136) (lf 10404224881745549475850)) (node (lf 33539064504365) (lf 1135002772065714222) (lf 33539064504365) (lf 33539064504365)) (node (lf 132506789404841) (lf 1022438071625023508) (lf 132506789404841) (lf 132506789404841)) (node (lf 3473723) (lf 8117414147233648443406) (lf 3473723) (lf 3473723))) (node (node (lf 55528894275619) (lf 1080959575597105180) (lf 1153049061109858372) (lf 55528894275619)) (node (lf 5436416071) (lf 1080966172667134010) (lf 5436416071) (lf 5436416071)) (node (lf 62129454063665) (lf 1022431476434206768) (lf 62129454063665) (lf 62129454063665)) (node (lf 3539313) (lf 972858889278570516) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1646745) (lf 1035922481221517356) (lf 8117306070738196004896) (lf 1646745)) (node (lf 130304812884109) (lf 7527082324569524437036) (lf 130304812884109) (lf 130304812884109)) (node (lf 132505178579145) (lf 138546787418190) (lf 132505178579145) (lf 132505178579145)) (node (lf 9445854497302812360920) (lf 8117243009348296425484) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14027202705) (lf 1035940073407561804) (lf 846766894060372004) (lf 14027202705)) (node (lf 1466531) (lf 810743597149618222) (lf 1466531) (lf 1466531)) (node (lf 843875) (lf 1135039055949430896) (lf 843875) (lf 843875)) (node (lf 3277079) (lf 8117540246923703418892) (lf 3277079) (lf 3277079))) (node (node (lf 51129237069845) (lf 8926511204) (lf 1044938474622779448) (lf 51129237069845)) (node (lf 16980091061) (lf 9298077846437966217268) (lf 16980091061) (lf 16980091061)) (node (lf 811051) (lf 1022413882771505178) (lf 811051) (lf 811051)) (node (lf 3375437) (lf 1153049057485979662) (lf 3375437) (lf 3375437))) (node (node (lf 10847144904496058220550) (lf 102259816349724) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14564335817) (lf 102263037886522) (lf 14564335817) (lf 14564335817)) (node (lf 141303419347121) (lf 936852083230507068) (lf 141303419347121) (lf 141303419347121)) (node (lf 3473789) (lf 7969714098252183502870) (lf 3473789) (lf 3473789)))))))
set_option maxRecDepth 524288 in
private def p39036 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f2e2e284650b061f2c22c478f8f5e1e3a94ac0ff01054a463b68760900b2f049488a8b175619042da8bb90d1e166c2e192ad0d56201440387f7252a1a52956c65d17311f063ed87c0a5234bf440387f706ce1a3c2cd9291255a4af45be52938b064a4c3af52fd9782201497e92b117314c2640287590d5b1a34356862306914bf62e78b8ca5d31d6c3fb52d18bc60af4159529586d227da948c68f0b364a4434947818f0223263fd87a888ab11545e046c989fe4a5222ac8c90b0a4bf45df92d1160609344fb86c906e22a2c16885b5056611545dc46c9a5a22c0c97e8bbf25d223242cd868d0d321fdc364880505fa4c0c5d99307841e199419653038cb6172435552e9a5fa4ba2464c8c926054c162c984d6a6074b4458192d5849a4ad2941c3c90a2d2326981835d25fa2efc9688b03049a1a3446488c5174a4b5426a817102de4adc2cc85bf0bb22ecc32d92c925054c0e968920f16054c06317830309420eec01652ff8a6a178a97ed2d116064bee12692f986ee486297bc5b10d721a8a97ac4dd0b5e029c92252f387fa020a978c41109c6135a94ed2eb06b2135c181830525391c163f98704a5df1c5c976c6d100c54bae2cb84d68ea71f943a952d1a5a248141bb92e9977e27dc26f8ba4a5a31744945824715162e6432e868d02da4b4490147cb8f961fec3c447a18f421d5e3d28756a5cf170c35552e58bae1842971c7cd0b054b8632686a48d871b0c3fc52df88ca179a96ec6c90fee1a5296dc24d06ad4b661268598a59f4b3c3cc52d78c5e1292358c68d0d611eb6129817106b11e1e2e786b0890f121c3c346c78d8e1eb293ec06324fa0d0a96ac4df13ed4b4e32684a4a5a30d741bb8bbf259316b496486aaa59f1fb440552cd8d1a1a4c94f92cb8d1a196c2e486ac8a3f13fc28f52c9a53e1a6295fc5b1257d4b1e281850704214afe1bb92bea58b1b243e48582a5871a6c960c5830fee201c3e452bf8d724ace32686a2a53b105c20a802ca513091c90c440f8826103c016445583f22e349448237048e09345458b0308aa48f45df473782da0d5222ac5a30d1a115440286c90fee4a4494e869488ab0b042d185c30d1a1aac30b861f253a1a543fb87f90d921b0c39b87c90faa0a842c184550bcd4a269599288a57b13844fb52bb8a6a146295cd29b10154ade282850700594ab62db8bbf255a2eaa95ac2fd06b54ace2d185c30d1a05b45cc92b1100a1b243fb8ba506ae0d741bb8bbf13ee137c34c52b18cba1aaa3c1c7db0f054abe2d184650812029c21652ad8c821a52955c5e325531fe43fd87d4a54f47fc3e952a5900e1f4a951c68d0d594a1e1269286a543093415b529fa50a201294ec37113ed4a6e3f687bea53308f414f529784720b0414f5201a402160a94ac3c90a3d4a4e3ed87cc852315e42c085e70522116a948c64117554a3e5e086ab8d1a1aaa946c64d0d414a2e17e9286a5132a2c17e837506a54a1e0b6835aa50b201c3fb47398fb61ce2941c37515154a063318684a4ff0d04031927d8eaa1b463e886d0a4f70c0431b5279874e0f4a93bc03d0452073c0f940bb807209dc05d52758de249ce3fa8712a4e303840dd410f821e18da937c2f706a549b617a832ea4d700ec17a8301025147e633291f8a4d3051c0a58f32a4cf0fbc1f590d2a4cb073c0f852638ca20c821d4c051075149860278243048a084292fd0b707c642fa92ec22b04520a0a861d0c307be0f7486250c3a19a0f94861525b9b460f7c6d243a987520f4292cc1d504a9495e8fb83d724ab0fc41f98446a4a708941109072a4a30434094524f84460cea926d22b017a492e12185bb249310442cc524787e61222921c6030915490602883f7010548fe13d922b807202ea38dc7f50e351de63f98778a3fb10040414cdd82da48e2626c7850b061b1c3e74bb182ce05ac016475b900e1d62362ccf314ae47f4362816d180e056434684d32456201440486c90d861fdc3ad8cdd19e216dc8fd835d07020dfc5708bb104760bb41a746c59906173c52b8c4d090613742318409035a134c915901b100a203465586c90d8a1e9c3c684f3095a116290fd22709e5121e40387a68907120c03d8486a3fb487c8fe86c9100a48aa90fc4dd243e104462651fd8d1a47f460387f719ba33c4920923f15c21dfc921868d0fee337467884e509ad491623184090859490e2038411189a320c2d780a708c610b2920c68d0fee33743268cf0a47f16e4905c3812415337626f83690d32169466e51fd8d1a48e4570922b100a1b243fb923d19e2137c8fe523d86ee481291dc46309ed48e6123837506ad484e2d79212a46f1a341c385d1047a1ac490b834ca41b13f432285a9241948d62dc864d24670e04351523185ee0c92917c0c5036548b61aa83570c5e162c354522b8d1a32ac641865d0b9e1aaa914c2fd0c6d489e8ff87a6a44b1adc35252238b721a8a910c1ed0105487e26c84d6a43b104426b521b8c8616b41b68694a4330bf41a95207869618749035217901248563fd875aa427029c135521185da0d22907c2fd049a0d4a906c1e10a1d482e27286a8a413118c2795207869a15e434a457187fa15c2902c16d24070bf41aa52018ff61f2a8ffc807100947f62d6869906e2295a8fdc64d0d5147e628185d9041e14c28fbc3a907b115ae20483c908b115a62b480810ad5) (ReplayFast.packedGroup 6 0x1a6634586988a1b13f4286450f89fa143a9bdc50526f54d2e281934a96db090c5b640bb81ee02ea93cc05124f14e5e2e792b0a4cb08a4932525180764942108c04f04210f6602883d887a701441e943d180a20f421ebc05107ad47de02891f683e300f40f840c18072030205ec0390179076628381d8875714141d54129807604a206ac04b01a914c62818530817f00e405f40c38072030a297c5030a5d14b6281852c8a57140c29545298a0614a20f7c03d03dd07de01e81f683e700f40f941f5807a07d21dfc03f077d486e345921aa4c300f4930535f8b6a4d7a963c04f258d4e5612f825b1d791afe35f8016813302642cc5393a2f245cc335914687ab0f542828636a72318dc08a938aa71f165431b538da16646bc27891b2a71716542c9809f256d4e262e48518a70f012c02782b4a6d7140c107936aa70b16a40f08266a7071024231845aa627192498951358cb619746574f659eca0a5489a5381a08e05d47684689a192142483f46878d0e18ac3444fe19dda3f840c390bca6f70fd41fd83aaa6df05cc0c38e92a6cf192431b534d8cc6159c3404fa99f563c2422b8fa8a4c301ac01081f29e433a8c7d381952179238e7908e4902f63c2246ec6630f7f04cc1974065a6aa01923a5c7610eda4d9a34ac68b0f7d019603282d90d2a4d7c3ac469585b2093417e8663256a0cbc0cf839e80cb4d543a5806526fe1a5444588bf115a23442d28641047a1aca464c66306591ace1c3937a8d2b1d2c032937f0d661a523acc38507311ace12b838526dd1a56032868b0d2a227c470887b12fe0b841c385d126123e7c4b687610cb61db440886b28d2b1694321868b007200f4039875910da0b84142866326121644930839f104a184419681b508be18bc34184b51136137c34a84fb0ff323243fc475980ca00e401e80730eb2238c1c388dd1111238e01c803d00e621c446ec2e1050a198c9849261073e069c19947598b4a190c0328039007a1d649a685d105c20a1411b928505c24c24321806511c6237441784df25994dfe01c803d06ba4df498a88ad06da21c29bec2e105154dee2e892858d164a129a7c14324fd4d36321868b10da21c443d8f9f0b4a1efa3acc97f11120b849a793090a661d644c8406580ca01cc00d934ca6f313f43d8850d0a661a029bbc6410b4a4dd63458694a6e7140c9b5537185c2091c142534d8cc60bf419682110ab64d32398c7db0e614dbe01d803d26db441c7ee830d230148c60bd8d78a42300ec01e864b246140968138fa102f63a7234bc68b0d2d3e7e11e92109d37409474d817b1f3d4dae2ad866126954da698481f9057a0a7a9b0cfb31d5e05ec81b535983c2441a984c55b25bb175430652858d2a4a14984478d8fb61e32949c7b71d4205ec81547b782e6061c74547598b4a13f4321868b007200fc47787b7115608f41768349080e1d6440387b10fee142c34d84d90836113c48747bfa5ba1d623dbc8ef115608f417683490b9a4a4a3a5d34d0ab6262c299897b0f7e175c9af888705b226c49b093590b92196c34685a909fa191428687b10f6a1edc40387ed0fb61d643de872f0e9614640fc82b3046e093447482ed06be4daa3dfd3590cc6229c0398065269a156c00d821126d2262c299897b09fa191419682eb05fa23a4347823d0f7e221c2d4835f0a1a1ec43da87b7100e1fb43ed87590e5e1d2c9b5c34f04d60c540bd88628f7f17343df5369a69a156c4c585cd12f6198c19682f51196078444387bf85c226c432d87bea6cf2044965536586224d8e3db87db0e954d860f09358a6bf00e401e82d304860a129aec18710c54d6e3da87ed0e5d4d6646593558c964d529abc2e1073d4d5601d803d05ea0c8a9a9c1e11b694d4610a8dd4a65b018c99680b0a69f00e401e860d0b220a129a6c64926894d2e2ea852aa69300ec01f84a7095212d426c84f2a68f175c16c860ca68b198c34047bf807200f4145835d06fa232c142868d046e091c47483870d660bb4404921506911e2e3df87ed0f154d0e3ed87b6a683172428b46cf8fca1b3c031533f8f2e06f43b58718a6174c2c031531180c64c440f1533d8c82169427e83230642076c1ae850d0d2a4cee3da87ed0ff91e6e3cd86f98fe61be299cc457095a245299bc1bd263b4c7437e46f18fea1bc299ac40908554cce1768312a6630d8c54b532f951e0d8c550532da6361b32995c71503894ca60a3927ea64f040c09753258ea61cfa939c1bb0db349cc36c532387ba49fa990c6450fc31fb43f086288f3b1f943ce531f8e221b8e3f986e2a63b1f9438a531b8fea1b6298cc15701f6020a98bc04d009e0cc298ac36706c621ba33fc3ff0cfd4c4e266868292af25544ab8082a6231c6c366530f89921b4603186d10f3d4c2e98586cea61b0fac0a484f1099211f43ce930b8fca1e4a97ec04b05754af60218031010e036406381e70dce1c763f2871c930725fc4c18082a51f03cc041528d85ce0b940414b6d85a620162eb82b68f9b04f40a584b08f9708740f147c989ca4a323ccc7ed0f3111563e4845516d91f264028bbf0b6e2df43e4840917191f264028bbf0b622ee45d585b716fa2e3423285c50b3613f42dc8a8b04761a3c2c187c9100e1f4c2f08535176614cc3e687db101a161c2c287cb078214a4329928ea54b160c2f092a50f914ab68eb8509222d)) (q (ReplayFast.packedGroup 6 0x52a6790843b294f023c05e54a580be01840f3812129471c8437b54a1810e0324055949fa6361b92a4ecfa700be017420c843b1d463c84043811d288202aaa49c07707b6526c85c9493216a0fa4a4ad495217d524ea4d90b907b64f0492f807d099a524c2b9549b87b60f7c1f290b729334f0485a5497860200b2a4ac4892927180c8605471a8e21b9aa48c3e5217252442718482a9230f6c1f290b9292201dc2718484a9230f6c1f483e707ba42fc85d90b707ae156c267548f820e058409786fd0e1152360b0948b8e0a1b5a356d1ff0eb61ab2a44c6350c620cc2a43c68f290e1f143af880d0d59521e30f8625290b4a8ca41d2170691520611781f2a5574aac34952f3807e4bcaa3fc7a50cdd51f632884a6a8f74cec2855479820e04b2a3bc0dd01b6424aa3ac08b019151ce07480df1e5545761f583e522b951c637e812c9f7700cc01b80351f7551be3328530a8db174411e9284a8d70fac71954699c46374428a8e3a8ab31b343b18558a8cf425c8b884f122d9519632d92cb25721f6293cc3f124f1518e3d2880aa8c307340f1545f84ea07c2a2ecd61061e370aa2dc03f0072112aa2cd22709ed515e2d68698a8ab4a7c34c42ef814e06720eec2ef03ba0c52a29c66326cd514694f8696a89f198c2ca9366a64f4c9c15b544d81ea030aa25c6f10df551262e892a286271d24189544788c630baa22c22125d9510e31d8696a8831b7437a543ba5da50eaa1fc5d1168d50f65d18cc103c22b3aa1dc79f098950e62dc837b0d4550de33193fc866b083c19a54358b561a62a19cbdf08c62f3aa02c655280950c63288636a46716e4919542f86ee162c90c542d880615caa15c1e10c8a1432a14c2f524c5509e1b187e2a84b0dcc1cd540b8cc6502aa11c37527c1508632786a2a83f191c341541d8cae1f82a0dc64f06fe1a8aa0cc2ff0421505e2bc869aa82b0bd418f541384860adaa08c1b5072d503e1218598a81b0784188540b8c921a0aa04c5a50b5a2b62a03c73f0ea60d0aa02c693253e1abaa01c36914c54fee32185ad27f550062d58c3aa7ff0b441ce53bf8c864efa9fec64b0d054fee1b6869aa593174c96453d3849a4f4a9fcc36f0c861a5a977d2ef03754fde1e084b2a7eb18ec9ce53f38c960c829f8c597050d4fbe9f78bbb06c230429f7c36f06d22daa9f6c07b077d4fae1dd84a0a7d301dc24553e784760bb41a753e58952055c1fd84cea7c717241b88f9ea4af4bc4271817124ad4f861238352a7bf08ec1a753dd87da089c9858478a7b716943208692a7b3091c9e953d7812248aa9eac1eb05054f4e1b9926ea7a34b3c25853cf8f521e9c9e6c6c323fe1a4c2ba86aaa79715ec35553c98a660f0429453c7896a19b29e2d29f26e94f0e2ec8528a7830e9c1e8537d89b64e74231937d10014efe1b7869aa77b0ecc9ddc76b00c54ee633687af8f5e1f9a9dbc3bd276b138c25053b38c8e4dbc2018682a76319242658682a75f1b0c3f452c388124b0a9d6c7430d994eae0f09282a753043c09453a78d9a4e963a182cca747089c10c87eaa743005c372539f825e1be436042d785ae0b54041435185da0d429cec4db273716ac349456b88c615aa9ccc5b70d454e262db84e90d414df636384f2a5871a2c11e836925854de6111927ea6e308bc0fb536f8c8e1a029a0c2330ad94cf616f82db01054cb63668743059d4c9e0778082a59b16ac26d92cca61b169434d5301897219b2971c23d06a14b2611c87c4a52f14dc33652838c8a4de292bc30526014936018932ca40f1a2c99e42918ba60a427cfc68b2591201e01c924c8ff71a2c90347f581d24c323f9c65f25051fb602892568ad7172c2b547eb89fe4e223f2c18b26dd1ede0c487b68fc71a3c7cf47db808a4c9a3ecc4ff26811f462da937c8f9f16d49b847cb85fa0cb23e3c0350f951f0e2e392968f7b0ffc242451d89fe147228dc4ff0a350d36347834c8a1713f4285411b8066046a28bc4ff0a2d079601a81e483cf00d40f341e3806a078a1dac03707690ece01b83b2876f00dc1db40ad806202b2057c031015d02a601880a8815700c405540b1806202c2097c045025d04c60228130825b0114096411f8066047a063c043018d032e02180ca8193010c06440cf8086033a066c043019907f602381fc83ff011c0ff41fb808e07ea090c03302410ee601b83b88403011c100411d806604721e6c04907990f3e02483ce879701241e546af8d1a1aba28cc4ff0a311cb63fd872c8e1b1fec38647b38ff61eca3d7c8070f791dce3e887728e3f1f4438f46dd8fa21b723a0c7d10e811ba63e886e88f2b1f443ca477b8fa21dea3b8c7e50f851db63f287708dfb1f9437e46f38fca1bca3a6c76d0e991cd63b687348f0b1ebc3c2470f8f5e1c3a3e2c7db25c51ed63ed87d88f4b1fb43f547498fda1d223bbc7ed0f691dae3b587768f471dac3e347978ed61e8a3bec76b0f2d1dbe3b5877c8ec71e943e247438f4a1d0a394c7a50e511c863d28720802f1fd400b47258fea1dba383c7f50e0d1afe3f986be8dab1fcc3b146d38fe61c92314c7e30c51160e3e7858280c71b5403146cd8da6018a365c6cd00c51b063658062802f1b0400b47618ec21db440892a2a577170427f92ba8f0f1a343c343498d1e0d221a8c68f06a10d2e347834a869f1a3c1a746938d161a4a34dc68b0d35) (q (ReplayFast.packedGroup 6 0x12c430d936726ea161c2ca92c706ba4974a6c54dda73a185c2e194dca9bf133432484b50b3e537ca7194e529ce136ca278698a9cf513c34c84df13a553962e18afb15ee1974a6ed4dd244e1aaaa71c16d25e1538695386aaa89f0bdc1ae944f24dd537e2cf83070c86486c349939d09b2137c4e994df25e212a40b8816f007e0eec41389b5005a0c0ca1154dfa4a24bc2a6ec46d09b613caa6dc9d106ce26d2a6cca6d06ce2c22a6bc2eb28a553569788a6ca9a74bc44e954d1a54e1782a67c6c5199153362b380650105532e244855b07ad532633d86770c6d531e0c194a0a98b0c340f154c38ede1bb2105c24b041653062ec82b2a97f52c436044518206047a224c4510b121122a5ec0e9267e11daa5dc11b067652e63ab86f683fb14540fe54b781d24caaa59c005015552c637c812ca95f0384018804502061b2c37894a8a957162c2cb844ca953061c08e54a5820a05cc08e47038ede1c0a164c6cd0e860b22a51c3b30ed61b82a4ec07d099d526e07f848aa92b01dc2675493887a122aa48c0f90911503e31584a4a55716eca07526182ae133a92fc535195942fe0408079091142de2cf92aaa16b0f8c367508785ea23227fcc6650bb2083c2954f2f8b12165c14147278b72193e32786a88e3b10cc21f85988667087c01a8045027a4bb2195c3330c660caa290c4ad025d125e0e6805900b61ca43ab872103fe0cfc29b81e680c3125c31b405380a6423c03080ff0e4d0186029908f07b6018485a83e907ca42fc85c860709110186029908f292600fc03090b907be0fb485b90bf04664902030c03f00a6423ca4a90bb29260f6c38e80610466181c041804d00963fe479784991f4e040ca4e848a80c3497ca55841900a6423c1ed803f29260144041822f20ee08ac84381cd213a148475190bf0e3a525485d805f00ba018424c8fa729220c34a5281210a721bbc37a86d30dba07f4055828d010a021c06a8f2e8e3b525424890ba80a71c7485b83df2172014c75183dd216a10ec1ed9261077d52467d390bd295205fc81652618e3a42dc1ee90b507be42e40298ea3087603e401380bc8e3b1c74393d49b21711c760298ea30a42524c01c80f92482525485d83db07ae158c267452187b642fc92f83ed07d242e485a843b2931044e089863680a7014ca5743a782060472029c05320ee00f4a4a90bb29260f6c11883a70cf6125c24986510ade42d485e926103ee07cc93b851107ca109404182570396421c85c80f30e4d0e9e0299077046214847d380a1292a42eca49805f00ba01841ed8d9f0e3a42dc1ee90b509223c84a48863703a607cc0f8830704ae048484e86f50dee1d043ab82cf074e0d0aa48c677099d1c7602990770462525485d83db297a367c38e90a785ea18da3e3c1d303e51c760299077046207cc02990771b3e074c31b452180a641dca4a90bb29260f6c6cf8499093642d41f483dd217e42dc1eb8521063a18dc18c8128863b08c4014810f063a07ca1d3c5dd07b6199c2a790bf00af08c42b94053a92a42ec1ed8d9f074e52447d394b1216a0f7485b805300ae125424d90bd0332429c18b8637075f14841eb4057a92a42eca499251092a40b40c190bc80a752c485a83a704ba52eca488fa7294608b484381cd292a42ec02e8061092a42f421280b10db61b5c38e87c703ca0c1c1d7949300ae014c094925102021afc044902ca96352447d39495093242eaa51c03b292a42eca499241216e0f7424c90b4a9230284a4a90bb022e528c7909491092242d2a48d4a30142045ca4854a3874e52ec12e9493294652c4a5b90b707ba42d4979804d00963fe47978103010e52caa58c05f00ba003c00994b0a96f52ec1d3949300a20974a5192f3216a017ca5c86f5296d1c9e3938f2ea973017403086dd0e3e02c41d881e4a947017c030822d210e42740e6830d0242528c0f143a784ba0284a4a90bb00ba0f6c85f925f07d242d41d3849909223c84a5c86db016210641df54b98142525485d83e9216a124424c8f211f4e017ca5c54bba97652be85f925f07d252bc85a54bb84ba52ec85a83e5217203cc79794bf298a530485a83dd216e01841ed94c2a98b52ec85a83e5217203cc79783dd216e09741ed83b107ae14442919087039a1c9aa60c0870142017438e86db01525246a488f20a97f52ec85a83e5217203cc797808700f2097402e94c10e3a1b6ca5f80a8a98301e4a5d90b507ca42e40798f2f2982004c1ee90b704ba01841ed81e507620f5c28885230e4e421aa60c08707ba42dc12e805d00c20f6ca5f80a90db61b7c36b871d0e865304a61c1e5039a421c29183d6a9830f7485b805d00ae014c03083db075e1afc0e581cd210e148c108856d051a177416454bf87ba42dca4a90bb29260f6c6cf8495093642f40cc8183214e40b492883170c6e52f633b85210add52ee12e94bb001a021c79780f321720284a4a90bb00be017424c84911f4e3c8485e811d08461bd436e80b0a977097405094952176017c02e849909223e9c79080a90db652e637994b782420c3484e54b5864e18daa59c0a1292a42ec02f805d093212447d38f21296302a4a20811ca95f0e9c1ed83d0a95b04140bd811ca9570f6ca4cc3a7077d52561ed83e1216e0f9ca4c472780ba018414a808703fa02b498d8726a9270f6ca4990bb07d642e403b83ef2929) (ReplayFast.packedGroup 6 0x1b640de5575a9621c42ab9c503148614dc52055719a3e19ac689556f9bea19ac71c556daad632fc2a38cc8aad714dc29e8cc08e8f1d6c3a355699be237b42108d12aacf36046bd830d1a9155962848da0aac704ec097556181ce4cb2aafc049008a35b2aaec0bd2ab7008c09455599e724c12aabce431c7b38f43358df894af140c52b8537149d5556aaa84f109de38e2aaace2f09da38aaaa9c507046207ca3b1c7630d995546281850507a50b2614a82c8905b20a44168082aa9f10e4aa6c3f9077d552e116832caa93053c19755478c6218d498b4f3980763ce2aa2c6310c6a0cbaaa1cdc31ac20c346fb55418a0654fe5288a5f0a6a29621dcc0630ed60ee2a9ec50313ea27cc29a89f0aa770fe407c843b091554e690a834aaa6f140c036806b0ad91d2e1c3874b0fc554d6a9a8d21030e357aa9ac18b031e3412a99cdb30a1237b2a98d5311b5234840c381751abe546c6c75531aa62342c0bc818b1a12546c6825531831e060c0ca8d792a36352aa97ca430a6a29127b5ce3f02f23daaa49c0f9292554963679524a75b4eb4162552d81f2121233fc6310c5a100433f552782d6059c95b55239b3636541868d4aa96b0b4c3064f7b845608427b5cd911c7e062c0c78d611a463ce60868f1f811e4ada78ac50300fe01f42b649798802181c463c0ff091123062e1865525450f5602283d51e3d1b4636884c28a4f1b343ab924e893f16142c582b687ab011c7a28d4500923dcc1ea8527296a01247b980471e8a0f542918f7f0a4e548c6a2862f24ee3d6c79c849f1ef6018424d8f6b2a4e3c521ead523008e3d140268329064e3d6c0238f4500923dcc93c8f6b07aa192493b8f39118e3dfc24f85091ef6230424d952c918f08b446343d580923dcc93c8f5b008e3d141ea83f507ee4ec47bd92771efe3dac4bc8f38918f0fdc2b7449f8c9225e43358f6b118e127ca96c30d1e2954ae0858128aa530dcc90155238ca2011c7a28d452a4525e6335850912f1549e18685091181549638a81c2aa470ca4a5a5521839e07ba9c4c64d2711547e07b922aaa3b0bf4332832e86a70c0c1288352a073054c0944b1b88da119c58d4fb7a0723acc0bd8fb6aa37055492854238c7a508aa8cc0f701fe112aa8bc5b3090203d42265515873618241cb55138c0217dc2cc550f8c92541a353c6b90d4d02de05b89d6aa1b169429b8b14a9a7129c22084a4a8430de4a1040b793ca543432e89d90d56202436180b729a6278a05bd50f13b2543432e86ab10121b0c1bb80b6a567198c19740b7816e277ca6989e30b624acaa69c16d29a554469e286aaaa1f1974a8686ab10121b0c4ec80b713be05b4a8794d394ee4e74a69550daa1a2792a87c6b913c554362e789d48c2b193497b46138c2a161430947f389fe1fca9fbc32f0a5204ac9fb550b8d264ebe9d7866c816f02dc4f255098ffe1ed42f0532b8d9e4caaa83c663245102de05b89d8aa0b102422c538f8a8e19b205bc0b70cba275a97cc2fd0c8e4e3c97c40b78b861aac40486c3016e48f44f155038b6e13a435455018d76156c9a254d58c925352a7fc37d063d2bfe57f850ca9fb13948fd473da6361cf2a7dc4e923f51ebe33687af0a2d53e63d287d6a9ef056426b462983c218a49a1850ca9eb518c95147b98f0a1ee20fbc23103ed53461fe83bea44b0f249cb880d0f1a116253bca7729a2278c4ed8645139e18e4272837f244953ce4ef94f18b86168423685e0a9d708ec1a454df85ea4d9aa6dc23b136929de53b89e0a9ab1adc9c454d18c82276a9f0c6650c6d29de31e89da8fbf170c32a854729a24a8a3d6c28305120b7c05e4247882a0efa0b7c0b70b3e29dc9bb864106ba0dc41b783690d2613642708b0f0fbe2bf417b82470ca20bdc3d6816f113622745388b49163e4adc20885bb063e4d9c0f58661005a1fb41dd83aa8fbf19042cf85c30a8e1f7c32a82f70ca21aac58ac80d268614340ed831e960718cc18f4a77816e2d0a0f4d4eb101902de2cf80b703d2137ca2786990d260d741b8863b160629dc58a82f727c11ece3d987d483d3167c2e194d50caa18ec34986ab101a202c3da87a503d2151c4ed54d98a8e143457f866ea9ab02dc4f054238a8e142a581c63b0c862c0a57fc7b30fd107a62f084eb0cd902de05b939d0b3e136c34c86430c82276ca278b1106e20d740f487dfa51229aa0f4c37105ee508c53940b78b3e02dc1ae94d481731cd43ef40b795fe53642cf94df016e137ca2786930c822c4205bc649104e20944e889db276e138c978937709421294a6d8363077604342dd89cf024e4cf4a7780b9016e020c01681e905f20c7aa77c28b050e07ac124802ca9db4ddc4ed54df9612274ca27c4df06d21a6257fc59f289e537c34986410c862bfaa6fc59f289e537c1ae84df139e486c94489b4a9d71ed42f154df8d324dd426f8643139d513e2cf944f29ab1a649bb84df13b5091e1ac824729a953761d684d9094119ce3398636a9b3167c2e194df29b2186c30b86410c86537434c84df0d56202c3cc84b5139e539c09584b1166d539e331926ca9bb1904588836913b553662e1859f096a537ca6e94d90d264dd426f94e6a9d347fc35554e786ba536c26584cd25e2209c412933d03460e5aa6ccb09163a1974355880b0f32536457b94e58c860d8c9ba54d98cc60bd4843926d0256)))) (q (q (ReplayFast.packedGroup 6 0x4cde0839336ad3b04ecafb53e1a58e4f82b2ec6552cb959060839640ac3b0384b0e54c781b2531aa57c13b295d48962e79224ad270fbcb49568b82865a2ab02c1432c0959be21e966eac1b037cb06560381c6580a290c13f0a41582606f9608a8c30854a304f1f80723c7aa54c1412951528606c94a083fb086c0fe54c5843e5312a0fc6b7283d59fe118969cac03055cb0f547d824a51f2ae9c2312c01508e2ce9422ab63161cae9557982ea56c23f9c5cb0fe5517e117945ea8ef037ca3b547381d651ca9d1c65b274550262cf94088fd7196c3f547db82721f6a3ecc65b0fb11f2e33187ca8e77037416695790e75274605b89d0ac0f0234b0355ed81e257b21eac04307a956460769590a9f716dca7d5265807a499217dc2fb2cfd5aa60fc832cad4f1d6c1a456a58aea15e4a4240bf877e009c05f56a3846615cab50c0f901855a7e1f983d6ad3b0ff42b7569b8cd60d0204cc0f101aa57b404c5699844e5a5e0a586cead2b16d43075693829619ac2645691806e1db4367800b07655a3e07b9660ad1b181c2b9568b861a0482b44c0f9087a529aa65d4cb099d5a1e14a95e4ad0b16142c88282ad071d0438b568181e603528fec23323f9026e04e809b0b3102d605a802cacff0be4016567d805607c2b3dc0f3090959e62048426acef4aa42f354ff85ea53fab3ac3f307a5525625184a10ca24942a38d475020e51c215cc07b29290ac615c8591056159ce5a691f9199d59c640886b0acdf10fc0479305012159b635d855b0d0d596eb2d8446acd70d9c50156698ffe4d0c2875667a5ce489c27c56658c5e0cbab31c0f52cc3023c915565f8b3e5392b2ec63b2a210926124809eacb716ec9158448acb3175429456578346135aa25c10328950e9e09c83a6acab095c0fa5653867e5714096565186020452b27c08701b202aab26c26f0b31079600a81e4ac9707340fd56498e3a02f2b23c03707ca4bb2b22c3a507ba0ecaabbd5770155590e1fa8082ac1b022cb065641806203a409d8045297d55aeab594ceac7f19ac26255a181f25682b1ec30d2bed0a2e37f812c85030a042c5828aac770124ade5639a8e25792b1bc1570e4d4f86014821106024f82b1ac3f707a558ce22080bcac6310ec242562f81ca1084055562d811202aaaf5c1412bd54cde09d9337025d58ae09e82272c5304b41a095c58eae1c02a25c13928965712b13c08701b20322b12c3f507a1588e38981c4abd7040caf55621811a03b405e561da6361c94b0e561f87fe133ab0ec425031e0ecc00880aaa16b012485a40198032007c04154b9a9720482b0dc4250155586602292eeac2f0ffc1e8561582521924087561380920e949de52438802490aa52c1412949024604880930b31584601981c50e261c5437886cf000e04723d0c4c90f420d0ab07c29b018d54861149520ac1b115c06455bd806656f2b05ca0513e20d8c5295609810e1084056560781da48aa393c03901ea020a1c1c3ff09150ab61c18726854f0a9c1568598ac0b0414186811aac070974056426d84320cea132c2650af209b2b00c3fd0ae557fe36695fd8eae0ceaafdc04707c6145436681ff8e5207faafcc035027e01141f79444abef087c19d55f587ae0f6403d802701a9512ea25811cabe7039ca9255f189121214af7c5b3089d57b604b82a701a957ae0c595e9837a49d408e53c187e24f028fec0ff23f9579e01b83e725d9579604580c68f6f1edc72d81771ccd56e6adc818d02ee3422af1c4ad1ae9578668e84f11a3d383e70884f11c1d577eaed81772b4551965198a43144a0f24a3255dd812a4adaa97d52f1481576e6c684f11b15576670381771b2151965258a41148654bca324f1f803a3c7aae9c5952ba5575e31886350c5a0c7c3428f150251569ead38db31bd20c3c6a955d581b634f2ae9c28929020a1aae8c5df1b49573e31695cd875a129aae5c42101ca02c2ae4c5151711571e09c95c5820604b2ae1c1352715567629a8c4ea6a3567470e83e51c6536be6d793511b85570600981e2a8c30c3ca3055bf8c0a15a2aded2ed0dea0472addd52b1ac155d6aba81baab73360c0ba8d14a41716e4316920aa4fb06346918d171a3e340c1f7822724f956de6f4818d1a2556d601e8039051149f601b866b0086036c93e55ab8b2a18d4283862d050e0a0c79c95aaab67011499655a5a5da19acad255b181c256be04480a8a903141ca4055ad89d20efaad5c32103e556a631a86310659497e2818cb324be32925d5c5030cd62eaaad3d5a71aaa0c246a655a786160c346da55a58eaa0cfaad1ce0109e2380aad0c43d017936be110821b1b5d567e01b80351b6d56761f683e91c2d4c460e69310ab37566c0c481771a91566e6aa81731b055666acc86caaae755cc52355998de20482acbca190a6e285a6eacdd51a2a061c6aa4dd58312375200ec01d00ce02f2acace3309e238eaac9c047008634c2ac8c08d01a937560c68d048593177c1644dc79b8e379410b8dd49b8f089410d8dc6ab1f0fd4aa8558d9aba13c46ad558b9b4205cc6c255899b4a05cc6c555878f8a1d7c1a7558594ae390aac1ce2f2b03177c6f147df8b3a1f7a52bc50314ad55060cf832e94af550452b8bb38a7a151c5264bab97662eac29a8bb8aaff0364976557d8f3e1322abdd25100d23ce2a95c14d2a5555e637180c6aaef) (q (ReplayFast.packedGroup 6 0x604690a93de8c9f0dfc327567988c659e2c07c7b5301560362ce94f98a8e4e3ca7c980b8b8a119c2f058098b821782c03c54714a9601611e8348a5bf168496f57058b8a119cb8258038b1247eac00d33b0d255ffe8cc918f09de4292a5ac5b50bae52d2bfec4670bcd5fee23685a10bcd5fe62e185e0afef038497756ef8b9e5bba39ec73d0589492e28185d924955fd61e0950588c65412becc651094212941de97d8ae4b16acb9257f389fa169cbf557f183f20ac2bf7c3bf09515fb60ac92f0afd71a3c2e8823d0f895fa6347823b0b461f12bf3d423271e0eb425a84a0afcb5f940cc81911d455f9685e818d1dd94e3e31e938eafc7119c2368c1eafc311b45b957df81ce4bba970c4e525c12dee233846316f55f761b289f0afb70fec25457d9824e020ab68c2432da15f5e31e85a70a192a26beb8a8906c2271abebc35f06ca27d2be7c4632f9d5f5625c84f2af9f1374be79244afa7090c2eb82d305655f4629e87f2af9f05d427b57cd88da1f7a403c091100d54e60ac9538af97119c27957c98b621ae49a357c78b9e4a8abdec5d12f795f162c4858f0c195f0e1b08b04af83105c05e57bf83023ababdec5cf16615eee06982b6af730dac11c82c12de55edeb5293c4af6b117c22e57b38b6a1832974c34925d21a6ab80c5472e015ec63a48310af5f16cca2d57ad8b3e1a4abd5c44f07f21222bd4c07705d15e9e2d68aceaf4b170c2e78c72af47013402581b286270c4c3fe53c9ae6e1aaa0e0c5370b524d8a0dfc4090bc24f2422c4059837e01640e057a1a53e4e5aa10c401090949be11e978086f30de4937858b28415e7e347823b2ddf1024b77579d8caa4b9abcdc5030ad2390abccc59d058250ac9add35b27095e5e1768314af2b0af41cf536383c250ac9b183148e8f0bb411d81e1069e1d1c18a579386c20d9454257918eb65c32972c2d925c95e3e176978d8caa52161c385d1047a5212314c6550d1a13f42a386288d4f16c4353578ba4ca0caabc4c34f2f0f1d6c3d8578585da2ea2bc1c2f506595e062e9840925895dfe0da839eaefb16d4142577b8b9e16b4b2e577985c20e5abbbc2d105095dcebb98396aeeb14dc3f5577385c21af2bb8d215069d5dbe2da8286aedb14dca15451f8b92147a359c367047616b4359576b85da5da611e834eaecf151c65f57658446149abb1c24305a25b5abb0c59d0f895d7e11582e8aebb18b4932831eaeb730fc63b846519a52e165c28b76a92f0bfca4b5759a36646e43359180aeaf024c76d4b85974611945c2409381825b2404984d6aeab13fc2e592c0aea700f401d8324aea30304b64825325695d3e12185b505a65b42ba6c41102da139c26b534b8cca4d2aba5c22904215cde2e89736ae932924ba3d3db14815d162eb924aae6f173c59452d98bae4b62b5cc5d72d7105c60b89736ae87437c7f781871e09516e03a803f007201bcaf8945aae8316ac61b528983f25c628b5c4ef22d50dee1bd9288ae7f064c7404ae195b214dc570573d8f6a1eaab9dc4110899507627f941cae7314dc629474d8e9a200a0b4c63105fa4ad40b493172e6f059495b573581220302b99c4b50c955cc617d86368c97198c3258684876b14241da572f87da1b3ab96c17b1d555cae3ab86deae53198429457278c5e18cc342572588121f12b91c5ab0ba64b0ab90c5331ff1114e22987c4ae3f013c0288530ae3b165c14256eb8b825baab8dc1cf04215c662e0853d0cae1462238c47101c2179c2bd842ca63f4c7c0de5577811203840ba9576ae2f14f432b866eae2b1194b3c57138c965052b88c1f90a315c3e27f85cb0f895c360ac834eae171714b815709841e0cb2b83c0b90bcd4d962d181e10a8e5364286862326c95c162ce85470bc15c0e23285e0ae03508cb7fc7b30bc15bf636794b6adf716242cb8288adf300f401c8280adef16842ce8c48a49316cc92456f586ba483ab79c0a70b5e09a2b78cfd91dc6061c85756ef8b5e1f12b76c193032a42ba96fc5c525bd5bae29e85e2add333ec673853719e15b9e2a38cf4888710d42218598adcb1ed42f34ed7a0963b5c0ba909ea09f413c85181751db553662ce94d8adc7024405e56df8b3a151ca1187b30bc55b7607b80c29fc35b74b6f818b1fc15b862e385e28a5719842954fe1adbe05fc8134f219fc23c840c5818f1cd15b7e7c681791f415b7684b8fc502e64112b6dc0f92cc15b6629a8cf8adaf083ca6043358cca0cd2b6ac53d19c5027604e808f08995b4e143962105615b46143962128255b3e10482b0ad9b19942ed56cb849a0d6ab64c08f01815b1e17096c58b6a1842581c62b16054f5612293d4ad874d0c3da850d04b6178ab60c1db2d7f1694320850cad7b16742a393430f6a508c20f85e0ab0f1a3cac341e98b861674460854703d15aee2d384fd03c208e41b592c50e56484a968c5d91ff2083c29992d0ad4f1fdc2be96a6a6d34da49b956b9848616d42cc56af86be5abab5bc0a706d63acab5ac36d04720b0490d93852d671cd440153c5a78a4a8ab58d4e525d2509aa75c2ed06be53aab57c2ed04760d243af8731270a0af41cc561182825842b56c13b2c311e860a587a0a99b1594a66568d84665a32b55c21f2bf957a60a095e8ac270f74b095653827a594aafdc21b2bf556ae2c395aaa977050ca5d569b82965a6ab4cc3ef2d31) (ReplayFast.packedGroup 6 0x2ba62cb858b28b5297e5dc8c0f14be2fec66e8cfd15d232cc32e8c8b18aa173c1ae83771f3e33ea62acbb9240a303a5fdc77f18aa2ee46078ad109be5d3467d477f97f62ba45688a5f19fa322c65985cf25ea1974a74877e99b316e43544bfb97f62ee677a8cfb19b220344048783242a33941c08ae914be47dc62a92f102b22ee28fbcad125ea322a672c80d19fa1a3ca7d94fd18aa16e46728ae909fa08ecb778c8a9deb336440486c32e464ddc6724cd999fa32cc9cb8c8a99af4bc42414bb986ba0e041bf8ae927ce2ee2151c80b0e92203439893430b5208ec176835f0c8a0784a1582670622615c18a850f07d208949a7429d854615f414e4cd186ce08ec1c38ccb8ba24a12661c5ad06e21a6a64ec12b18eb07e41954bfb99ba303a5d2c5b72e752d262d085c705825c1cb794ad199b2291ea418cd7148e61945fd988915a208ec1b28b4909ce605c5d28c9d05da19749788a0702b230f6bd286ab242e0d3a5a4ca4730ca2fecc448ad106ca520c66b987b0f0a30f405385af0c9a139463a8409140e3344241846508560eb42508b4906fe3b7c15c80c29693330cc328bfb2906335c272864d148e62245688c3d014e61ec3c285af18ea10245038cd108ca10ac1d684a9094205549358483070e2d24a95925102520cd426b8023199647dc64e80c107923bd2661d48319ae61945fd8cd91986139cc43950306ba4bc40ac9869101248541a6834b04760bb456882ad1749621e661948319ae139c66c8a4730ca2fec328921d174a0564176836106964a4440898689987520c66b8cc30702621ac45d2b90fd5621ec438cd12906185466b4cc3b10e3344a418cd71986604c5d24cc3948e61945fd8ad106ca08ec61e94eb0ebe1cc46619212b10f30f4c438ad13113520cc1f8cd6b10f33642e1948319ae291cc328bfb04760d94356872b2426076c6618ba5282b19441bf941499870784661588585da190c9745883857a0ac2364c65f0d915cc63288593082e5cc2c39c80d272d51be106946eaec30b0496f52c189fa5d8234ac4fd0b4a4b049bb44318d2a0d3a214c4310aee10a2c25c5030add520ea4185a51985520ec328bfb3096330c66c948330ca2fec1c38b4930e6332c32d98818b9261fe3209510b0e75d8c3328ff9041e2b4466185332f064ddc5d287ff268650aaa41ccd92906173c63a548399b261945fd9285047a08ec5a48ad130e61fdc8ff92cb2ec6332a942d28530fe1874a41587fa546185c942587d86fa0b441cc5873948e61945fd836930e561ee66c880f193a4e5c63a58798b3e4dd2c3bc61d069d61d61be83988b0713f42d384090b0561ce9bb8cc2860708c40f84251860609441ad5871812202eac37ced502ea4272c36c2fd0ca20dcc18f586baa560cbac34c78718e91b262e586c8b0cb61945d2984985ee6122c32c2fd30c9619e20a83aab0cb48f466b864319ba2b441b685ad250e33645a48c9d0ba25ede32e9510ad4f13842d593be8ec3023c01646218c4e18841c3876125c55a96b5297b72d4e4dd2c31c651007a00ec19158618a6e1fcac2fc537260149be27e926f0fa65c0a3d7c6590792172c3d753018cb24c02b81c5c52e05614e27e9852a4df1a3c937585d83a20952c2dc60b0c1a03fc242491d9ff224725fbcbf70bc51ebe29b87aeb0ab615419d57038a8e5c0ac2cc16d2439615e13580e304cd61562a6821f2d7d57f6afe8700b0a716a49644b0b8b9e1744585452781d6149ac28c6552f3a518c9c7584f9ff22cfac26c65d14751ac61c386b0b0970da4523584986e61cdac1ed6a919e95c8e1b48a5eae13170c35856a98a6a1fcaa6ac4e12e45505e90a86c3282e0d3294cc5d72491015e1fb8056981b18bc31597088bf717ec2cc4c0b8bae0b643074c09870e4a62603c5c50b8e2cca5fbc0eb2ec92faeb5497188ec714f429a8cea8aaf1d8c2ab4bddaf3a11b490f4bcd87ea0f4a503c5b10d721f22213cbf717ba2f3421384dd140d109e5f58bcd181a4e5c40786c718161934a6a880d0f06102423184f3096a12e42508c09075a109c2cd85a10f921ad460354d589ca302a600c65d25cd2f3660091ff179a302c9c494d50d723024606979d180d30065e68c0b17d61f9c9c494d50d7230246068c070caa12e49c78c00b077119cb334c0b981660f4c1d58478d76502ac1dcc0b308e1fdcc1d5847981a2fac8ff939717b96116233859f09e61fe4349583db07a2fdac21c6550d5561061c092f6b07f16e41c094fcb07b137c503583ba7b63002988c215262160e604380c6b06f09dcb47583582a649427f0c0c101865b24b6e944d004601dc0948fe0b0673a7c0ca8fa2af5f1044bd757578832029c26e9756b06312e49be57b1a7f60db40f097b10ff960be2c0842ca6775afc99d93dab05b0eb408b84a8b057040cade582989b21a5abb6c5a92ed95d7631a975c876b0fa41da56ed830e5bb2b4dc2272d355a1e06e9686af8f1974be3451f8cb6147a0b4c59502d15bde2cf96f6a85716a4a15541f8cc6507ac09c5b1302552fe02394beaa1b1904a86527d828e49f258ac63d1629609e2d9860cb04b16e48fd5823967e2d4c1e48b30b0430d841b28a8ea9b708f4a6d581f86be2bcac0ec533301511c60738470b037140c2ea860f01220b84a8f581989ce605e2db864e8f031e04279581580ee1212c09c6b92835))) (q (ReplayFast.packedGroup 6 0x31c69f454bb1560a742cf98af14a91526c55829d0b3e4974c5a98af31720a74c55925d316a18b4940866717d6140c29a85490a96263c4c98ccf09be4f6c40086c7092a37d427a8147037249fac5cc6310c6a0cbc14e98ab24ba62d42cf98b9315f62bc66384df0d321ffc3e0850319c618d44648ca903f21b2464058b9853a62ac92e98b50cce551c5f585030a6a15242a5898f1326333c4c884df27b620043638135256e13d40db81b924fe354c0b981871b02023c68958b58a06297429a8a54a4bb18b494095470c6218d492e8a55316a481c4fd9543316f49dc19658b590d2141c282849517624c1292ec62d2502551c318863524ba36ac19798b31ac200ec24a8f6ab167141c2828173030e3644691808f022200e4016525d8c5a4d1494095470c62165431a8393072a4864703832d06e20da492e8aa0b1571a4414e96d53155629e318863530d56006c00850a97d72fac25a98ad314d62c61be81f0b15b551c31886350c5a4a0478a989d2a964bcac53c4b5314e1a44c554beb896a629c348862d17d64a04c554beb97d61904c5695470c6a618c25a98a7053a167c318858d0b2a140c31685692a8a50dc903810b09424adc26c86930ffe4d0c28681db2e260e44196822d2f764b1a9f9c5c10b8a32225f5d8ad096a629c14e859f0b2618d42c385030a0e18b46718a550b8262bc5f58ced2502331c26f86990ffe20043da870f0bc2117c23684f11896112c050819d022e4fcc191837d060562be2ca835d06d248646024beb8c7618c431a98790ffe1f045f558ad896a18b4c549544b1571af4bcd58a9aa56129ac53c29d0c5a14cc94096d4a9bb1f5436187d70eee18b432093db29ba142ac52c0ed01050c46176836306215606ac08e3eb14737146f3825d1a4962866e28df9061a358ac4fc22d258d6276281989b80f601e42b650b78c8242dab6ac5032daa151c29a8cf6adab140cb6a8cecb12b177c6f342738a0e09ccaeec22f03e157462c68595313a5512ac1d5831c7d4ee66d595d11b314c9e0f08aec9ef737042848e1a99e70fec2524999801a52a214ec595264e0a7490c8c1327723dec6748999133a140c67995dd1bd236746ec8e07044e051c07385370a7249faaeed5dd177a0d7c1b18aed241633faaeec3a119d2140c67995dd0a6e297c35b9894abbb0c1c6d58df71bca051c11180e7249e1d543a082cf06ca298a7bdcf7b0b2a0a7490c8c1319d218d4283862d05aa0b440f88aed063e2ef41af93529ef7140c31886350a0e3dec1965403a58e0cb29dcc595053a486460993270c6218d4281856931360cb41cb822d26470b449634deb8d06100c9a0429d853a18c42c685950c6a0cbc1969899045a0e4425ed2c703620ada14ec4bd053a02041fa83fb19d2267c4cd850319e618c42c685950c6a55141968cb7026a4b1c95b80d3056e0b446479265079217366dc8e270a12385225ed32719d226644ce850319e618c4316868514be14dcaab8df71b5638ec1c881471bca088c65b84bd097257ca28dc1112bb90a764cf899b0c6216342ca8635053a56a4963832f02a2020c16b80d1056d0a761ae8213096a4c9c6748999133a140c67986310c6a1414197832d03f2080c114822b16b20e7c2e693b914be1adc67f85a50c824ddc3ff93430e721f0428d853926460a746f595331bae0efc14b8d3503564bc2991cce90c6a18b46ca85091b421264191952317790a760a3927f0682036c073874f053a0a8436a823d0715146e6fb8dab1bca142c28d814701ce4c8a9dcc6570c7a14dc9dc8518a64f33a44cf899b0a0633cc31886350c5a500c1c9838f065e0cb40a798990d02297c29b989f264e080c5ac81a531254c9e2c68595264e4b1ac4fc38f0b1a165404092c7313b069415b58998c62140c3168569045a1a0cc4bc4030ad9500e67485950c6a18b490c98971826297cc4c85333136482c67f85a50c82627418f81db0a1a1ddc3fe940326ed627631885950b0e140caa9828326820e549d8589b8a6633a42838aed060616a4b898bbd0c8a569c176835f022e4d8ac4cd89714be165490c8c1319d2267c31886350c5a1a1434086b7072a33fc196925d15da4994bae83671b6a07845de525d82ae16542c3828724ba132c39358978b2a48646098ce90a0633cc31886350cce14dc2b48e07312a482c576835f065a5d745de5895a80633fac49cd431c260a5c6f2589187fe1222bccc2392f31623e200984ab11b138c97884110b66111c22784812cc162265e08baf0a6e2edac43ca6714aa14dc52e587b94ba299c29e8a62a543175c9505869b0d240dc0c18eaeb0d305e40c78e96b0cb61947d9818f1ced61960c59864a51f0ffc947547fa8fe1ff228fd3032572147a83fd07f212e09747555865832a3aba8f8d0df23e213c48f55843a2de445c12e8efcb01f00ec01c803d1f7e3af40c39080ae47218c1b588caae0f0db41b8882cac8721a41b889b0a3cf13bc27691e6a8b703540d9431386261a6a3c5c56b0f161fca9f3c5ab0c7614f4a84939aa52f15942b38082a3c30f248f046a18d721a82902c409244947de77e906702f63faa88fc657252d3bd62e7984299fb16949818535301e203267dc55b2e5133961b798788e9b0dbc9fc874d062932ce35d93449917029c62c4c55852e447a607c0bd018616d40484bfb827e523a5dcc0512c85) (q (ReplayFast.packedGroup 6 0x8b4ae88210975f16342c385030c22183420080fd045a53342b7451d9b9210e414e86310c6a488428e825724fe2ebc1838385065e0e7ca9595430c06497403a8168975f14746e484390c6a18b45d798631c260c8a9dacde31b82097469053539bae4d4c6d94e13aa8e0a74318858d0b2a18d42818507065e0cb40858779256e384c11697bb04214d4e12e8d12a543087c1118db09c27095c6fb8de51b8636ac7098147249e09743a78d230daa581cc49838c975f147412b92212a8e10e414e86310b1a165431a88d1070a4ad4197832d02224adc04a8779056e2c1c963822d31251de62818507276914769108dc9087218b4950935306ba2ebc2818ae715be0a7431886350a0e0cb40fc94030c82169435d937715e22b543ff87fd0cae4d0c3e087a50cda19bc285851d0a324c0425f814b30aa0e942e5874f0ef20f2a5d7c35d053a18c431a85030c5a53fc1708baf176e1694320832f073e54ac35d937717821ffc3fe865726861e94336850b096a57329a9cbc329fe2bca950cdc908724d4c1839547053a18c42ca86350a06141c95a8cdd065e0cb408888892a564adcaa18095045a084416c92a0a8070e7c9dac2e505b208429a9c6350c620cb419783072442372421c829d0c5a0e14a9582e12a860e7c11686bb30960ff420184a6a4bb18c42c686350b0e183c30886bb2a96612a910c29d0c6218d491083969b9318c431a98b7053a141c9da8dc92a8a380e0d383969b9318c431a837d19db499419649818c6218b434286030d050b3e11180e7059d10e614e862d0a6632cc21c42c79b36366419e9325058d150e21d83be8a7338942778e20887314cc14e858d0b0e4d4c3078e030a66161c14e858d26a6183c92e853919da18ec2818ce3087211fc6638c8118964e743ff878d0ad632a221cc43926a614e46768cc70a8625f625c8ca88a870a7429985870b1a183c6f085431b92260a2a1c50319c615142a1898112fa0a742ee86310c6a04dca998da701ce4e9c1469402aa6718c431a95489b9337cc2818ce30a8a150c4c0897d053a177406b80fd01f212046d38d1f1896051cab080a725dd10e69a9853924ba02046768dc9053a14cc2c3858d198e020430785052a660efc21c956f09be2952a99c29d0a66161c2c6860f0c5a1284253956509c654caab2c07d0c6218d4316832f065a042c11494ff025154ce6258adf14aa5a840539570a76b08bc17081f08a7314e49a9c29d24ff18c431a922185ca0b64a014539a4ba14cc14e858d0b0e183c29c8e0387fe372631886350f7e133a29cc29d0a66161c2c6860f0a0a37241fc83bf087210ec29c85372ade140c9108cce8a73140c67b89a9135a520c29d85391c06488626f98869c0737d46908e391bc6052c071927e9b93372431693b49b930a7429985870b1a183c22f85a52a8e140c28385050c5a380c25384a126a6372401d84d9314e02049ed947d063607c43ff94ef0f0602842168409192614dc6444e03ae7231726e4c5330b0e0a742c6860f0c821694aa385030a0e18b425384a1007613649ed87ff26864d4c0ed850f006e0fa4aa2810b029a629c18d9887016607c4ab292652d42084c1b88dc91bd234546ec8e03008e038c0a5866b24fd02ce95b85870a0a53bc0599220a6a718b425386310c6a4d4ca7f986aa6a718b425084d927b61ffc9a184a70c82169431a85032aca54cc18f9353311154ce28195652a66089c2998587053a1634306860f0c6218d41c9832f13265a84a958147060e0cec3aa95a30a12376c12e8d16ab47051c1138dbf1b62143c33580e7135a579a9a9c36d26a55596578853715cd4c8e25a84a6a4bb0a74316853319de140c67c8537196634024c9d5651b291526ad18d9c853b140c316829d0a92264c29996d5268a1adc708d6d919dd264e7088993060e18c431a832f065a49dca9595429c23264c31886351c220cb25f5cbeb15e60d7c6da4e11860e5514c4e8f150a0615a4aa3862d313208b433e92f33151264e31886350a0618b44c985691c2212f4119934108061a0c1c8832d26465d7225ed5450c6216342ca8635065a08b425e4e118a0615a42a486310c6a2f0c35b98990659264eaa386310c6a264c708837f13f649741c78dab065e62ccadd525d8a0e3844905899306fe07d46e18a8f053a16342ca8de5058209745838d232c0e0ada708c9930a920a742c6859517860df45798e111bca0b045af82b3056e4994b038dc304ba348a708c54914d226c4aa386350c5a0e441c78273268a36ac1918d011ed61254aab49938a9218c431a85030a0e18b47088bc3063e49740f6899305a2084419649938a92165490c8c191c0e551cad58992a4bb18d4318925c9c23381c2ca92190c6218d49058e1124bb5d741964e11a4162dc4c1089fa97d733bc0f08af29327384c1a38d90931f50ac56a454b861a52ea2a4c29d0a062facc5585490a6655142a5898f132619f44b48ccf0b823844a95810b060e62b470c8df30cce167c31694dd0bc6178411180eb067a12843aa84d92c8e4f6c0a387ff1b4e4d0c1c996bf03b6575a708cdf30a6618d431692071aba554c5d4830d1b7d264e2a498ab0c6a264a4c7c549315618d44c7867d13276264464498f853a1524aa298ab2a8e2fac31a8503119204d4708822d258e15b4146807508020e3495b8e2b0ed2021406984750dd2) (ReplayFast.packedGroup 6 0xfdc70c8e1d0cd637b2c67c1552c3d63260038d57317b13c427798bd1c311c2e28185050352068c0d383d91a7236147058d6b1c2a022c08398c91bf60d1c0b187090e161bf437485212c1a3864b008e16b1930e4c70f556d8a0655b2c61c10b256d565e2819596b17713bc0c78a14a74718b494048438a0619f470c8ded029662ec70b83eb01d213c442288432656290c9d192b9260562f624a8e1ab17762742008488b16b140c333866b1c3a180c2b457bb892a13c470c56d9a416001c6ab97bb1a2e5b64c5a8d84b17310f4b5057bb831a5eeac5ac1772f7763246fd56758c5a1282ae8c04b2f75562e28185052ce9550656080a7185552ee00384951aad518624a8e1883c7098c12f8db72a86376a003d4bb000e5504ac595d11a2e36840c58e1b2d1262d46ed80e71bda51840a181ad1ad6040c0f1811eaa83382cae88d1728c262d46ed8ded028618c431a832f249e55040d2874f1b0a34e437180dd052e5792ae8d4bb000e05ec6c2818731a94b1eae892c6b16b52ec00398b51a2e061c0c98da1071e37eac5ad8bd2976001c6d0958b031260dc6fd54bb9bda045c111821f1bb662dc6db4007800e5512a30cded0a0e0c1c186830b1b6e37ec164c27b03e9078e0228e171bda050c01985030a0a1bd497683db07be630a003d8cf1c2e37b40a18117006618d4281862d009a62e4a3087550dea52ec0038d3900861b2c38d82c91b6e0c8c186960502363614080801303c6079c3b08d1704ba376c4f9833f316a62ea3b0c5070a0a00e43b042c9b19e385ca5d8033317237b40a180071a72010c365931b28c21bd402681170b1a16542c385070a0a00f4c5b8ddb05920c1c08d8101001a04140168d85011e345c05482570606499470e860f1b960ad42ef829513bd0b2608b98b71bb6010c6f681430066141c93b955303ea372c70e82570591001ec678e172976518437a98b9009a37b40a180330a0e636c6ed80071b6e00f428d8d85020a046c183830b24ee554c0fa8dfb1b96387412b827b317e345c98d98d8800f518437a98db1bb6633c70b94bb317201346f6814300660c34b02811b1b0a001c009851b0d9600e438d8d1704ba078ac6dcded022e62dc6db960503563612a5dc0eb01d2376cc5e8da0a8c3633c70b871f297603ac06f94611bb634e46e598d184560aa496354bb8066633c70b98b91bda050c97680471b96001c6f694bb24ee36dc186882ab1730f6c1ef98b8a9770c1ca5d58cfb19e36140828ded31a20c1cc6994bab1a3633c6c281051bda050cc68811b0dee1d5cc69833ab1b3022407180a8b1a3633c6c28ded31a6050c08b80330a06141c282830d061636dc6fd98b703e6554c0fa827b1bb6020470e82571a2e038cad798d10db5635e13189b6b19f633cc6acda12a8318c431a9540b19f633c06d81af1a71634e2818213044e088c70e8ddb0c0e10042b658cf9bda050c0dd8ded0e2a63346db98d3060e633ac69cded022e62dc6ed8223028600cc28185070a0a554c0f98e1d0102634685a98c2b19f37b408b98cd1b6e62dc6ed82230e2a1d4c0a1833ab19b1c543a9963d828658f2c65c50706060df4aa958c98d3e387ac63c225216962be37894a4a8c3385c28380eb01be03946ed8d391a2e62b4a2f98af1bf636dc12b9460b18b4bb437f95c6b1870f4c70a58c181d206f2c5fc04704361b2ac5ec3951c3d62ee29b8e1cb173554470a58b78c6a18b41398321290162d633385032b7e387ac59c27b2c0d62be046951eb15b023405d58ab846618142b641fb843207eac4cc6450c862b72c49cdf71b860c24703588f8b1a165415b989eb113036c0738d328ef316342c387793112627c3065889b0aa161c9a392e530d708b4c47585585b21aecae8839eb03f18c431698990d0156ae29b853514bd4aa62f192a930f1383e318862d0d021a0c0aa92969b3f383c6cf4deb8c62140c3168deb0d014bf6ad5804f0b1a165497e95ab8c6a56aabddc03b0a0e141404a810d00595e1e2cf85a519d10c4e0bc817306255ce6adb8bc316e20da44fd55b7ab6e0dbc1b08c18ab6f29a41b18a0ea65f4cbc60c981f178537a66f48d9b031256dc79c8d52adb33ce40339660adab0a744e656cb998e14d466a55d7abae3882ae6d5cd1b4551aea3583ef07da38aaa35d46b1c7559a61f183e11c75553e282954eabaf38cc28a8dceab9b365c28a8daaab771694320966927b556ae0b896caab47390c70f85091b89264e4c98daaa64f33a49938bbcaae30a7457989cd06d22a8214ec29d18320dc4507429d86ce0d94534414f853a053c35c95710c6218d493f839f065a5744c4f55718b1a161c93f860caadf50acbc394eaaacb100caa44baf975e552e0c381751a915526119984aaa87141caee55339a2e108c70b54d38b26161c28295ad089a0efa997d32f06da0d9c5b854cda9a60efaa01cd151bf61084700525da6be2222918cd0b1b3209746ca5221845a08426e4d42b0eee1ff490d4beb9b2a366c1848d9c975f48c46a5451d8806612a21cc07b00f2612a0a7d547053a18c431a851d24fe10e41c9832f065a053c5d74439853a49fc21c8dc90b2a18d42c3862d063e48641418bc317d63062709cdb51bb2097468a44398a3a3724aa38439053a18c42ca86350b0e140c283862d065e0cb40a78baf07260c7c141952b2b4e2a3c4fd83711c0e))))) (q (q (q (ReplayFast.packedGroup 6 0x150c6d280df00861414248849d0882369c3cd8d4b077e499c0a28dab006605f403d8d9d0186095c13d82771b32494c9dc932c983b35e46858baf030612746d4442f8666001c2179305093a3072610ce43312a38da60ec007018a00fc31886350a0a18b4610939100da3072610c0c5007e0134ae14c1da5e20efa384c58d0b0e183c1ca860a803300fc282807f00fa01a403b815700320efa217c0070a0649e400383330b2610bc6c38d6b0882135a217c333000e1c2407a80a10b2a18d4281930509b21104061920b034e0d6c0a78db70cba10bc5ec8c1d18ee31bc63883690b566202217c65d085e309c2818c872606203440787830d8e10a427a846d095a12e46468d770d763242217c503085e308460f8bc50b9216946d0442f8b56372c3ff87f70f0647fc9e5842e9b97513c9ed8bda9b6f140c6318c65183631ac5eb85a70b92196c6d0c64106d2544200cd7d90c5a0ef42528153003204a26c2c62d09491c2628192790a8614146c28d8b1b420efc1fe83fb0e1238040be81851ab6127471747098e1238ca6d0c5431b1618c431684411c5e06140bf8e011ab612643848e3307fa36dc6d047099c56372c2998e210c6216342c3862d034e0e4c1c786851ade18443844dcb8cd637c26c2c50324f2150c02180df08ae361c6b584411c4a06140bf8dfd1ab2126471184eb077a36143338da11c4e19ac6f74da18b1a161c28185692a920e4c3084d859c460fac20c85031b0a389c6f7814b09921e7c3ca847d0bba15b4109823125da00d46dc4d858c6218b4299868515a135ae07a8505077e030c05e807f07fa0fec0118e271ad612740948e25030a0df46fe4d6b9ab205f40828dfd034e0e4c71e8def2c5635b22a1c50507f2150a6abc6410b4a60024a9c505011e11049f69632822301340888760908714141fc954f077e36a421d895286670ccc003850510860fe4aa783bf0876068c69ccd4b1b52254e0ca8d0a9087068c1998043000e164c2c385030a0a352c6d280df10860fec248958f035a0efc6d4925b1b46359c20c844d013a065c22b81390206367405d8d9912a61e4c23c85dd277236b468bc67d0ad1254e01985070de61b3c08f8213043a0c1c0f98d9490870ccc31684d309491e6e282862d07fa5332199c007007e18c42c385050c5a1264086849d0666068c6d38da91b4a1e6c95b8f39013a342c1df842307fa0fc46d58da308ae366c342866b18491e6e6d28da7009a01446b393391b451c26256925e8667127424c85030a0a0fe41df843b24f2106402185070346369c6858da91b46021c06c819907c236746cd814b0e1201f403b814d024e07cc2448d671b2a2604256833330961e7cb1f8daa8e13068c6cd814b07c200c492881ad0636359c6ca84ad043e0ccc367879f0db61314b0186670cd63664b468daa8cff527c05443d98b2653da0f1c4ad266d001e0038d570a06141433f895309a636140f18da10352069c1ec8d391ad63854045810702c2382c38441e3800e355c3cd8d6b2a56372c33f81e31a2e192ca1b814f0aca210a68bc6310c6a140c0d8864b286e0cb4c55988e8f37372c70c814912a6134c6c2867f0f36554470a84ad1466523c27880850112385cad08d168f37372c0f1879b08024e8a3cdc3db1b9638644a984d31b0a140c2828e1709e21e6c6f6c3d90809372ea5d89538cfe078c0038d570b26140c70d84d72ba234e4021870b1b42036c4a984ed1c32387cac781ad0cfa38546b58e1d1bda04ec1f182271c1e3ce402788530a2a372a707cd1700624bba6fdc6092935254e0038d570b26135c33f803b0a0e14144238bb08e17164cb2b467f8b2619fc70d84d70e16595c6d0470b800e355c0c78d172a8e3ce233fc70b03c6001c6ab86310c5a134c6c2867f092a37ec6d081751a2e10f407c89530d0537ee24a86310c5a03f481c93fd09c6254e92186848cff134c6c2870b03c6001c6ab803b0c62140c316801f0046568468b8175030236846fd80fd0726383c33f8681217e15b2385c0071aae140c2828e170e1636844a984d31b0a069c0d48d6b07b234e40838e152c1a1b9c705c6fd0a4251826edc6310c5a36de1c9868292a7001c6ab870b1b42054c70b85930b0e18b470d84d7088e128408695d124a23c7cac78d390c9e54cc70a8457183a137c613470b800e355c2c985870e16386c26b8447031e043478f8d168e17078c2698d8502ee37ec38581751a2e385c0748667000e355c01d85070a0a52ec70c814907d64e8c6f6879b1ad60134085952b005a0c6c04684c91b6e567c69c879f043e010c976479b8292041c4a984c30f36558a4a9c5030a0a12b4b1a8e1490bf57e4abe470b9c2e001cbdd8d5683c7001c6ab870b1b42254c56898b512a62b443858da1029e387c0f18ded31a6217c26996d91b0a1af40ba85dd0c12345c6ed843d2b42588470580851a7262f614b873a90bf2b440038d571c3613b4c678e1883c7001c6ab803b0b26140c283850514b2217c98188090d86632470b81e31762135a0f1ca5109b24f6c532920b09ce1a7cb5089c91bf6078c68b58b5b17a385a4a9c0071aae1c2c6d098d51c2a0124c6d8e1907c259d426c84e51bda62d40a485030cd6387c70e95bf1bb6088caf9803512ba56ec4a958b589e2387c70b98b51bd9636e01d859302aa133c03684952a4e135ac6ad5512b1e) (ReplayFast.packedGroup 6 0x36ac318862d1b361a143358a5882370ccc04a80af0c1236ac31a862d1a96210ca9183232a7902be1fc85432a9e0ccc6ca862d2462046c6a584a5108602ba08dd54f0b26574426b4095812a12646d38e1f012a3694025803f0a0e141408d80e51a160234016810b2a89046e19998d1012a365c02384991b4e36ac6d283ed1b2a088401a811b25da1e7c6cd849d2d2613ac6d4411b8932369c0a58d9a812b36ac6d283ed1a96046c68580e507b207f41998d9531a2365c0238dab044200d401f86cb0de20254a568d78812b63446cb804b0a0e141404a851b005a359c08094be87b3369408d8d0b01ca352c6d583ed066636541108035009600fc2c685950b0e36649dc860f24620a1444183d90a36359c09c932c87b3342c5d789c68237352c08d81fd8286366a08dc04b0a0a141c01f808d005a04040768d4b1b4a36ac1998d950aae03ac6cc98d11b2e0734ac8828d12e6146c6bc89872a46046c37786d303fa0f624c3c17f2c6636a24b9d8d12911155e6d583331b2a088401a8da507da155c36586f100961414283803f011a00b40808d4b2a46047a2abc04907b10cce6d5804b007e16342c985870a06141c28283331b4a0fb46cd82271c3636a470e8d4b316e1d8401981431b324ee4307844d01d603b4046802d0202387c6d385570cce385cade89872b5625ca70bc1972c0e09ec6ce455787f636946cc80eb277236ac1f6803f0a06385c26692790106368c11480492b9a155a70fcd9b1b5618c431684b50cd61a1470b4e1d9c3636a46cd8dab0666369431885930b0e141c31684991b4e1a143358e1728be09cc685844d1b3a06642118a1c9c3736ac6cd83330c6218b42488da70d0a19ac70b8e19893a62da70bc58d0b0e4ee43078a5e9c2b1104b1043338a0649e46d183e30a86342c01885071b360ccc12b954303ea49946cc83071b2e038c12f8d9d0636352c421814302421bc4c5f43339b36089c28192791b460f8c024850507f20efc20c85431a160ccc24c8d4b316e210c0a18d991a8b038c926471f803235146d640af8932352c28283bf0832342c70a86f50dba1c7c057800f298a366a70acd4b2d16366a707c31b2aa502c62a183f91b0a372c6858d9901c614141df84190932352c6cd8843028602c436d86f302420c1caa995229b97141c12b8303246135160d48d449b6f141c282804b011a00b431a81a503420452217d56d15a10cce1fc954f0c5a129428283bf2ba24bc2065c58d0b0e140c2b495490c2100660038333003210bc06547098b3a5c02217c0070b2610bc3848d6b893a595a3cac4e3077d1c2631a81a30c62069c062803f0c5a1c2498b93908e13140c93c862d0f2a18c43cd8709107633ce3428a56907738cc22b8e268f2b12443854727810e1cea217c0072a9e1c2a065c50324f214146d184571b4a0fe4aa78543077e342c20c964f0db61bcc06584991b4e342c06c8031008603143ca8dab1b0a623c6cc8d97042e30746cd40cb8b26352c1d38d67035a135a00cc333000e032c00c83d99b42368a00cc0070a0a00641fc8543077e10646d094a11a3100660038da1144e141400383d907fa0efc217872709c60062393c00707fa140c2b6883b0a0a0efc299859325e61c9ca8b94d309b235aa217c0c50b1a1654119822d1bba373415a829513a90f662c685870a0636847138a29144e14d429b8a2b145a1aec30540cb8666001c28183d9019610bc6798e331452289c29a8709145533ce28283f9077e1064a5085430086348c1f18dcb1a2203741128db7033e150c6838cf31a0a382e09c982a99e7150c683849919e6347a6dbc0dd0a8600fc6848e0b1a0e51d437386f30dfa36da705c22501ba0f8c02180c5009a4e2c080810b1a0a56f40a18d129b97150c1ca8d24885f0ff46e580d901ba10bc2a18d851a21372e28283fd077e10646e586db0dce593c21785431b0a3444066828d052a627c687442f8a0a0ff41df80c5085d372e28283fd077e106402180c52942372c217cd1d0882006441d8727046608b42178ddf052a373a6e5c5431b9637f63018d249b6f0e9c0838d050a4236da6e5c6f307fa140c2b682130462344c68680352d1630746828db78932347a217c50507fa0efc2c685951a3a110441d801913aa10bc3934d858a06361260ec3e12d2d032e28185051b4a0fe42a183bf1a161064018808701b202ac36d86d70dc6032c1468c1d313e365c14a8d991b0b181c9a04c1d808636ac1f187951b4e12646a58d9b0286089c367479580865a646cd43d986660f643ca80071b5212442828a27183a14cc1fe95ad1ad7355c5174cf3895a288a60ec5031452289c318862d1b5614dc3428a2c8f2b0ccc00387950e16124424e84410f36284422f8a250e1211b4515479586660f640d18007018a20ec01f938b0f2a18c43168635034e4e423cac4990216288c24e86e19c7212b46b9453b86ce1a6a1ecc3df0666001c1ec86e10a751d86282862d19e60efa370c4d90e1514ee06f80430a0614146bc86e10222359c5138a2910763ce43b08d4b020204e460e83fb077e10641d395bd0dea084c29d87951b5611e42ee856c983b13646c246e189b2037c22f85930b0e14142268d0b077e021c21180ab07f61b846d3877d09d611da1ecc4d907b110be11682b48667001c2c98333085e35e460e8d6b09ad368628192789ad7)) (q (ReplayFast.packedGroup 6 0x161c2268041017638e468f8123884662ea05dc019008203a400385050b0e007c2c9844d077e0fc41fe83db00fe1d84aaa81490176130c3cf879d0e2a048cc6081e3031e05e40c88d191a123454024925106362eaa0f1cd211c4a00c402492ed044e37d2091c01901d2001c28285870b2611341df83fd00da00fc7b581c4817700640a48041000e14142c3801f0b2611341df83f107fa0f6c040806d0ec2555401f850301763dac71f8e270a3628641e494bc8177161c2c9844d0c6218b405d82271a261a146fa818f0846565c50e40bb8b0e164c22681232aaa141c05d803103fa07cc68983070cd61e82091c0492abe389468c81232a56063c325885c8177052407485930d964c6c05d84d68247389468c818f0846565a05dd5d10246389468c80bb1a75048e25681ad1a0e35cc69480bb831e0cca020c0070a0a161c00f8593089a0efc1f883fd07b601b43b080192aaa00fc7178e2b1a3a38cc71081490062063c07080490082048c36884ad017635bc0d6938a8247089c6f840bb895a06c46b74041821a042c0f18d8a803f0064003803f0c5a150c02080d701d2039c08d8e2f1bbe012c04692b7017638040c886e1094a150c719804b007e023495b86310c5a048c00f8cf28dc31e6c119812325e50106316804109491ad635a8d8f02e6357a35ac1790316352205ace2f0316356a020c0b5000e150c00c93052ba2044479c8051003a10643fa80411a86025441d89148083014408886e128d6555435a881500821df43cb847d1c5638846b78545895a130a020c041103214dc2a2881700c52066020850312de20642a68062902b140c2a3853d12dd1ad602881110dc251acaaa86b50efa1e5c2648e2b1a7e388c22b84768d6b1634028804f00820444370946b2aaa161c28188410c1e371c03188151036206435a95d690830444370850728be60dc6d7885f00c6064401a8db48feb0144027850310a6213c42094692bae025429b85350fe91eb63d6817902ee381269bc04d31851eb66c781911b05007e0118543007e16342ca85870a0e183c00f80bb28be547c1de87ac803f008c00f858d0b0e183ca8f80f705ba020a42fce391b82217c6b940b5800e18c41fe80b500fa3c54c2586bb262524663229362816b001c2819279003224640a48505000e0ff41df84190f36150caaa80b51c4238941f58d3700d6084c11682311e7237346dc8d87008e00d40bc932a816b2464282800707fa0efc20c879b0032150caaa80b51a8a34dc6c581111e7235bc25689389a8b0f84024814900d6084c11882331e7235fc6bd80352be502d648c83e1009200640a48505000e0ff41df84190f36150caaa80b502f205dc7178e051c1e370401a8d370426549269bc503309615b433385dd0fe902d60ac83e1009200640a48505000e0ff41df84190a8600fc28185071b2a3514c25856d0cce177469b804d021602d49794d45842608c46a28dbc9b2b0f8400c81490a0a001c1fe83bf083236542ee933f08f936561f081490a0615a433384c90f3a52da48cc0070f3600642a195550b2624646b5cf3909ad351601a932a923338ac02580511a7e388c22b89189a6f1fd46c58e2103c7078c6b742cf8a0636fc12e8df3059e0d042ee86670ad134ceb4182c4975707f46918d1f1a4234340a484ed04421b424c3c0e701c23442441c6e126561b2c98d80ab1087347c2768d208e3f59a471183ef1c4d1b860a4813b1ae11ad62ef8d3308ae37722abc049008e373228dce330846348a1ecc6e11c490cce211964e86430524163c1471be507f601a80311a19069698f95e4823703a4aea40b188ae52f2056c033006a353204ace3b2bc6389a00cc095015a0062057c537194d02b60d29544803302b404a871f0032001c057870b0922553c69f8d271a8618c42c686350b0e18b41c983951a6e0c843078d350d0a0c2c5d540af8b2635aa056c0070e3e02b41fe80ed0c6216342ca8635056e627c19640ad8e3e001c1fe8505077e025401f85930b0e02b405780b1092236dc22640b1800e1c7c04a80ad015e0ff428283bf0c5a138c25240af81de012c1fe80ed0a0a0efc2c985950b0e054c24e92f3089a581c1188393050502b604a871f000e0ff431886350a06180c2b6822d034a0cc204ac71f0032001c3168d2d012a0ff405780ed015a553c05884a481db140cc5540ad800e1c7c00c8d2d015e352c6cd81431b4a00cc282809507fa0efc20c85330a0618b46cc80eb044603b4c25856d0cce19f435a85dd1b4e1e6c25283eb1a16372c26c811b1b2a554c18381fd1b2e011c365931b0de202b4006811e83fb366c6cc8223313e0a34163411b8b2a18d42c3862d03b60c341918285151a355c54340ed9b3636946a581430a0a0ff41df804b007e164c2c38507045a08c46cb8d952a4603b46d38491089a02340168101023e5aac37b40ed808e36640758d4b006612d41f5879b1b964c42057c505012a0ff41df804b007e164c2c38507093212746d380af1b4a11341f580ed011a00b4080810b024604946b392f32aa604fc109822d046636546cb8d99006a03aca5f40af8a0a025424e8da92ba235e424c8da707fa0efc20c85030a86180c93c8d851a1615b46d18d9b1b32372c0c1821300920f840a58d44812b025408d85431a16553c6d495d11af2060c24c8da70a0649e405798d12b9a) (q (ReplayFast.packedGroup 6 0x37c228dc007001e0f6419880190282141ca2f84992b4e0484261c6f12c450f66003800f0932141ca2f80ad01ee150c198849107f6006401f8d5f1ab613bc0749545009a0544aa880831ab2354c109804907be051c9954331800e003c2488499003254d400f98370662357c0c88d548663001c00784910032062c0c48e04803f001c007849109321ad400c400f800e003c282801f07fa1e52190c99901550b3e0d68d06812b05d4b16404182e6131200fc007001e553ca3580190a0a0c84020801f059e38ec7198d232b2a03a424e84411ac20efc01983f11c4e012436886cb012a1bc408894a51b210b3e003800f0082007c00c83212a9e51ac282849d059e37cc6f88d131aa613c4074844100660efc1f88def00921b4436584ad0de235a4a5281111b010b3e003800f2a9e12741678041003e18c4316868500320c84a3583d900860cc426184f11a3a385469e43d9801e001c24e954f0032146c7158d5d1a3e03a44a983d90d9662bcaed451b801e001c24e954f003206d43358ad109e2563468e844112a65884ac495db0236131608295bc859f18c431686850b1a161c2818033015a3574c5b866b0c1e0b3a198c007001e010400f86310c5a1a1402183310987347c70a8d3e87b3003c00c80070d96018c37887972d26357468f94a512a63632020c041044a089c1108dd71c3236ca020cdf70446087c6f28e191b85007e00f801901c2001c007954f28d601041ec849d2c2235821ecc019000e061c24e8d608083003c00c800700820f640c3849d1aa50f6600f86310c5a1a14ab94041803e18c43168685000e003c0208331093a3572020c01f003218c43168685030e55ca00fc0190642001c007954f28d6140caca801f2b1a01046f983d924f2388a1ecc2270032061c07080310a0e012485a86cb0db61bc4a5481212d1600341838dbf2caa02a2020c019000e003caa79595003e5634190946b09e237c411384d30032061c003800f2a9e038428195db008207f693c8e2080830414b1d401f800e1274007c019003e07f44218041001e00640fe81b7037218b400384a50a0600c40c781751c7238fc6fa8d8f07de19ac11395d11a82010c03192ed0f2e1d542628343060e49e4a9583d883fb003c31684a5003207f401880e1031e05d471c8d8f029257446a08df50086010471f83ef0cd6089c98740418032003c0c7862d000e01041fc84a502ea363cae88d41010e06347028df501c214141df84191b0a146c7078de31ba64a846e0829504ba1cf4b0141fd801e18b4003804107f2129400f80190a06347c690814902f206446848d152ba2340c689804301b6130c6c28e0f03fa4a8436f8667261e0f8493c8d188dbf140c6fe85688987344c68f86310c5a348c34283318cd62b42167c9892b5625d20f1c5030986612a059c4813139003e059862d000e01041fc84a50a0a0efc00f8019007e18c431a81e3059e551c19893a30f36038400786df0456020c0a6832e8dbf37943a18de28663140c07f84811bca378c276952e801f001c28192790032007c0208505000e0fe41df80b303c600fc9d1879b00621b7c0a4871f0aae0cc436786db03c6006405981490a0a001c02083f9077e106400f850327461e6c93c800e8dbf141c1098daf1b8e07ccaa2804d01fe5f62007c0310156593c0078d431a6257ec69d433183c6006405981490a0a001c02083f9077e106431684a5003e00fc283804b01e64e8c3cd80e10dbe084c6d797d903e50b3e0f1801901660524282800700820fe41df84190c5a129400f803f0c62140c07386d7059e49e438f83310aae1b7c342879a8dbf574401886cf0d821b6c0558085001a022469b94b11ac90cc60f18503000e010416792790e3e18b41fc84a52ba21b5c00c80e70166052428283bf0832007c9d1879b06620124426885110ba14dc713433180624934367825704ba1b6c932962d1af50b3e003804107f2078c36b801901ce02cc0a48505077e106400f82cf0dc24e8c3cd83310dbd1e6e6918d210e8713b4ab946e18a06012402192791a751b7e01886cf249a1b6c12b825d2c9e499469746d7844a0cce1118df68663001c2818330859f006400f80410a0a001c1fc83bf0166078c16780312b260af46e380e7029210641998d431a820fbc276932a866700c4281964f0db61b3c198d2790e3d0b3e2ca858d057a0ad46908d031a1e13b414a89d883c7001c020851b2b5102ce282800700820fe41df84190c5a129400f80190b1a165468f80e106661b6c36f87530e86078c6c28de1059e34fc059804f270e209c14a8dd0859f010400383f903c618b42528505077e106400f8d1f0032038419986df0e861b6c3a9804b0167010400383f91b0a378428d8dd1042e006400f8d1f0c5a129401f86310c6a141c1908331059e54ac085814d0606383c059451b87f2140cc35822d098726042b641e38c5a001c02083f9094a14141df8419003e347c00c80e106664c6c05d80311c76078c38f8dd1064262fa199c0ab2c9e022469f95d11b19078e020801f1a3e02ec38f8e3b1c46012400c80e10062141400383f9077e106431684a5007e013c1998d3f01e65744c688d8d1bc2022411280ab11061b6ca9581e32fb10cce07080310a06141cb2786db0dae1b8c0f18211051a60e20f1c213064242d205dcda1000d010600f80190b26) (ReplayFast.packedGroup 6 0x8746f140b5800e003c02c80190de25294059849109321d8420c80b5074e02ec2a18121022235bc2778d72824302cc003800f092200646c584ef1b1d02ee1678d088167006402c81410066017c003800f092212643b084190166150c4c39535024202ec0de87130e2a02d468898c71a3106f600c8007001e126424880b30a8654d402f898700b205040e241218032001c0078499092202cc2a1953500be261c02c8141037a588c00c8007001e1264248953500be261c02c81410ec2106437880b50242344c183830d2aa634320dec019000e003c24c84910166150ca9a805f130e01640a087610832348cb1180b5a6361bc419040b380be001c007849109321d842c98587089a02b405980b51c66379419981bc816b017c0fe80b507b3089c1128dd683fb001c28183ed07c607f205ac0b5015a0164b088018816b02cc0568587000e003c24884990ec2164c226801900b20504019805f0832007c05a818b02220fb46f195811ae6089423e8045261506f602c8007001e124400c8e3f037a062c02483df003201640a080411c1636440888d74837b003cac78e26816702b42c38007001e124424c87610b26113400c8059028200cc1fd8503037a15a4c4e856d0cfa607c109823124f2155c05983d9003e062cb308df51b82374c7128257061a0f7c98843d9803201640a081c52c221c4c1ef86f107b102ce02c8df11b7a633405941bd815a006402c81410066017c003800f09220fec24c858d0b0e140c2ee86110cfa59fc2b78213045a49e42ab81bd0de61b3c1ec83df016a37c4b458dbc87b30164003800f092200647128db91bde062cb4541bd815a006402c8141000e003c24884990ec2106438a8793016611f41ef8e2503160712059c0ad003201640a08007001e124424c80b5038902b602f801901d2039c6ef4059800e140c93c8019000e003c24c858709221d842c98d59015a113402c801f0222351c09d841900be35440738d5b07be357c27780b308fa1df438c81c280b3001c007849109321d8420c801900be35440738d59015a356c1ef8d5f09de02cc23e877d0e320162059c05f000e003c24c8d510a0617742ef8d631a2e3582056c007001e12640568d61000e003c24c84910ec202cc1fd8d63023b180c24440b1a4e6593a056c007001e12646a9805f000e003c24c8d51044a150c682803100321244a9a80e70ec210640a390b50db6593c04a8d27035e352202fc11d035e001c00783fb0b0e124424c87610b26017c2268d85023a6344c5b8daf0a0649e42ab81bd01fe02b400c8141000e003c1fd8587092212643b0859300be11346c28e431a4a364c71480e10161047600c81bd00be001c007849109321d8420c958f08ee04746818d2b06630384a529441012904760038587001e124424c87610b26017c226833107f6361400c86e1037a050407f8419007e036c1ec804d02a24e2c041810104260474ade86f50dba593c69183e31a3111de0de8007001e0fec2c3849109321d842c9805f089a361400c958f035a0f646818d431a7634a41f194af044e34d21ecc1bd000e003c1fd8587092212643b0859300be113407f833108320f64b2786db0de612241d386091aed0f66a258d06837b161c003800f092212643b0859300be113407f83fb1ac602b6304848880bf001c0078491093200642a1805f015a357c2778d5a815b017c1ec9837000e150c0078491003202b40de84ef1a82363ca52958f0dde14e4371960c837b00640038543015a046c0a0805f07b260dc283945f001e12441fd8dbd1a7a362c0218e372b1e03b429c8e33044202c61f18040815b00640a0805f07b260dc07b80070a860cc4007849107f6126401f863500960234c6892b7020204540a895510106155c29c8213046602b4ade83df07c638ca056c01902820cc4003804b007e023495b8101023a1bdc3ab850728be150c07486b51b7a0c346f8405f87b260dc07b850728be001c2a1800f09320fec00c803f0c6a017c074811b1ab636f46c5804b011a6344a5292b71b9e37c437b8115061a05440418233092e38ca02fc3d9306e001c2a18331001e124424c8761083200640588d5b1a9202b469384c30dda1b8c3be8711037a017c23b8da108ae3562261c007001e1264281960d24f23562056c50728be001c0078499016235342a18d5b015a0cc41fd801931a2353c6a98047042a051caa88d5907be5bf2058c0070662006401f80b10096023495b81012bd102c61ec98370a0e517c00385430662006405886df0986146c6b2850728be001c007849901ee00fc1fd83d9306e559c2a18d8b0c6a18b4191850302a255440418233045635f46c38d9108ae572228dc1052bd1130e00c8141000e003c1fd8d351a5634f4697821f2aa234ec02483df008102c600c8141009a014428d84c3000e003c24884990ec2106400c8d6d1a520f7c05846df8032130e0a084c3074d146e00c811b000e003c2488e2f2bd635ba1ecc01907b20504003800f0932141ca2f80ad06621244ad381210dea1bdc3ab851b0d6a1b7c2778dc11bea087cac78e2500920f7c97646df80320f640a0850728be001c00784992b4e0cc409086f70eae150c6f895f71b791b461f192ec8d6b001c2a186b50031146e003800f07b20cc400c81410a0e517c24c95a702421bdc3ab85430a361ad602d80e90676)))) (q (q (ReplayFast.packedGroup 6 0x1904b619376907720ec6e488c3180222ea41dc971180224ea410c1f926e51fd6320939c8f2b0dbc41047618ec221ea3bfc0a710c518e690d937506ce22b224bc51b0c721fd43bf8655092e1e542998743121620ec40ccef511e91e5631c84970fea1dfc31e851b0caa00ec01f8ff911fe14dc981880b10761e94485866d0c9a4c8a24bc743092d19be022939e892f1fd43bf8497108214dc29987a10a6e14cc28d93f50fee47fc77a8794892f210428d877f0caa1fd431c849710323bd443b8743125a136c337933b0ca2213e0f088b2892f01bc039807526be15cc2458843092e1af2421c039007e3c1c8ef842123d9206641d87431032221a420c7f50efe245c42189592e42146c3a1895f0caa2102421c51b0e86257c32a853710833bd441dc63d007600fc40588090f4a1b0c33693db096a13642514827a412206e9138ef49033203440593430f4a18f401d803f285619b425a84a70ca21934465477f8c72241428d8a470efe118c493477f8a3618e43fa8a470e861dfc9af88851346241426d93db10021b1c3ff87310f06169c9a48651118a07841b6885b2426029cc17477f920a01bc01e803f00e601d43bf857309161af423692ad23d9205e0f08ebc8feb25dc3fa89548cdf195401d803f0c764fd433787fc8feb1fd431c88fd102e1d0c4bd48178c764fd43fe87a5260224ea3fac53312ee205c4b8853d0fe9205e4aa89770c7223f440b97c912f5205e9fa87f723fe146c98187f59ff225b23d0cff913151e6e27184488f2f173ca8847959ff2246a3c9c06f007200fc03a84e3082257c4224463980ea01c401d803f09c6133c251451b807600f403980750f2626ac3ca899b0f421e5c487897f0ae618f43fa88151362146c32888d10d7a3fc488d830f061a51fc9bb451b935620544bf863d00e601d42b9899b135626c43d0803b007a1af47f8911b0f361364bd687fd0f4a146c31c4815807600fc32684e909511e5e3a187968feb1e4c4d586571ff2264231cc8d10ca200ec01f86388f4301c4037807300ea151c4c147978f2a1e4c4d589b10c76266c3cb97ad0ffe1ed42d0897f2e0624ca3cbc4db12cd1e562eb814f0f2a1e5c487479b807600fc254479789c62ba492447958e861e544d84743807600fc32687428f2b49743c989ab12ce4fd43ff878312664bd44344793807600fc32484a912ce136427284e3136221a448785ab0f264974053964312fe190434d87ff0f0649144994793807e00ec32484a909ca26c426c84a7096a259c038806f00e601d44cd8933308a19044c1477589fa4c823b0d35f12e11d0e27284a88e7b3eb4754817b20611c7e2cf86988e333ebcb9690328e2f16ec14246898d12437237bc25707091bce7338fa502ea3e42376c1471f9919fe04380d90cfe60e2372c49f25c91b8611d93848dbf13f4962872b27091b76107832a8d6b50ac1af935a8cdf1e9431cd3c7094d150e32890a68a730b44b7c451b861a19ba28ac2f530c5125e1c084968987194417a9752892f090c2dc95b4876b013c02585970b1e0aea0f2c50903ca0ed223bc0f12ebd0fc611683f70a4615b2199cd3303850c861f89498859f00c4021957e8593177c1f693a683ff01e403e955b245507f606f9646837b08ac1954121827655d208fd31d0375046e24d8636817727fc5018a010c92282c25c811b0176282408f84268237280c50786491416280425c811a823f18e43248a0b141e280432e8a0309723bd440587a50cda14cc3cc862f0c5617549fb411bb0a2281205dca0f0c72196c3248a0b1dea202c3d2866d0a6e281205ac30d1fb502ce00383ad0c5a12a2056c007075a59d202ed5cf000d0066aa2801901c2036c0d88d028033017408d81b100ba00644b9811a80bf1d4419d405d8a0e0064a2f80db000e18c4316805900be350c69785092b1634ec02e8d3f0d0a34d4056866b18fa0f2465240ad9a7e350c31885030c5a1a1469a866b19bd0176aa283ff000e036c02f958b1a760e9400c80591a86141ca2f8d2f0a1200e402e80d7009a0544041822b1a6214540568775076d02b60e6805b03fd017e02f862d2d12001c1d6804b1e7212a202fc08d0b26568426b40598802361200fc3a50795006607380e93112261c6ef808d003256846f14019930e622402584d9001f001c1d685930c5a35ac2544007800e006402f800f130e150c056400f803201640a08007001e124424c80bb003e54d40dd401f8166006402c814100be001c00783fb0a86047c0a88111003e02d43a8812109de377c2678df10cce088c0de83428243001c00780590032150c08f81110242529437a801f016a1b9424880b307f6554429c804902a201340a08033007e38bc1ef960d25da350410998a4823f001c2a180b3003201640a0803300be003c248811f0dea07f47178de31ae60114ac7853907be4bb41118df483fb001c2a1811f0dee1d5c059801900b2050402f84ef1bbe37c4111833b037b0c1c283830b061a38041648dbc823f02cc02c8019023e062c27783a71add047e059801900b20504019805f000e003c2488e2f1bc635cc0228103023e563c183853907be63142838213043a07cc6e040bb8166006402c81410066017c003800f0922126428387130e2e1bc405a9535003e062c2a181111c5e35cc0228103023e563c183853907be4bb410981f31b82) (q (ReplayFast.packedGroup 6 0xbc261854d0d721b7c01d803d06120c2c7df46df807600f487e830f1fa5130e017835d0a9a130c97b862f0dbe22b41ae87368dbf00bc1ae84c30f9e01c4037807300ea0d94416454d805e0d7400d854d0c2b130c465454d803600bc3e7829f860e5c8a017c01b053e00bc4bd441d85da5212017c01b053e1454465881d10261f3c11c85d10d1a00ec01c802f007a16a40f093850dbe1cbc3bb920d28560fa420e854d21e23efc75e838f21fa603c8408143044e5fda2a6c01b103a00ec01c802f007a1aec1c98391134643a48398fb51d62153419c80e1030e4bba20ec407007200f401f910721d63acc30485ff083a112c485429f8c2a204c2e887cf047214541bb8815117e23841c394eb05da1d7ca4287390caa196c14f8977104225b240ac68d102617443e782390a2a0ddc35c8039007a00fc2d48815104a20640f086df1d7a10748894819902608e42e88829115a2064b794825902608e42e888af11aa4e1440cc3870d5a1caa3e7c01b0f9e185401c803d0fa2221a3e7c01b1032221c2da87cf13461aec03247cf803600e401e88250f9e23a2412c65506ba204c00d948505da0df446548198702604c2d8835d1026174443786b906ee21c41c3823d05da1f8ca42875f0caa196c39c888526d221fa409c49700361d0c45340b5861202d23d0c6470d6e48ca3cac363051d1aceb8e844a851f0e1c40c411986ea0a0200dc01b051e1acc3fb91ff0232300447b411989c60462359c11909b2006c2cf807100de01cc03a97ad27b61a6431d864306ba25dc4ab88bf10964844a2788e0851f1acc3d0828f0ffe4fd43fa8976851f01bc03a801b0bba106424580390d6611b434887a10d7a3bf401f91d7083a00f488b8e350b86046426c87950b3e1a3424b87b50f8a17842f3850912ee227c14788c08f431acc00d85c3023213643ca8c0108da167c24b889526aa22ec32197ad0ffe1fdc3da875b0bce214416088d919ba21e23cac46d0b3e125c40688090f6a1b0c2f387f50d320af41ae96f9113e0b0443d46b38232136435988090d864f6c4aa46b3926e1974973801a8ae718ecbd687f704cb47fcbce411980361774348807100de01cc03a81190832122c35986bd0ae6210c3ca826529051e5626d846d23d51ace01d803f0d65046601d803f02321ace32484a88233046447c803b007e128c25a801b120a195447e980d11e909962a38956823301bc03a801b0bba00fc01c84890891006e08c82651186190c24b88a30ba2006c4ad86b327390ec6c29880c84cb04649aa8a5f0c76195424b88a30ba2006c4ad939d29d21fda08cc5151076006c24b8795111621b444f921b03c21ffc9a1920d28560ec424b886d1116486c3ff87310f060db440985ab007600e4017803d104a029c27092131cbe09942c08119044a10b444d846f274d1e5641d85150f4221ec437879526ee1fdc8ff8879272e21da3d0c5150f42006c2d5884f117e0db442f865d1275217e2e89510909f01c4037807300ea5c1c11c85d100361a34038806f00e601d49bb86950ffe4d0c42780a7083a4834416484fa6ee1ffc398801b047217443468695081216ac427826a907714542da801b0b5620ec42f87a110e60d149bf946c90e700e401e887306ba1f42439c7a110be174441d801b0b564f1432a865d0cb623644a2893d05fa140ca29485f9076006c24b888b0c8616d42d58039007a1f3c170937f111a0a141768237104a1384974483b8b6a006c2d58497007200f441d838711160d8c17694e505c21ffc3fb8801050a1e0c3ad86c7046e20941a7889b2f9e224241dc497007200f441d87cf111920ee42f84fd0b6a16ac3468039007a2204170937f050a4ddc11b87f72f02235a00dc497007200f400d85151076214c44788af10e622cc1c38882916723f42d28497111e00e401e96b111071f3c46a4881807200f43e7485f892e00e401e889f070e1f3c470485389c65eba420c5d519f520ee28a801b1202230c44089710b4a13f441d4819847a332a00dc51500351e4e01f988c8037006c420921b0fee47fc3c98819120921062d6849700e201bc0398075111623142e897072cb9006e00d87a18c82210200dc4970036228c3d085d10d671fdc4a091ff2561006e3488497003601cc35d80650b66223c32486b32a02235410887ca90a30e1ca13483b892e228c2e8868d007200fc66e85bb11ca08f41c3942706c662143af84d90f8a101c22747a1892e228c01e86b324362394c3688c28ec34a7cbd6471785b218e635d839e8a731944340451b8b86178a24bc4970a361d0c32485391292197431c880d0f6a1d844af883b110e090c9af89950b86167438b85330a6a1e8238bc039007a17842f1846d057a1c5c485483b901a4d0c24b9355119650ac2998ff9131614d465989948ec314e44bd4639892e146c98186ab1316170c9b589948a73125c324803f00764d5431c85390ec2167c41d84a909b21a4c420c643117d14e631c849726aa169441d937706ba483c29c931510e120ee28d87ff0fee1ed48ff9303107621042e18c0110f2090c9684841892e4dacbb188809077146c43f893d26be30044c246398a3620ec31c9303127a4e5c48d4639892e4d5440486c3243622fc2d6849726aa19049bb96f50c7120ee2d6849726aa146c9b58ff90a6620ec40688090d86486c46188bf0b86) (ReplayFast.packedGroup 6 0x6c94e440f8036103a45dc01b256d22ce00d9240805b006c01640838036020a130c8b304c245b4210915e84c3109413048b39d9a3b2420f8ec6915f085c111912884bf097c99648ad84be096c75b48abae560d0a453cee704ba441a451c6412619227e36492b92f8d226e00d83ff2529225609e812c8c5316a431444718b4211c2417c5ad105d0486083812083cb08840f248918092307234ac68b0d291ebe31e87ae911f190cbd8488d8b5224621e5c04907951f3e23287ce83fb010c0fe41e38802078a35ac23b0d6914ee2d6853a9117190c67246218ba218823a3c35f0e8d007e1ee801e88ef0aa423b4215842a592a444c5c3180d221e06c9838910b1944a7f431f8ca20c7a192c65106490b5616a82030561220e328950c9103194458a46298c7e18a243fc2432da5070631f81c090f718fc9b248798ca2481a43bc68b2e4921ce34696ee8e8f19143a348718c7a5362437c401299521b62d097148467006c2018233263121a611195f2800b1084b4886db01560014008806e90c7108404a485f86e20db44fd43498d86485417694e50af20d2242dc01b02e24c12429d26b0235213e75590d108424322425c149028e19c2421c04f009a0caa41dc2f528a520be11d836730ee4dd2191c651064520b60b996048fbb06bc978478f8f1e1f723bdc55f25b9185612f818131b10f2e1f18614834b036c0d240c98dd21dec0648011079520a61d283dd076d20961f2803701d2051c36548218cca18ac93c83d707ea128240ec32b28320cba40cd1bb1ec6115c8e148158c921292409c3ff1bf5025607080948fc7167432c84b929f11f4632c84b9271d06fe2e287b50f1a11940df47cf8812171422c479bab8a04c23c9c297052a44ca3a1cf4d1e860a4c7b144c5898a336c26e8a68898b136c2708a4a86230d7c11d82ed03c219142d487ff0ffa1fdc9a187310e921d6c906826730ae09ac1888315069e0fa4111817b02861312359c13f027a464230ac035288901c60ba8070825f04fc097454d88da11945ec4515849a0aca24bcf2d210a0a5484641198036020c119868080eb006c8fe868080e716cc2ea847f0aba182a038c03101c25ab2037c03708420f949de401b8a2a006a01fc7310ffe1a6201ecf2b0536420a01cc5a1052e0a6496f97810fa5006e2a686150e86006c24b807100de01cc03a88ab1362266c49985c70d16190c2cf89670912119c01c890f08124e743ff87b50bce0464477823d2582260a01cc743003626c42cf84971156171c01c803d007e112426c97ad0ffe1ed42f382bd058222242dd86b28eff190cbd641198036125c45582bd0582222401c803d02311b7e7a98295224d185630a877f06ea15341ae8743003601c4037807300ea1b7c4d8888910d208e44c181e10f26243cb5396b324251dfe00d897f0dbe153430a8743003623bc1c2823d05da1d0c00d89b10b4a19141ae8039007a16d41708869050a1dfc34d87ff0fee20043c1875b0d8e0d3c00d8853121e259cbe789328eff1d0c00d89b109b21384574890e8dbf006c24b88aa8c2b153400d8039007a1f44444803f10d225fc0f096b7311a243a2a6c01b11a1130e8a88ed104c643c205ac18702e63a1a032c59d24dd00ee322940c805f02d48bf830f1fa1006e3a185150036232c261802f092e01bc01c803d00e600ec1748065102601bc017849700e600ec174854d0036265466e88e90fc64a4440897088a9b006c3e7406586ba153201dc4c300ca00ec01e90f11f6a1854875830b21d1185601c803d1d6200ec7da801b07264d7483944c3803600bc4ca8813057a0b0444396f906ba0dd430a4065803600bc4ca881300ca0af43bf429f82f6411a032c01b00ca006c40984c3110e0a7c11e879a853f006c01789950986221c4bd859d053e00ec01f86df0fa6146c2848fe5061a462236fc29f1026174400d8cdd11d20e1c35683090dbd130e00d84c2853f00bc24b806f007200f4039829f057a0ba41c8854dadf615323e7c3870f373374474454d803600bc4ca88130ba200e401f895f12f615342ce87d30bce117c236890b0b76112a14fc01b005e2654409829f0eff0b0444396f906fa0d741ba88cb0c2b23a420e865d12910a7e00d829f12bd153600d802f132a47fc6008948853f006c01789951026174401c803f1292300440687b512f616742f3845f08da1e6c48542618846456a032c515119500be00d87cf005e145446584c3005e006c13080651346218c038803b007200f403a829f0726257c4a484b9099e3ef475c818720f90a7e017801b10c61f3c01d8039007a3efc75e80a7032a242c271911880cb00bc00d851511961f3c01c803d12f61aec0f080651d7a16cc3bf890a84c300bc00d82610a2a232c3e7803d053e25ec35d9358853f00bc00d851511961f3c14f84c383c225ea14fc01b005e09844d18071007a01d44af89490972133c8814261803600bc3e7835d0c2a006c14f402f805e1f3c40980390d72604c261826104ba3b9c1bb881503c215344704815902600e4456854d870e3bc2130c7cf005e1ae42619813102608e401c803d1d7a441c13083770a9a22b41c3910c8a9b00f488383771026174440a884b105e15341c386ad083a191c3299282902b00e401e8ebd00763efc0ca817b2232134c81d454d902620bcbc7885a898700e401e9394805f))) (q (ReplayFast.packedGroup 6 0x3c844a48adf06961d7c94887c31022185c3228a7712ae295256fc9d1141226e4bcc8a048f874d0c39c850b05ce276c3e18a4e92930d744f389fb246e273a43ac9491e4221d24a4c6a506fe0ddc1ae8a070d6e252458a8af70d6a2b7c5ea865d178d2bde5c08b61070e2bda56fc6b515be2f2258acbcb18960e1c5904adf83c21ad44468ebd17aa29b44fe8bcf030e599a43ac6a506fe21d44f44add82f605d47d344c987d6132256dc0f101052b66852919509e2463a56bc53329e12b3629a8c389387013c11680828d4b1adc32386a490d3051c43441d383a607d2456c8ad13852b0e5a3846516512ade236846314552ad65228a1508ca2892554c46515692a8e173835f2fb92a661318a938a120b9a543c07b01020ba2536c54d28662fe22a6c54d1792119c5e24a47a08e419c2ef90709387440412e8ede9313098c33f4953806e00d40188eb492931e8435b8647268a14cc55887a1140e2aac55385c31546119c5528c01101a1ed42f0859d05cd21d63d08a071386202490a898929d62aac43a880d26861adc3238663268a14cc173859d0c8a14344a986b70c8e4d14a0f84030f42281ca7582ed060e0d74c028a6d129254ac7f1830d230926263d08a4713122a42539c1b509e9291e4e1880d26861adc3239345131214cca158bca9387270c5038a470d6e191c5399709268a14ccab78c4494e7281c62c85a329d61d6c35b86470cc64eac6254a47948e29cc91e8bd494e7281c2e7970925462f3c32992f8948f48f45e249c38f42281c55597091561156628483e90ab126665498b6328562f6a44fc80f0d8e48ea43ec46d28b11f2e1b0841c85cf266444f8add0c8e198c3e58a9915be21f435b934505ce254c9d9835d06fe2a1c561865d083a29cc4a4813305ae26ae0d3839e92930cac36e822d0ad90b9e33193b30c8e4d144a4934d11fa1c5c1cf881d05ce04cc08c48fd838e072447e489f95be1f2c54c899913562b5c4e192cb10120d24543908703f22adc44f8ac293872b7c3e58a9913861a444cc887d070e29cc523838505ea2b0ca298acd30aa236426f8ad928124bc4bf18aa8948f266458a89990d22198c543989915b62ec431788c9065e49945234bb18f962a6456f89ab15ae172432d89c306d2266465994092a212b6e56f89ab15ae172432d853303ee291c19581f90fd64a6c40586aa948f1a44543989913322b7c4d58ad70b92270c3e58a9906d254ac9b68ac30d765024bdb49ab8d2226643e58a9915be21f44d5838714e6083c7fc9087065615842b1838502660b5c04181c9072d26ae4e187cb15320da44cc8adf135629cc147940913631924a8049ab93861f2c54c83690d2226641078ff9210e0cac0fb8a87070a54ac4cdd0ff22f60c347ea4999956e270c3e58a9913322b741b48adb0c762b7c56684df28a23bd24cccadb159a270c56f899b150e19441bf8a47158612e44cc499b959a2b7c32a87cb1532270c1b0863f083a29cc5038ad913622adc77a880b0f4a4c0456147cb93562b6c43e87cb0cc62ec23e5c7cb0fee47fc4cd47cb93862b744d58adb0f964994c368a8727f2137c566499b93362b7a5d8c37712a526ae4d5923d15b926ae56f89ab13352eae8438b49a4ca1eea58ad08724ca5c4a574c415082e00b2523c4dd148d2aa62e18c01101a202440787b50d861b1c2f3869909ee0af41ae9410869b08f41c3834c948f53ec55448f9882a23e24d8c5330a7a3fe456b47f989ee1fe434c49ab90121b0c31d816d2516480c975835d3051268e31b84a1075a001a4cdcac3272e2ada4ccd50325ee2aa456c8bdd15991eee17a83228e6b331c299923d0f422ffc56a823b05da0d7c2d481e1285622343d887bb0eb61cd41a7826b02f6292a4cac65925361e94a0e8517095619b21aac36b15410596182816506a9264631e87770a1a076c18f49538d6e254c1cc47b98f7210b24c5c2391691262635b83770c8e50bc3514987adca2032156c4e50559261603f93e8930708c4191497f83b60c8a4bdc5a108da60223b0c761180125de8ff8c0092eb17247cf497385da1dd24b8c93b073d25bebed84a492db0974abc412181c205d4090454b820a152a137c0f904de0244b2449338062038c9764545827e0f842a2434986c60d221dbc0e90ce219b442593dc802b171423389328013002400a80630ed60eda4b3ca0506ce294a4afd62f0842528a4adc10702c1256617a831e859308941644957870e51224aac3f32cf5254e35b864726de1a0c119839a92931adc330855b26dd25160a595fe928308a4b8d493d870253ea2afc2070abe4d2a49dc7bf118524de200848a807f16ac1b884e1007e484a499c4f32e7a1782496c1c9038e020a493c2c12dc100a6094802903dd1d36321874c9237167ca2a8c00921f190c4874429806200dc214490b806a00dc2d2890a923300c401b84090b42119421549178fe64ae49cb490f806a00cc1b197968d4b1394352442988da10a2485c6410a1d241609e88952b8a493a00dc01b1a6d240600d928e91ff006c97e4171803605c247ec01b252d23e600d973091ef006c5dc48f580365f62477c01b292d23a600d8bb082d3006c0b442fb80360bea472c01b23f9238600d8f6a91b3006ca9348d7803653ba46ac01b24ad0b5e00d82d691a3006c9c848cb80364e2a462c01b2679230e00d928c917f) (q (ReplayFast.packedGroup 6 0x232a756c5870b2a0a2273bd2f12f82135a735d7e318de5f8c2328c369cab161c2ca82869ca3394472a8ee503223c0a72ac18d031e46d2728cead2162066486e4e4d8b124fc26b6ce511ada393472e81991f5d3946728818d031206447394e51ade2062c0c78e669c9b065cb768eaa9adb3a84b768fa49887151c29e8c42976717745d94d599ab235b255bc5dd156a2adc2338a109c7b3ec4756817b20692ece5d9953e9c730fd41eb4dd19aba37448494e1f82f63a9a221c1552751091e1388443048d38762dd844c9c37061c0c58e549a1f065474e46ef9a1e1bba671c4fd09fe338a70cc59d15ff18f457f938e9c2f170c9f9424f85620adc02785970496093c57b4e15865e23bc1dd8db69c170c14016427d84fa5932700c5892e3937f66038ad09bf70fa41f191ce8a97370c6b08d910a9637da6f9c67d0bd137be0a081471f9534d669a92752949379e0a195bc9bc3167ca848ddc8ec71d8cb738ce09bbb190cc3c4dd98092011c0218f3c9b8f00cc01b80311cd536160f987c71b0935766ae8dc69a6301246984d6d9ada3e0409e8fa29ba3373486190cd218a4344753909f1ffa0e942128223027a4ef26e6c049008a405a6e5c5dd170a119cbf04d879b2e361a6e4c5dd0a0615a49dc4d95884a36526aec0e71ab9371e6ae80eb01c63a9a6d8c99324620b9a688c007050234446ec8de5153236c26dcc3f5099d36de31784a89b5f425c2ef90dc9afb00dc0748d7c9aab039c6aa4d379a6e35526acc1411ab1091e1d6800704fe09c412385989b43087411190749a6f03ac69b4d95ad2236540084d97844a08741118d8121f5004601b86cf0db61094b0d80112779365636d94b29b1b36348b083dd22cd36361f483e322b1361e6c08d7e9b0b141c31b4d81a4ee33926bfc21f044e43ba6bec3e5265535ee02183b9806a14241f483b8959b2b3461b4d77806656626b9c22712091bb643a86ec9aa33544568495f87ca257a6b6c143028204e47fb4d6b9bce18da56dc04b15b5359602780829abf041cb294d5d9aba03840748ec89abb3a7407290928bd717ac79580d91d39356e6ad8d5d01ca037c7244d5d9d4e03647984d5b81c203a406d8e509ab3051c09d8f829aab51dca398f489aa314f4bb34d4f9a9e45ac8b84d4f89e213b48b643cb9e2e3c741e58f1a8bd7038406d8e4c8bd3100c26745758bd615d42f44d4d89de45ba6a4c59f0c764aa26a3d3770c8251ea6a2c13d1f0d2c6e111814329720d0a162d40705892b0e2ee8b1b15862c7a69bc0dd1e61132627884c89a6b05040dd4d339a6613bc27891ee9a6747a427691e495c7151c29a8ae29a63010c78d4a9384ba2a4a697c0dd01c63922695d3c1095134a628386351a4f07c419146d180921b42482c3ef2b49209614982971e19122e07c848a8ee71bc441246f5a92654ec1ff84a683f7041c4824013802607ea020d34705b2127a005c141294a010437a800b0ee60eca68cc3f51a2f05442674d13806e4ef2687c6f92b8d343604483a512bd340e2c385930895007e22b960d2986007a055c0e50d821b3c37186db2c4e118c05543198ca20c6431b4cfb808e010c7944cf399e6450c10e90f899e7087c11190ec99cb337c6728225042e44aa672ccdf223a086c8a24cdf8432089c111912299a344b410b9146861f0c2c18790f29063208c418836710c91d46113972e8e37087cb4e874f0ea21be438d95c10259332e5b28b9d070e2bea60ec1392bfa571a3dbc6f3031a1eda603ca5f08da119c6124bcbaf2a1ad25e2c17d03023972379d2930de52ee60ba81731ced2ec609f9470969f2d3c5d88f05083e3bca5d8c421084647725a7d1d71dfa10948f54b219e9e115c8b448a7843e088c878400587ca0012261c4c3272a229a14fc29f1da12c561dd802c96271f5cb754b118b9e16ac1b3823b1f3e1a6430f88730ffd2c06c33802c95ef0eac0164af5a1be06647574adfa1be05fc7d9489f913e3bd2554c2e5073d29ee32885030cca429a535c7ff26860c44a1549998b5a3342263c13f095a131a480c04b120107be0e881ee92ef18bc2504949844e00cc0a190b490eb05140a4814b1f45206e22b960d29860f323e4d67d29a11f0e07c83f92c610476200811c8f43206cbe5473380fa5ea2396cf93205a061c74646b7814e3aec75b841f1d691a9626684cb24a25fba323d0c5084a3a9a0fbc6b70d4a0dfc3238663268a07dc32384e50f92161c396472f80fe04a44b7472d894212a426696148e5713943e4858909ad17963da94f08a6313c483341f78d4a1e8435b938929a2009c06083fd048e0c841bf81f7075a001c299837706ba281c32384e50f92135c2c2859b2cae05641cf82bd2682198429893130d0618dc0fc820f2c2a12d417588750f86252439685e5014e08e4b79872f0e561ccc3bb875b0f0a0d3c53693351331179617385e515360e1c57645e591121cd42f287d70fa61ddc2858645151e25dc541473588da2aa2396c7350fae1f543e98777242a1cb48ff8a6b15be29ec53a4adfade6483411d8b1094f729ec6008a6e94d72bd49ef8a6a8e6b14cc39a8b0715be2c0239ac5330e6a2bdc58947358a66222456f85e508da1cd257bca750d6a2d3a56fc5c329e22b0c2f2494986ba252456f94db069e1d7c3da8af713b253cc4f24af78d1e0e1c51889cd14aa1024c2947c386ba) (ReplayFast.packedGroup 6 0xec477a4f63822a09447b1835aa1d711342f98598a1d3001c212841f1a39032e2c685870196182a18ac75d0e920c543af4f7190161d244068315a6860784906982d06290f8e1f183e907ba3dc22fec5fd0b31439e04f8af6a1bf16b485350cd8b92173cb9b91f918e143265fe8a972ef62f62861c5cf2cb942c620183ff0c1d429e11d8430a13f427c84b80e31d55427e07380e11d9942661ff967aa10b100c1ff86129fc70fec7f15083800e0fa41ee8e2686631084198508184060caa480cc11177610745ab404b80962404308507ba52259c2171c2dd05c6020a83bc4df27f141d62d584db08c61fe27b4cf69211d41b62eb80d128251c9e14b87268e971d2c5a540f1839a4af2025c04b01e13d967b28f8d08ce30a281dd83715bd40d62cf96770e3d4096317832c861b0c348784f6588da3e327a2cf6505260a5c7a2501da28e402460e8fc6a0170f7c40d429f853e3f1a523c20706550f3e1d283dd079d1f6e0bd8a4681931f6c06486fe9fd30c1c0fa4fe7820e558a36cc6d924e11d2e66d8bfd174e1d2c6664fcb800e0eb4a488b1509053c767538f1d21253976477832e812f025c195400581ca00126a3c1791cb91bb60a086ec924f16946a344c982921322263c3e1098d04c609d813088a3168c49342af8b3e602a04bc097055d04e609c84509bf70fb46fd4d7f844635fa3e4c2310f913ebe12b97568627190c1894fab84865dda037c0e500dd0b2607582c89f4b1694a6e4f998b824f9a7c6cc7908ca31027c4ce9704ba40ea7c3c1052c553df6213853518053d4e83a825d1d3d3c4e0488f52846b07540e882349e130ffc6c0c0fd091125266c08d86819b1c4438a86e3019a3d647898f7d12923dba724ce49032a3c227b4cea304ba41da4adc08b12b53afe14a8ebe9ecf192434043e39ed20f8c7b34f539f9648aa795d26b268a270c4644eb78656270c9a24ea595aa0b045a64da1adfe1432665cda120e6087c84642af855e49623f2ceb70fc9195e32986550cae19649e18cb0988709ec91f807903e1213e6218fe88c8f29eca954197832e213a159c5850b160aca0cbcea50c8d0626524859f1f4106166658189030a3ebc0bb8f98830b3e1c0c28f888313332c0cb81891e55332e6658fa51f0e3f62665c197215e05cc82a4be9828e04ec8054b0da65e332c586838706be29ba586cbf117d22a54b5a8b0c9dbf197435592cf09653a067a98edf1f1939b6b478d6c95d32ba426b47e59cda063c7f347198e321f9472e8e81032a3e2272ec18302fe3972779d4752c4e3a0275ecebd1de63eaa80bc65d08393e5602781d7081d3af675e818703163bea705cfcb2db50bee17d838504a2382a185cf950615403607e83829ffb53842f34fed8b3a168c1734fa1949627645248a030f2a27ba185cfed1f42465c8da830b13cd3fee935832e82cb0594a9481289f2b3fb47ca91b49fdf48e49eb83569fd761a486f8f0502ea41ba7f4d59d188d3b3e84c818f1d9d3f965fe8361174d3ef614d8b049f3b037c0758f4e9f2b05f48364f85b0ca5d0a571cae305cd39d607180e522dd2ee69b08bb91f7a3e72697c21f0432439a2f5cd2f0bd539be73a817502e6399270fce1f1f2a3e148174e1f9c3e3e140ba8e6e9c3f387c7d54fe387fe1122752c423083e3a927edc0db01c2395a7ead44b1f8d3f461cd9837073d3efe86a8efd030e3faa0cbc1971f0e05fc8154adf9f7e2b7c7f781791f393f360b9818920b13f2e2dd82710b311b6636c80949f8b04e40a1900c816b02d48124cd1914e334272dd8cf093211223f2c7e50e3205e40c78e5a9a5f039c6974fbf95be05cc0c5906e95bf2b7c81b42878b760a1a7dec1871d2d355681190090bbe407269bcd551a6d3ece22380f9089d3ec64e1832a9f4f00dc01a910e9f4346d4836834723953e36753819921551ede3db8f8c9f373a4c57a90b29e373a4c78d90ae823303dc08c449b82ea05e477d411b8936046a7c9ced11e0e177c77e406d80da01a42674f919f8e3fc42ef8fea84ff02f413f80909ce747ac8bb85df23e91ede3db8e731f553e3e46283849e7b09dcb6e47b79e7a3e32078c0f102311c663db87189f1b41947f4817321a13cf60c581791f291e4e86a8feb02e6419a3a1c7930e863cf48aa4f87831606440bc8f909f0304a4b0a802324562c5278ec25d20f53a4e7498f1d1dc605d482a4f29830a06647404e9382ee06447494edf8322063c76f4d0f9a1e3e040c7818b1cc53a567fc8bb29a0b341474a8f9a816b3ca405a81751cc53a560c38e949f0b05cc0c38e8e9c37386c7894f819d9a061c7e24f6b8b0e164c2234b158b0e164c227440f881e2c5457b4f6384a600b27a9d0d1235a063477d4f4991f2135a7a1c16b11dd3cf614d91209e5705f48194e7382fe40ba698c0451a6136be17c83229b2f01240228ffa9b0f361c6cb90e9044245125e2cdaf21a11ede3f28f9902ea39ca379c7b70de62f14b9f8f889e5302d47c64e759d12061c7c74d0981025272682c17302ea39d25d7cbaf1a16552c68281731a113c760c781791d15046e08d831708853a4e0c68e929e373aac0c090329e1b39fc0c38f849e0727bc524836314053bde5328a0b06c627da779cea7032a43423c9c7930e853b9614982971e513af6737818f1fd13ade0c3818b1ded343e84b8d0f1f413ad60d68eb38362)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1aac4069343228a44742d6863b0a1e444a04cc4d70b1e1624a9581b30132456e16c8396813302641cb50dd811e09be26b92f1082e1054477945321ba0b84137515995a631dc61f9761169545165fe8c3f16965fcc66241eb83d625622dec18f2165023e896808e87635e2c4ac42df94f6290a047c2df011e3e840d690f309aa05ac1cb809d09464944399839b06560aac35e82a50b320ec42de512b8ca2150c4ac84a10cc6574c56886bd2eb20fc4880ca492cd627027d0c1ad09aa05ac1cb839b065617fc16c85f524b21662251cd6d09462054a148a49149627049e08ad1215616b4866965c8bff0e5c2ff839a85bf0b7c0d68e1d872e0b8487942df99ba1354047809d072e0b4417082df1f4216ecbd58e1c9f43056488091130b4a3e842708bc918822c7c1b4828ea20329245fe8ba719b62d2c1b09236a1ff1964650408f811e5a3c1cb50f9898a3102879d4e721bb1af41cd50d393de0db44e050bd95a629241b58ba6a1730b8435d839c811f023c85c839b072e0b841d886bca173529c16f83968313062452250aba17242ac1b69330a1732e9c5b38367150942ae569835f17f941e632182ed08613de6a7d982501853c1609f8f048e3b03e438e96a09eef272425c89be9e6b614417346eba74a1baa782c14b1fed3a5601b803520f1372e14b82931e812dae5b58f788e3b4f5c38e4c0f8c12231a5b5cf7709e23cd208ec38725c5027608e809d15eb600c26b45f7a5e2024a285ca0d13f20d7c4e5409d8a16047404e90fb0d7a135c3248417082a17da339ca0914c20d9c4e345f7a1f64a0447786728b4f59bc915450b823a027460784d687e32bd40c681911e09047608e923d023a142c1f8809d072e5a3c5d2912b03ee05645b58e810bee37f453685a709720d942788acb1566227c5524b6b813a04740fb850b07e20e5c5b5912b23f6193496985850b1604340d782bb24ca372c4ac872f2d463a5453e4dcb92b235ce5448a089a9f18acb324b6b8e662a1ca7d864d25a6128492883bf005657744ac4b0d95122a6c1b58b6a8a17047404e8c0f072e0fc4b6d8483118e16dc1fc844e87e360fc08ed12d0a160e5c08e82b5013a43ec35e912b057a198c2a1932f16563fb40b58167035a0cbc19582ff2e4e14cc1f8851b16021f4c1fe91ff268230048fc8b0c8cf3353ca338679212534ce2cf85a31395047604e8397073603fc08e86bc981f1044241450b813a303c8958cdd07361af43318543165613541cb82d105be0af40b581ad11120cbc1958e5d2e4e0fc41d58533075a43cca5396f70bc61f5c3bb850b1d0229b41b08dca8a17582c28586450c8227e2607c09d07361af4607839699eb56dc5b883691785303e16f811d8cc606b408e90f88cf313ac84a46738cf219ca595d3ef13ea29841b18a08962f205435e43b1a1e643fa15ac3b1181e13ac27690b883df07bc15a4b039df23aa42778efe94fb34cc86990dd09d64362418c14b1ae5180626084bb19750276896809c8bef06440cc84eb1d51169e855818d21ad02de90780b68ab356dc4fd450d8b320244c2e43b1981e470427790ba86171aac98185cf0ba22caa04ed779061616cc90e95152e760274a8f839686230dc453e430baef21a9c2fb90fb0d7642f426b85890b1e0e5c16c8605013206cc26b858f01260ec430091011e360c2c32888f909422c0c1d681db2b76259c173430b906254ac185960b1dee128c252940f0a6e4f6c9e080bb0a5227cc18889c48763024c1d88f1b181e29a44f1838714190ec6203855922b21a34bde83b111f2256453d865303b6169c355850d101a18f43c68c5b197232442b58cf4876354ac58b9145030a0ec285ec5f721f65de426a816b035a0e5c16c85ff0bea166481ec2551c9b0754195460786ce0db44f346018ab2137c26d89fd06ce26ea2fbc39705b2393430385f70c02182481e985b07f25252726c4d7082e5a0420a954d0942128c328952b0365303e8e491c309e242f218ec63b280909be2da858f082a3cbc7268c0f04de01dcb4a94d10942128c3158651063a04a28acc4c518bd451677b84dd18b52c5e4f197c3162d44ce61990ad8972316a770cd01197a33bc67c8c9509721eba670d4d12a9a183a286d1352f7a1aac406880b0f4a14322d3cc7f1892118c2d3450d8a1a2fc4213985f1829169e63f8ca7244a3382286c50d1866316cc2f8c508a1b4d0c2d397f30a1a2d6c29b8b52824746c477090ad024646aa896c16d117d25ce3478972a25715648804937b13624da894cf6519a9449e26e8c32a1f743ec8f8512394662894520865d0b9e44862d295108497092c94c511d954e13844e051139482138461b510f8b565972359cbe90d664002881c2b104a944068d890af09e246b223fc48108fe020a81ec07f3029156681e84ed09de46aa110c2210ab143fe4779452a1f7479c86d84eb21a943e6b93832ea1e719249f550ef848a43aa855ceff2d9241a281ed0ad09d642aa7e0ca49142a27bc5018a4b13b23c962d587948bfb17cc2fe4f238b123c3e2c7861082e3165431a817106b53c3678690009c37386c79a4ebf9882029c56a46a18b621a82727cb77154e53ac5e44e4b98b2118c6474825904a393c14982971c95393e75f8e4e904b20940bd8f0f05260a5c7914f0f9e4a0a5481e4825904a3f0414a8f0e876329a451789cb14a6) (ReplayFast.packedGroup 6 0x5c4a874165aa1e1654a87863506b504562c4858f0c1500be0ab81a7005e580407e83ff0c92045435d8eb6822b3c24017406f892a3d24b0a402f82ae00bc6dc806f1be60e5408a81a30352069c0c486bd02ca19a41ab418989ca2bd20b2cd0902ae37cc1ca84b50d7a2a8c26b84d9092a0594a148f0282cb19a440283ab15a218cc32992630cca1d2ca2187f723fe4f246508c79199e1ebc6634105ad96333a017c06f0d7607dc33381571be60e540e481150346069c082984925b6337439b83571fde05940d285972cae136497881d3005e06240cd8ab51f05066e7db943d2a823afc32e81c5101a20243da86c30e3e45620c4ce671da63a2c7c38e7c820b132c082402f805e415a082c06f0d7619d40ab8df3072a072408a81a30352069c0828e39148e23da082c27f03ee093c978866702ae06d4222884329ce0cac4108ffb2ca2020c0c48ae90426081c11484d909221d2c35386990fee20048ff870f020a028414095411d7e19740e241059f7634c40ce819b020a00bc6fd84932c564d3c80780df1e31124e7a8913722fa177c58b402fa2fe453c8099105005e07ea222d149234246747ae919b0bbe115c639427f82ae0ac402782d50105093ea738f0280df06a40d38157088a36e4698926107f617a46848115073207240d1872b25e201bc13f824f0757596440e424f87320b8431586330e6e1efc19583b12a424f84094824e84ff0e641749239065609fc3328a7b1ff60cbc78187c7049d09fe108859b03d63c0c8dc406fa5b60b443df944d235e468c8dc9181202a46a477383a5044e04f4037424fa3723f748c0901526da089c60e4115834e055c08a960101fa0ffc1c99010822b0e4c1c781a904fe0ac424f828d1cee069c0ab81c925ca04541279261092234246dc85e907b64b1c24a84e31a62201c06185d904ae0df413d859b12923eec7f891ed22f23f147ce93ac849f07242498e76822b0e3c0d4827f1cee068c0d3815711a212446dc849509a21cac1d581150c660bf472e41158562013c08a824f0412164487348d18392124e0d38157092509fe1c9827e8b372b446a8956a8927124c857427f9cee1344815838f06ba068c0d481a702ae0724395844515a249842488d0900da36e42f483db210a4dec24984e31a62166c0618cdd06fa09ec4a48fbb04fe0cbc17588d119aa2d1cbc68bf891a33e446aa8fc52b8e1c0437f875725da3e748c7963d222d09fe31896cd04fd166e1ae859b11a2397466e8fa105f539769368e5d04920e122cdc6330c623d8c332832b0bb608440e781d5064616640c4874b0b361f6c66a867baf4a5972222c1c9034e19ea13fc44504fe030a222c4451e2519ee33181571ece19ec2018eb68fb73e443ed8f92a057125473bc3931cee40ac24c8449071e068c25a93050236135c791866315a22d3c6208c3b30a230da810d021233245dc0fd906ea0570e4c0d181a702ae072426b90bd082e10548158e5ca17b1924857c4cb1d6d41561ad83849cef068c73b502b8c564f92808c6491d6d39de07a8e769fcb135c7edc5890b1e1044b714fd9a10a498272ec8431cb9048686d812120d53cde7ed80d91e6d3f5e17097b29a07001c1d68d029f43094c04f49a38c5a18d44d14f9b8c6a550c1924a95953a12e454a407f80fe01dc2444f83a01e512c7eb4f5f800e0eb458a45318a6240da780ceaf09e23bf212fc22304bd395e0e895dc915f087411188af2a4243d270ec0890116395a58bc08b31792a8e2c4858f0c1d07bea9081ee95134f041d495ee90430bfc9594145827e05140a58f828e234b4c58b470587c20fbc8de46e183aa0a9412a46a78b3e5002334c58b0b22183a090d01f02423c0232bd51309051516056808e84df4fac01641a5a17a2084869409daee60e6a047c08f247a023c04e8af48247202c3d2880d26865f9a063c5471101027604e808f035a60941d88167304a07dc56886a729f6193496984a10e5e5b24241811702520eb49e0839706560af439996a3041e195c0d28123018e071466a8cc71c2e5b7a063c483101a202c9a187310e92031c1378e811ca22e14334866b266509be4e08a410dc227ba0d2c1a50f6247fc0e28bff3042292a0e2d7a50d5506960638aa328462a22063ca9716ce48345fa408f813a023c063826f24061efc82a91b1215e05240d296071e363b8c0708089038a1c443829055036205840839010834b1efc85791b1029241547af808b01b6070c38886e3036606948cf960f026a256489781cf15d109be063826e834b54ac78181851fb241548d890af1ebe467c5258a03028a0e1c0d240c7835e1514047809d225a1efc85791b102923d7c06d81c30e221be4371919f035a404409695c7020200347ec80c7051a0a5c8a68fa121e61ccc0944821a17a0dbc1b88a848f7f44043cec79d06e20da454b479d95a60d945fe4545835e023c04e81ad1c3a33740b38f03236242bc8088f5f0292036c0e187110e2a1be43ce95c70a8a3f648d38129278220844bb87be9e073c0c7f28ea19e060da41b78b668e6b2a9c39a8ace89471694ba040999d42060c815408fa1ba023c45f809d09ae4bc42fb8417082a23bca2990f90132335c35e912b1f3642ac55a91ae8133027426b8417082a23bca298ad1080e17dc45f84a325e2195404c865112b2150c250839703b620841d682d9219a)) (q (ReplayFast.packedGroup 6 0x46c2299239149628cc5248a45180220243618a032cbe0b8e4f7884725e2135c5128ab5080e23e491286611485046e0378a3309b2046c2298a44823729245258c0110121b0cba3406f83ee01ba068ccd525e217dc66b8f651d7e3a3c24d8ea680df03440a7896b019a00bc238848b02361c6426584cd25e2135c03785890b1e307208dc11b08e203342fb411b891611c4068814f12d6033401786770e32132c26682e30236135c3e3806e8cef132c24584cd01a225ac1718471019a00bc2da84cb25e2046c26b952d1e1d122e23880d1019a00bc2458cd525e217dc33b448b819a48e406692f1019a11c401780d10916335433bd0f90c433d9466b84a9a1a241940ba8efa89174bc466d8bff06d23354265896b21f2122c25484cd029e046c26b806f1eca16242c78677235a61c473944a99eca1eda238c0d1019a136424a84710c42336c56a837117fe12a49788ebe8c4319240a795068953331c45187ff0e622b542d6823b04d6076c0f087bb175111c632480d1029e541c24a80d119b6053c066802f17fe11c49788c4109a231e425485bd99aa335c7b28e1e88e3034466d8bff06d2053c06680a125e2310423884d118f212a6b5c8aa3198d11c60688cdb19aa167c26c8c4118f23d94204842d0f061ffc310431982a2516a144d59b1b39091e2eb82d32d89061632e865b1931046e26b858f0b2e162498292f10c92132c2668675030a01bc08d96150632007414441858e32061412384a881a3132c26680d1019a00bc31c97a311850eae0e293030cba3262199c7190d3e1bca193d38121350346066802f01a25e8c0cd42d78b8650fa162c2052981074e40688090e621b0c0e98cd3187e2e9cbdc8ad283a70b140e98c3a858b377438f84e116ed034606880cd25e207dc26584cd005e5e8c0eb82c517f22f9c5fe8bc91802138419942c5819a00bcbd197a525e207dc1628c9b193e3184615859f09c218842328409051e1ffc0b7878d05ae48bc22d42c5819a00bcbd18cd72f4a4bc40fb84b50cba0b140b783ab15ba0b5c0d99621064e387c6a386ab2eb60cce40486c30c410c9e2668495260a01ba16bc1b1064d0b1632e838712ae202c4048799242a601431382eb096204ac95941d783ee1efc46282d681a3033466b92f1005e0344bd281f70cce2fe45f38bfd17b215345e48c0109c23624832902f101a202443b84951bde1e0c3c687b50d86412c957847125be0a444458223058903460668cd72f4a4bc40fb802f01a2326c64f8c611856167c1b484e108ca1a6491b8d8b20a6419c6c49065205e40d43ff867d07225e7c24a8def01ce20ec4a4833281a3033401797a319ae4bc40fb84cb099a19742de81b32c42075c0b780d12102020a310c6a70d31075e1c3895703ae40b482d8e8d10121874bad818d031e505a2dec65d03ee12d409581b1064e05bc31093d112ad0c9e1d582b115ba0c9c2ca858d056d0c9e193936682df05bc5a340cd819a16f401784cb099a211c35d88c3073d16f60668a4502da033451981ad1406292c0fb8a491802167c40486c329ca539c4f7416f969605bc59a40cd83ee05b426980cd035a00bc2de88d0924f19742e793972a22202430e977091a31aeca73951b070a39b41ce480391a25f1a2dec0cd08a700bc224c6bb26ad0b5e1ae8396819b07dc06641959dce16f48db40cd82d605b42698649099a06b401780cd17ce326c64f8ca11272167c1b4828f166a0eac56e8ffb0dba38542548c9918560eb464b84e10a6a355a066c16d019a33545fc8cd30cba0da40e2811990121b0c9bb8cc0819b05b426584cd096a033415e811911be2ffc5fe8bd905ae231434697a50cba30042cf816f0f7e2a5c406880b2a2208e43da87990c3618642f38453095d04660668159032a046466d8963169619740eb88d929ad065642183aa82330da426580cd118e134c2668159005e05bc11e8927159a231433188d906d2167c15e84d30c92132c26681af02b200bc08c880326ce0bac1a7875f25221cc44088c0118f22b5487c82690892063c0ca849927823ea2566d23712d5200e1b481591005249e1b4859f07220a3c4b588c52d1e39b4740849908923d92066c16d035a00bc56e80cd17fe2ff460088090d86222c9368b66819b00bc56e84d3035e05640668cdb12c6197446c936705d6075c5a582b103f20e7c63b8add0c9219f49cb8397101a046c3e08d2b0d924f0c66641d792ae047690b811c819b00bc56e816b02ce134c0d681af06d231cc158804f11b24d9c0eb80cd09c21b7471c8b01081e0eb48898acd124d03360d782b1051a06b436e802f15ba013c46c936703ae07e40b5816709a606b40d78e391602103c1d6849909060e7c69b867d0e3e35645e287ff03861e0c3e080cd10da1b2461c4c7386d22b740b5815902de31cc2708add246e0e5c4b5814f1882046c70a416f969a2ca4bd0816e98e705643a1823d009e200e46c880295bb19d41cf4803a6ce0bac1a7929110061c7a396c72d15ba3a8c0b98e68983b19d433b985a954713f432094d51699291e7d18e9f02f640a2468d21706991f1e33b97c48bbf1044af744938946228c9df8b9e888b41648598fcd02f23f7424a91b68757133426582d686af132c462427f94da3e341478ac2849f326c66a94cf17f22d1c5d1865f0839081e7918df31545074eb538ba28337) (q (ReplayFast.packedGroup 6 0x1e7404c411580de03540178137019a4bc415c87bd02361bcc0c4806f0572030c017809c81ab04dc03792f101aa3cf415c87bd019a00bc1c88bb902aa12542f4811509ad035606a802f00de0ae409b80cd25e21ef408d827101861c6426882070b164ad2103c06d02e20ae496c82072162166426782530631081e2c892b481ab01bc066813725e20ae40178271140e030c1c28a0725e20ae43de811b06ba035208dc155092a081a06ad2f1057234245688719016a2ebc268811b066603545a482b2866742c42cc84cf02a2025c0d942f98c764ebca2142cb8caa43fa08dc5d701ab0bd419181f1039e009406a8825161e046c5a64137819a281c0b6813684e30e041ba813700de00bc06682e104e20be497882ca85f31c64c678155040f081c26b42cb857201b405e802500462ba2138c13725e201bc24a849109b20df41ae80cd05c2095c09b85dd05722b4401784b50f7a09c470f80b51b8e1cb46ae82cb194225a466d8c41175231e432c863b288611843fe87a50cda19c4112833926590b2e32a82cb0ba20e1c5fe8bc90c7616aca8842cb9aba125405a8e1f09b2095c2ee84b505961d143be82f9092a2ebc5a584d12d710be632a85dd0c76124c3fe87f70f4a47fc336853307da5a5423d85d7272e2cd2138c06f057204dc3de837d06ba033417085b515a200bcb108271100a06cc0a884cf0bd242c4c0d85bf0e9618ec251965d17fe310463c8b4d05c7338ca6a4137826e01bc15c84712cc2134c01782e3026e01bc15c84712cc2134c066802f1f0a633c24c8155169e133c6208bc9187e2a9c842899905b22c7a09bc06f057211c4b3084d3005e04dc6b6951b032f06b41d8413780de0ae4238966109a603340368391070a04dc2d985bd1fc62a247af85b302ce05ac20890eb081e0be40e88322826f11c41c2839100de0ae4b3084d3019a2b440178137319e12640aa831b099e17a44a983db0cd20ccc4b490f918823afc130819710d23b6a199c79d02b243240d78333246e20145a5413788e20e143ce815900de2b44229802f00de0ae4238966109a60e147908d0f0ca21e7415c8ad112de1ef42678ebd026e43241c3853b193e25744b08c77059229ec48b8ccc8a770ccc5684471819a00bc170839f08e214ea2ded8cf0932055410384468a77033401797788917055485884ce88e3134c0ac80cd00de01b4568835d06fa546c05984710a76122c66d8bff1752331c31d82ed0b4a10c411e9745169914ee0598fe3151216d40b3816b082243bc207448b86ba0df423884d300de546c0598159019a2b44138974524925cdc2ea874b2cba16945a1923717e911c6a8d80cd05c2095c26981590bba01bc15c8ad1005e529c6878f2108e2336c5ff90f918822ea431d909f0b560bb4218823d071a0b2c3a0876888e30334170806f15a219542388bfd17922f6431d85ab0f2d11c6a8d84d3005e01bc15c94a7019a1ef475e8d5d1e42343c12b85dd15a212d41c382cb0e8a1df42388b4b0bae06bca0944718c7611c4a219377222511c632a85dd0ffa1fdc3d291ff0cda0fb477a847a88a7331c66d8bff18822b5431e85a5047610c401f82eb12fd0cce251965d14f638e4866411b9696128c1478b4305ea29ec43c85371689033625a806f15a203345258a4530a22902068cf7907025982066c0cd01a2046c199837724590cce08d80d100de033432682b9005e125427483332872030c1bb86f286670ccc34f8fee823705b4068c0cd01a20d740c4806f019a03441ae94fb0572342401794a7023635b4a16951b1ca229ec2cd411b89ca0332068c11b00de033415c8d0915a200bc25a872b09ca06249789891260a135c1c0837f080e3f6c06883330caa5e940e2849902aa54ac014880d03661e34062845318762b3ca1e86b688a76144735845b18dd11160aa8db8823701bc15c80cd31221394568802f307e59845d28159035a046ca8d837f0761046e6b68ebd06fe29b48948735170a195411d82ed1879033603786bd005e046c0668a451492167c52585c300de5974568431da47254a40d242e39cb63e12066c0cd00de01b40178ad105721af40b692f131220b8c26c84950f265d6c894863b0d4e195434987f723fe0712171c85b05c5046e1ae839a819b01bc35e802f019a046c1ae93ff0f39046e03786bd057200bc08d845300de0ae4c4886bd15a200bc0b584d51fa23e1424c8b4f2cb630ec6208c3f0b3e19ea08dc06f0572624435e8ad1005e134c24a84e3088a1e4cbad86a7023619ec2de411b9e7a0e7a066c06f005e03341ae809d0f3903360b7806f0572624435e802f023603342298fd11f0a546c0aa839b099e0df4543839e819b134c24a84e30f265d6c53686a7070e033208dc06f0572624435e8ad1005e046c18e91cc88a74c14171431da18205e40c7905f1fa23bc2171cfe51fd5046e26c84d3092a138c3c9975b0d4e0c74066c27f19a901be0fb80cd00de122a066c0cd00de046c22982e3149227042d68a030476132c0378a4b0d1a28cc06684d7144a101c1d4884114865c3cc3942e3938229245258a33148a300440486c324360b8a229c02f00de292c519865d023613640668453148a2924520864108e2122e423819a88e327045248a030a761fdc8ff89570e2e2762229c9c11492292c60088090d864fec38f89ef2a521efa08dc06f019a) (ReplayFast.packedGroup 6 0x75e03784e5307e024c017864d094a12849e0811b15a20b2ca95810f026e120cbd2983f0c9a13942508ad105964a8c40492151c9e139484085710b3647148e584231ddd04de272802f0c9a1294a9597a50c9a139425083ad15a20b2c951824f101a4d0c3e0942315a20cac0fc9719197d043ec1f864d09ca12841d68007094a47e4332863724d6071c399810f073d046e0fb806e821f193427297a50e22268c31b92a324d6043c17582ff101201a4a9c8ae8822b198c3418687108618bc2b288fd12e1033697884e327d63d0c31b409d85b21b243f981f90a660acc9a3406f813a01bc066879d1e060b5c08d40cd813a03345fe806f005e04dc17a8bff308e2b4431d9307022904de04e80cd17fa2d9c3218bff040e045621385c903ad027613f80cd11be2f9c5ff806f005e04dc1ae879d022a50a404e82e1110a2b4409381c903da2fd40418271084e14dc48b8bd8826f2ff4c2381370c762b4213fc0cd17fa3c0c5b38643026f2ffc58785d1026d075e5f38bf50cba448209bcbe70cba2ff4a8885a517e904561ae879d0d760b84082c11507410336017806f019a327c09b827f020a2b4418c8ccd19b6075c64f43198cca083cbc1427f805e01bc0668c9f026e336cc238ad1040e33340ebc1d70a6e331209bccdb0cba258c5a58387289220343e0813706ba1e747819429308e0b84442812715a202740f68cc50392020c1388ccd30c231da138c5d50cca1574b4a83f32cb104de5a583870cba51244049215101a0d340ac92f118ee30fc204914482370b642eb85b506fa5b42066c0cd026e333c08d8ad106d2331c65093770ffe1f04c308c78826f29ec017806f019a59b4568863b0a2209c45a681372ce509c60668ba905da331c11e836909fa1694218815925e231e4a6a8c40819b0334037827104fe0c641b48ad105ea4c1c31d9375078e1fdc229d1ff26050f1e3fb91ff19324e5c638427f80de033418c827e86670f2428f43198b4a16b425182e705af1f745b6427f80de0da40668271040e2b4431d93750fee47fc16b827f26062e8216bc7f723fe4c0c65f427f8c764dd43ff87c1268609fc64c976d2eea2b040fc97d284ff18ec9ba87f723fe4e5c9818c70840f00bc1034271819a01bc01782538d761c5c421811591fa1a1a066c369019a061408d8ad10c76094c5a285c9022a5442129c18506d20a3c2e88387047a512435688090fee4854a2187fb09b2056490e84a2823701bc082c02f308d03361b4806f005e59b456882cb0c7603341c38b35020a04562d28b42820b4dd43fb91ff272e2ca2066cad10c760da4b5282ed14f60da457e828f083a16945cf406f820a2b4416580cd194225944b48bff19b63354347863b0b3e0da49ba87ff0ffa1f043da87a500de333c29e85c12e325bacb8b89950a2e1784336821702960bb41e3852680df033466d8bff06d2041466a806f14f6336c568863b0b3e4dd43ff8c790b8a2ea43da93430236331a037c0cd19b62ffc1b4810515a218ec66a859f0d7a2d342e3823d14f601bc0ac92f119ae31e413f90f9188238d496140cd820a2b4416580cd022a334c5fc94cf0c760da42e495110b4a330208ac0cd020a2b4416586bd022a2ff4213859f0a7a094c1ae879d1e060bd4c3a8bf5057a264458942538b3e18ec08cc5c32a210456066810515a2046464f8ccd0a7a075a066c10515a2045464d8cd317f20da453d80cd2f4a5d8cbd3965c822b041456886bd04a62ff42cf81150f3a3c0c442987517ea076c15e85472d7e1ecc28d4253820a2b4408c825314f63c0a129ca7b059600bc5d3841d1696081e8fc8137a7823034c5486dc823304145688369022b167c2e1965c820b04546508bff0232041409b8ba8820b333c66d836919aa37743ff87c118f204143f94119822a046409bc14f1075046608a8cd50232171463c411999aa2ffc66d8369175237743ff87b52686167c663811b023231e208dcff925a214cc121898e8233331c27e8bff19b60da45d48ddd0fee1d6c32182ed169a5da4a6a815925e2310208ac02f0236061408a8bf917ce2ff421385c31802203440487c10d86222c09b8b66822b046c08a8cd3299e0da408c9302826f194494090870a665c4208ac11b022a333464f81850b861aac40687c1026e33120ebc91718ed04deb548c76822b06142e186ab10121b0c40687c1005e167c1b4951126ee04542e1864b210e14cc0fc8519197d046e330802f02362fe45f388df17fa300440486c311162d9c32582f524da158446e81a717ea075c9bb411b8236326c669865d06d204dc843820f19820b5c2d2987e826f19745d1864319825e94890411b8cc2140ca6f85c30cce3c0c08d8c9f12ba25845d3865d083a1aac5a5880d23f21e341e08cc518ee1f3c1518c3f24962b4a08dc5c30b3e0a3c08d8ff90a660454c3c95110ffe19749a18b93192e5d8ca158ac082372bf459a86432f6d04563218641173d033666a8bf9168e405c5d1406f8b3e0a3cbc2843080db39bc523402f819a281c036806f022a2b445248a4b005e046c9788a25142a173c887411b86ba0c7404e87be822b01bc0368a4914960334017816d1406045404e89c11332456c4ec411586ba01bc568806d149218ec8918a4a81ab1b84195406d826e033403782b900da00bc06a811505c2062497880c30de6125478d8e93117e)))) (q (q (ReplayFast.packedGroup 6 0x1ef414693ac8f8f323c0b48be52cbe24d43db8c8f02d22f94b2f87f70eb633d43e3924b25e205640e247c7805e323c0b48be52cbe200436384df0b3e33d43338f650ff213cc0dc81b7096e5d8c3ded65f0fee1d6c3ff87b50b3e0bb44988935111207142f38313a6f20c4a3dbcabf0f6729ac640479d8d7624d426f85d50ab63f5c6408abf0efb29ac451419b8cc25c7c0cd477598da05b466e8acb0c86137c66187ff0f064bd49788c348ed315ac97a8ae68ecb1ffc3c192f48ec72bb497a8c588e9714cc25a86848e8b19842ea855b0d7601ccc1382fd12751d0626f83048e6b3fe429993008947128c2b54733836e4e9a188c36906211c4677e869f1df50d56c1083548de7548419546e197de214459e46b797de32e46188f2516791386326984084a7094c60a446589c211921d0c6a707422dba353c36b06c20dbc54f468788da19dca78467b967621445f6467789e6192e2998625896a4a02238c47110be0dbc54741338cc604ca186c30d228d04ce421881d125a04cc0e045bd8b3a36822bfc7e10eea15fc1a78c0488273b04846818f22850ea69e0844708260ea403d922a8b37166c2de818f02f23a1a2ded04502ea3b322cdd027212e060c74e4561a09e15840c781791d1115862b090288ae33b540c7909c8ac7158c7e790a3030e3b6a2b1d8330316063c732456183063a7a29dcec1207e05d4846452b80560f4a293c65f0cb233da28bd62124ee3802249ca8f09262f02280d3fb2d4e2ac2270c36f06e22a0a251c7890d865a9a249c63b19851236a2b9443286a2ab223dc5d92e5111c65e1836b15e511965cd836b159111862ec82b688633e14a8d8fea84d3168c160823904d1108e2a38e18882f0e1c40688090f065fac90a842d0c4a060497143c7847a0e1ca4343b5a1663b9c0ba905887571d8cb7443a186c20d945464205840a158c295435b8c7619b21a6c983312d0c7612182d32fa65b5c0fc86c919f10c1677a929f28850bee32a944885bf0e1c40142cba4aa0f5a13fc535195102962cf84e10812119496f92af085a02949d64253977e1f2c5ad41c597225dac59941c187363e3c1cf4119992a5214598410586de0da45b1406f802e1d92034c501091a1f82017c02f247a01a4503802e80d300bc0cb8069140627bc176802f149628cc32e81f715a218fc326983f09ca27040e2835f1ee22902017c02f309201ba017c069140604144e08a49149600bc4cc89d8805f04640348a49020a27042d687bf149600bc1298ad12186289208cc069020a27045018a49149616b411d87bf146619740e28119101a05640e041199466292c4938a24820b01a40378a49146600bc08c884714960df4170810515a20bd453d8a251482290c4419396820b1aec08241c1a5e228945258a450b86292450a887709fa290208cc06902320d740378a49149628cc5228c01101a4d0c0e0827f0b76090c168924b05062904a9796c084ff01a4501806f149627641c38a7b28c9070650a8a4b144a2ad490282de823301a45248a4b14821904891406f80d229244f7806f03820c7491c89c10b5a190c5258a330cba0462138c6330d05070603792f100d2292c5198a4913de3a84321865d142a16ac08cc797144901be0b6815900d229244f7864314063a84176806f21be2702037c069149227bc5018ea10232211c03781c113b2074e46c97448383292c80b8a3280df01a45248a450b3e01ba08cc16d00d2292450a85ab02b227bc321884714063a84176816711b2046485389c0823301a45248a150b5601bc7e096b92fa608240e9406f80d2292c5198a4913de3a84321865d02322912034c06929c601ba034c06f247a01a40e0806f19b62b54620868b309231e45d4816d04e24b545a642718812174cb5d8cc6830b4abc3c187ff0e3d01a6037984900d105be32684e5094101a60b7806f257e05bc037802f02da337418e8069193e2e4c5608c610b5a190c2e795112cba0614b368ad080d305b401792f100d1093e47f824d253101a632e816d063a337403492d52792203440486c304e2093a034c16d09b2135c2cb8417082a0d6c18292d7025201a417d921884e3611c3468ad1288631dc61f8b4b0812614c662424f95a62a1488e93f8840f151ca1541d7a5d64ad20e9c417082a074a0b7c06f247a05ba0e9c3b5005905be037984900de05bc32a8ad102d305a4a87416f80de07040d2816d2f4a4bc496a816f03a61aaa0e0ccdd00dd06fe40a961500d2071c047410f8b4206fa037c10f17fe01bc2728be70cba19340fb86a115a22fe4bce880d10164d0c3d297e717e9043e0878a0700dd04de16c92e523f2083c4aa82b082370e04c12410f80de046c087983f15aa0d94272802f0c9a129408b84a127822b440cb8ba905da04dc66781c1198d04de66a896b09420eb400384a523f219947528637019a3f84935848322523afc3998ec8821f01bcc1f81972f2601bcc1f84e5005e1934252811b032e54ac0878387026e193427284a1075a5e9456882cb065607e42cd83ab101a4d0c3e085191992508c65f4137af4a00bc25083ad000e4f048fc8665168e29c444e8b35165203349cb848301262c7c561880d014e346cbcf410f80de1394017864d094a065ca9584a12782046c56882cb021e075c09b92f127d6210c0b3816b005a08241954197b07e13941bf819715e9) (q (ReplayFast.packedGroup 6 0x6d40dc81b7057a08941cb86f727590926017808f20ee1ff43a481690266070448787f70eb621440df87ff04920c2c4a18ca32ec629ac562430b8f6a5c841574249a0ee1fdc8ff85cf0d56188c40086c70eb61ffc3da836f09be199c33d88970b3e119c15797cb0ff240d41f781b9036e089499493ad111e2cda0e0c02f20ee1fdc8ff81bf2606236c213824917da1aecb3688412a02157c1fa862f125a23740e04249a0ee1fdc8ff85cf0d56194c40086c70ffe1ed426f82af2f9614cc25a86490d0906fe01790770fee1d6c3ff934317ae214459381bf049109fe38b88fd1ecd092601790770fee114c63241bfaec63fe455985332856318a099c02f02d2023c099865d0616145c3e5827f1362092497881a30e2e4bc445481be84931aec017865d0f9604cc324824908ba2c8a124c6bb0492117616c8500849309245a9427f805e11744cb84ab19e214bc13f8c568a5f118c90244ab932e140c33080cd005e145c62b84dd19ce118c2e7865d0d562034405880f0f1a25cc3639505095613ca22ec02f0cba145c3e5836105da3004233880d10121e343e087b5242a10a4297845d25e205641a78581244a26340df445d8b9e314459183c9244a1b2422e857703f20314c4185e68a5f00bc6008809242a20343da878d08ce197428b87cb06c20bb42e785030cc24d9c29f92f102b2059c0b5834f0af21604c0584590a660f047ca852e8a7f198440687b50f1a119c2e786671212243459185d918925bdc151980b0bce2abc29982bd2786504c1e080c508b910a6600880f0d8e20343da878d0f06173c26e842929e221b43e7938325be482497a83e90092089406e84bb2759145e01788eb0a2e30444d884270c92092413f8bd28a2f3004406880f0d8e145c2138f7d122d145e324802f11d6140c3308517019a2f4a28bc6610f6a1374a78874b24110c2e0178169011e04cc32e8be30f962cc41858c8d0a2e4bc40d187168a2f0b6435d85018eb2128ec2a82e286173004406880f0f6a1b1c324830b184e1374343430b925e09fe97881bf91b2198c066413389be190c3b090770cba1fdc8ff86ab0ba24c0c9cb8133037e26c4185891f0c921c5c47e8cb2837f248c3628b2d2ec62ae45358c7a82672f7c4d88426811f00bc0478cbd09be31b40b48bf3129e33d40998cb109fe172c13f8cb7094632a422481be8947190c0a78c352d4e53543ff8b412f3e0b8c565427f8b96119c13f8de08267137c4a78133196e1aec2ea855b1fae32a40dfc77d159504ce330864309be31b40a7859f11161ffc3da854126cd023e0b48cf5029e00bc0998c1913663254176808f0d7606fc67c864909464bc42d984e302b2059c0b581a30fda33bc207864504962d7cbb4831526ae2bca251cc5f0493128c3c541bf8d7617549b9855b24ee3f5c677838526b22bca047c133192a26cc0b48cf5029e00bc67f84670c9206fc67c83c90492317c97884e30fba059c0b581a30e5e0f5c2808385011e4694854951b2db61f92280c9b3081e10440a785bb0a7d092667c8e110f1506fe0b481331366053c33081bf019b4bc40d6816b09c6192406684431c2906fe64a802f19fe119c2e28c190d1e33d462f848309ba10242d081bf070a2bcc6ff823b189a4aba0dfc02f183233d40df976316bd06fe64a82ed047a33bc2d084090b8a1a3c27e92c10b06561c3d587852f9d04ce0b48cf5005e04cc0df86bb0c9226c4161824925e2068c22483850735112697881a30891092626f82490a021ffc3c1878d0f821da462987f3094714cc65942498d76137c0a782e105c60924b5388a318950b8e1708b6d2fa6145cb5c424985da190c17184a304922c92171cc5305c62d52161c02f09be33d40a788f3084e0f242518bd525e216cc27187dd0fda059c0b58f6f234e46ec207838504960b8458c829722c909262e583c90ffe1fdc3c687c10eb61fcc36498050a660a6cbda8612837f04cc321802f09be05a467a81bf04920bb42a682c3299e2bb42518cc3047631643fb979125e115360a782c3133e533c2518c5908224bc427185bb0fba1fb40b3816b081e14fe12285990bb60b44b6742c38c92190c26f85c508ce61143258de08493304c21385c508ce378429a8c04837f04cc321802f09be05a467a866104920e140df82c3133a2bb46618a6b19d10b0e324853e837f190c26f814f182623b44788aa10b8a222c2339845206a1ffc25a84b709760b0c16087830f6a06fc05284e317a90926330802f0266190c26f816919ea053c9b382eb0492492c97881592f0e1a6c3ff87f70f6a1d6c2a08c132ed22d622a0d845301612d4299972684931984324802f0c86137c67a84830a8214fc7258c590b565a9c3ff87f70f061e343ad9679248a0eb40509763133e053c9b382eb0c92137c67a8b590ba65354bb4927b05fe4e0ca828e2d02b203141e084d104922bda29fc6430b8a119c29f45418cc2190c26f8c130a9a171429fd8450e9637820e2c5330d0904ce321802f09be05a467a8be5126a07143ce8133157e1ecc661413382662db40d487168267192435d8663269a4ec409941c582d22f9449a802f19ea199c647965f0f8e322470b865f0f6e597c3fb875b0ffe1f0412b853f25e21f740ac8c81038a4aec16897f08a7f597c3ff87b50b3e24c449a84df18523d944bd97fb0ff214fc2a081b9036e) (ReplayFast.packedGroup 6 0xbc4978be319220bb41b08119014a323416c815d184e16cc208811509b2135c0e99657070a0e5a08ac0a5191a175c16c84b9022a14cc7fc860f190e117c90f930282bb137408a85331ff2321c29b8c7e822b12e431f836105da197498087e90fce1fc490a91ff0d8e4c0c35584f5190e15f4bb1834f18fe2af40b9888c807300bc034803f011e045401c94e3272e203c363880b0f4a20343c1815d0c7e12e4980853302da4a2c901858b0b224bac26c84f308be09220aecc5b19ba4bd457740398d7a538c01c84b90266315c3d0815b82da4a2c26c92ea82671374413403989064e5c406878d0b9e1a3452f8c0718b638d48e3842900724e0a08ac02f192212e4a71802f184e137466e975102da094455e80a718fe07d440b8abd014e31fc0fa81e12d6e3aec75c8e830726125474c81731cbd029625c985118fd01a6047803f1a0218fc0a7802f00d2029467a8c1905da045426e8c5f25e23b840ac85d5249208dc1a7875d0f4a4c04299815a822b34040528cf5192a306401781150a6604cc62f8ee102b710442d9814f0baa199429493c125e2138c0d184470bbe382ca8a41338972118c03784f315e61eac3c687c10ad633e42ea831d0cca2d7c29485d32fe9045617684b90c7e053c98087ef0fd21fc43e092150d8e1fcc2798cf908c6175462f924925e208dcb8640a5805e029426c84dd30b2317a052c02f192a12e466e816d15e601bc9788c5e80df118c3c092f480d300bc01f8c95011e340467f87e319dd00fe047802f0d16137c321836f00de19743b093cf20ee1ff43fb87490f4a47fc3ad939726061aac357857d0ba2029401f813309724c0433884f509e614cc19b833903720fb40e682ed121e0d3c034815b02ba05cc3a6811500c61b2c3d1801703be154a0e6c4271ff22c2a099c92b190a2cbc16c855f1ff25d8c2ae8385125a0e5a01fc64320ee1ff43d280a50ffe4d0c26f8345007e12e4980867109ea13cc299833706720e240dc83ed0ece1dc42a9890b0d9e045648e8892807f2cbc66e824f1576309401f81e118f9029652f8c830e6a2cb2037c02f20ee1ff440086c70fee1d6c3d287990e921ffc39c808f014a045409985dd06de190c26f868b0592196425c93010ce24df427a84f30a660cdc19c81b50372117c1f682c305da243c03481cd03ba16cc20892f109c605640d781ad088e15fc1a5834f2782123c1c68241047e34c403741dd964a0b642eb827f072d0736176836f2ed207340ac92f11221073648786c10df20bb41b786430ba608f4bb4815b02ba05cc35f88950e9a077425981cd265a0f2440d82a085872f5416185b30822138cc0d844c859341dc40086c70fee1d6c3ff878d0f06053c1b78c1705da0b24bb4834f16ba08dc2be82d92532201462e80c527050b260ac92f118ba16acbe741338bba0dbc32184df0d162f94649893512620bb432c84b928861ffc3fe87f710021ce43a487990f4a01a43ad86c7260219c42998337067213d427981b908be0fb43a886e70ece04cc59982c9071a0b642eb914904ff5a541c2413380c61dbc97686ff0d820bb41b78643047a5da40ad815d02e651d409686bf0e9a12cc0ee81cd079a144cab082a0822b00bc04780a5022a41dc3fe88010d8e1e943ff87830c86137c66e816d026612e498084f30a66117c94592030b161644124c66903830e44305413395e24bc497a8c5c822b0d142ee836f0c86137c64989351262196425c94430ffa20043d286c7260219c427a84f30a660ce40dc845f076e1d4466e82fd08321d9c55f97510716029c94587371de20e4433440a586de190c01784df011e1af483b87ff0ffa20043c187b50f4a1b1c0528133022a07041248a5f16b212e49be84f518b206d41cf84e305a24dc49939118849300bc04784df0c860dbc83b87ff0f061ed43fe87a510021b1c05281330d7a04540e08749121e17142cf8467055e6114bea87f9206a0fbc30089ad036a06e415e8225275a1bdc1ce41c1a0ee1fdc3fe8749121e0bb440086c70eb60dbc26f85d32ed205640e08a5f09724bc472584f2838341dc40086c70ffe1ed41b7864309be167c23382af308a5f543fc903507de18044d681b90625045683b87fd0f4a0452099cc1718262f9425c9844814b137c08a81c10b8a119c157984502665f5481a83ef096a18045ae89ad135226bc11280a5250e235462e41c199ba05b497887628267174c23397d5206a0b0466e8af0822b324c64787d11901023e0b4808f026604544a68bf103821aec12491350f962cfc331827e84931aec5f8855b0baa3f5c5648385194e613c1c396ae83830d841768c6b0b9e25344a3894b005e32d40df81c1226a32bc973880d101e1f043da86c70cc6192412484dd1866033606688d925e1092623384f309ee12d40dc81b7250214cc3f587d9301615d410b83c50b464eb20e0c5cf05da0d840df8cb508ce2cfcc2797630a662b247f68ca703c219146d041bf870e41ecc0241158266023c0b4802f09be0dbc83b87f7100247fc3ad86c72606070442881bf0d76092459c81150e2e12d453942498d764dcc2ad88410baa3f5c9e083852a42468c88391b90a12083c59b41bf805e023c83b87fd0e9205a409981c1121e1fdc3ad885123fe06fc1b788010d8e1ffc3da824906174c0c2e784df195624fc2cf8467055e5f2c3fc903507de))) (q (ReplayFast.packedGroup 6 0x2d941b48b9d09be22e42ee859f0e3e0a3c3ff87f710022bec3da91ff0d8e0abcb90830a80e7538c034c02f005a00e45c18b9d1736137c5ba85ab00d22e5c0398cdd16ca0da4147830515f6128c5cc40739736137c23280a5150501a601c802d173600bc5ce8b830b56118c2e784df117217740348cdd16ca0da4a279035051e1ffc3fb8801057a2bec3da91ff0d8e090cb6b830a80d32e6c2328185150500fe2d986610ab64c2403993450c5e24ea01cc02d007200bc5c7803f29c62f0c32e88cd272e203440587c10f4a01a45df84b9011e2eec04e84d925e205ac46c81ad175a18f4c30866d176a14cc0ef409d805e2e3c5b79397011e2eec2d98bbf0972104440786c710161e9432e84f308be4bc427181af088e2eb49e0863d1032034c1c38b04811f2efc3f18bac80d300fc0168039171e2f0c9cb8411101a1f040348bbb0b661aec04784d925e226c40d78bb505960f2404e86c91ee63ef48df408f8d7616cc2088b8f09c626c45da82cb23c101a60168039171e00fc5e188cd00d22ed433080cc80d34e5c40687c12d522eb201fc02d00722e3c5e1802f007e2dbc5c78b7f0812118c26e85cf272e48144078bb50d8e482425c8bbf13622eec2d08429082e0f1a01fcb7f17864e5c406878319ba4bd45464039805a00bc01c803f00d2538c26f939710121b0c9ed9215011e04169ed86970d3218742bc92f12e1a2da2047c36916d101a6017802d007200fc26f88d3119e01a45e086590c7612e40828cf5011e510a082cbc109be041466e8492820b18ec26f84b90cb2233c469808f8ffa20043d286c7260219c427984f507da089c23481b72bfd01a6017803f00d22ef426f94e319ea1aec27191b708920e12034c4df08ce1924a718cf50e3e1ffc40087b50d8e19dc157403f8832137c5c888b1116a197401f8b8b00d22e3431d84b9279e13cc27a83b70fd24f343f3406989be01a45b1808f0fee47fc981895717124dac57c408fa7b62e1a034c8b709be33743a28a8127c62e2201fc4df007d00e601784df005a01a40478105272e2034404880f0f061b0c363803916fa18ec1828cc306d229fc66e8b60820b2e045e080af8c7660c2047c4df172222c445a8b73171a19749fa863b09721ff49e784f309ea1e94237846b036e4c0433882272bfd01a601784df00d2023c9cb880d1012203c3c186c30d8e4f6c5bc803989be16ac01c408f970216ac0348409029e00bc26f868b011e1aec0578cdd05c60b842da8cf516e22c1c9848699047a5d545db40af89be2a3c23880a58eca515a047cb810b5601a4017846309be2ef4324808f19ba33d434c87ff10021e343da86c70ad60abc2798bb70a6612d43308684811f2a3c238818480d300bc5c88b730b5601a40478b63020a513c14787f715f247fc981936b1711023e017865d09be337454083711f3e16fc2e4819b171101a626f8b8b007f246c1b8810519ba2a0201cd245286a063491d402d805e023c01c802d18d632f44a68cb90c7e195477a880b0f4a00fc0528bf10f962cfc03481150cda14ccc2780af195d045625a92f109c6068c0e983850a89034e279866d08be14cc60540a5805e31aca71803e80d332e465e8c6b1dea20343da8cb52e0a329a01fccbd19723bd440687c10f1a1e0c32a85cf18664bd49c18ac9018a33745f887cb167e0b44bb18b6d056232bc9448cb4805b00bc047803920ee1ffc3fb934323fe1d6c034802d007e029477a9303195a1b84bb18ff9158e14cca158ca4814b00bc83b87f70eb647fc5eb8913122a214459380a525e2074c06940a598d25e74633403f805e41dc3fb91ff09be00fc77a930317de30c435b8cad16225d8c563403f97ae00bc83b87f70eb6214459384df0ffe1ed46348c1b007e319c16c8913005e41dc05280d3956629ac63140a596da090cbe985b52c4249dc142403fa9e211b47cc85331ff23192016c02f20ee1fdc3ad836f029e2fcc176802d007e4bc40ac834f2ed208dc94c8b40807f31b465d90770ffe1ed401f402d805e41dc6368bf305da25440a787ff0f6a1e0c26f8c3508c610242d592f5085a2b2c05080a50b6a04545a08b6d2d725f4c7d580d3082a076c0e788e9005a1d3408b81352ca104561b785d3047a1a5465440a598da32ec01fc03f196d01a6a71802f0eea41dc3fb91ff0ffe1e0c0348ef51862337497a8ac680d300bc3ba90770fee47fc3ff873106de31a460d865519ba1aac559857d24260784631403fae0a32a201cc02f00d200fc0478039014a4e5c405880f0f4a1b1c08a81190c7e12e4980853302ba16cc0ee84d9039a0b64605845f09f206d41cb82d70709073632e863f272e202c3d2802f260214cc40687c125e205ac0d68843065623640fc86c9039a077e42186652cb20cbc70a93c10c5e110c4bb41dd8b6600bc9cb880f0d8e20343e0865d09e6117c60584e325e25cec0d6981b065607e436481cd96a61f2c213415da72e202c08c863f0f4a4c0429984b90cba0574c2883ab18063fe43e58b5082bb14cc9f789011ff20eaa08cc80d0f82197460a8253134e26944d092f119d623641518aef2e8a492cc1e8a5e822b4e5c40587a5101a1f043c687830b9e197408a863f09724c04099853317a61f2c5918ff918a20f243648c9d1dbd04562e7865d182a094c62d87cb25ea4e0c2148aef018a2db452f40a58cba) (q (ReplayFast.packedGroup 6 0x62f458b80871d2105ee82e8eeb02f63f7a229cf271ca605ec788444d8b665cea224c6bd1f09110e35e8bb888634bc4b10418b83163962216c07900fa5572214cf0721c205d483843b5a14205d476c417782ee0ed220bcfc3208605ec7654415882a3a440c79030882b05e40c18ea887db19ac52f43e18caa53d4338421b84361b421e6cfc51a89063610f8227223505de0bb97bf206d05de0bb818d1d2d0f16852905102ea3b721dcc21d21f90e8679b8eae873b3c040ba853081cb42948019037027243548658eaf2116041c01b80e5043204f4337436b86d645ba0c2c1850e790e2e7e3909b031645da1c4cd051c790dbe7a29157224a0a6c7a7436ba2d23d3c8b1801f208d0d867a2829e86ab442c8aa825d1dd90d2e89f913d207e3d1c00f913a86730f841f3918681470ce4051825d317a3c5a19cce47162e39e218eceeb22a6097488443159e465084be2430da03a0c347e3431391c63bcc14a86ea862342840c78ed8861f0fac1f69192861713ac27790a085c7148c91042cb831e062c72242c99d9e0b240c78eb107723b1a164d07307724242161cec5031e423a150d07f0d120b9a149c7271eb109fe7a6915f22ea43b41308d7a84d317cc38e4253a00239fc0ba8ff284a319acb15424f85263cea124c14b027e4012120cec9208205d4849423f89e2410c0ba8eca806700cc01a80011f6a3ee4c5e8f0a846f010c0ee41df89e20f941ef91d083bb0a5c9d341d7806600c40008e691c8a62f473141d3a00e13c47fa41cd8b263f6a0aec15d1d35026678d8e931e5202620cdd069160605d486b41198b7216dcb6440f381e6491a082c119020a47941f491d2830b061473881751f2d06160c381731d2105760ae8e6102ea3e2a0aec18702e63a1209cc139219e0f9c862413987d60f94863411987d60462098c6ed10ea04c209ac3a10d4e0c42099c1491e0904c68508143028e3eb208cc3e507da476208ac3e107ce473a082c3e707de4752069d5b91b3903461878fb906123f22066c5351bc102963778138813b3f4c828817b1db9023e2eb974e80e7137c8934069a5da1bfc44a403f90fa3002014c073005100b60168793289a47da016c1a32d923efa014c02d09ca00bc014803f03ee60fc0668c31158e024c2418c0700d100a601f802d019a00a4037c06f183611b46334029805a0334241983f09ca024c01484e50e56068c06890fa80df119ca234029805a033424184e5307e024c326803f013a02941c98391005212fc2608ebd0cf21284a9588af2782373403784dd09da2a943798f1c80df1c44868901b12661bfc098403f805a281c01f802f011e00b40fb8a5f08ce01bc22a983f019a53f45458b7d06ba2f044c58428811f00b4503802f097201bc017803f005a023cc1f84e5019a024c2418b7b014b139404e83930052433c581818f23c50276272818903463a02014c1f71a121394c1f83910726357475e952b2a36055424c8029285a15842678db91f4e35fc1ed8dcd1ba206dc24d86cb20ca3a3cb0e906080df01cc016808f247a01ba047c02d09ca60fc01780cd0126120c047872a80df00b4272983f005e01cc0668093090607dc01f806f14be301c04e8c5d15e201a626e8068813b17140fb865d0d5620343c1809d17a22a7426e92ae813b19742e286ab03ee0d8420e842912062ab448382a3188d01be01684e5307e00bc03980cd0126120c01f84b9013a0d5405284dd08c601bc8d691e315da0e4c31080d1aa363af2052cc590fc6312a04ec63f0cb200bc25c802d00e60334c1f803f0b9e1aac099809d101a202c4078bcf0e621f043d286c72fa219b4213853301490336272864d03ee4bc40b3872f019a01dc15c812925a5033697885b709ca1224068973a814b29b45488bcf09f213cc1b58ff9031e09a4584409d8cb200bc25c803f0b9e1aac4049215005a1394c1f864d00e60d84176841d013a02941768361026618fc06680d31ee21e8462240d385da0d844049215026618fc066823b1ee20d3c62281793075033679a8aaa814b60fca7d92f1072205643ee834f046e08ec23082e730a229d204ec65906c20bb431f84b90b9e1aac40587a50cda202490a8133307e07dc04e84b9109e31143d786c4813b4bc40ac834f04762b8c5704073940e00b201fc02d03ee00bc01f8b91171a281c25c8b8b30a22e1a01fc02d0c9a00fc0fb802f00e6136426e811b0d42029404e94fa814b30a46128c2309720292039c02d0c9a00fc0fb802f00e64e2427494fb0d72046c04ec35d013a4bc40ac80cd0cb218fc069810517be2ae463d82ed04760c541a74105b0a230045ed82e710120bb4c0840d3991e2afc6408fed0a8e078457f40cd99262f8452f8abb18fa0bb460086451ee1027625c8c93125224945f08a5f157630041518c7c80e700b4326803f005e01cc9198a07005a120c272872b0126023e0d1843121f501ce03984b90cb21ae4241983f09ca024c047809d18460296c288c1e813b2f74491892117be2c3455c87cb014e3b8c77d8391072611bc2358ecd1d563ebc1118732811f120c6148c8f157e3d94034407383ee3094503983f09ca120c6038abb012601a60538efa807f48f4016403982da075a016c02f005a00e45c18b9b173a22f426f806900e62d941b483051732023c5cb86bb007e2e549818809242a1b0c082408f9736) (ReplayFast.packedGroup 6 0x3cf4bd18091092a134431b8125024e127432b802f12a62b6400180b50362191c194809f07aa356c0ec8d2f00a62bdc1eb83f707b603c205ac1b3024211dc1ce90d5046a0392001c02f15b25e8c01482d90006230c0828405060e29ecafa81b306520952048c001073e3cf47f5406d86520762001c5f10bf500060068029035e0c6c010837f0a0201b4048839109a61af42d985dd100a06b4014830709aa05ac92490eb0bfa00bc1d4922b0baa17b469b82b914fa0ad433c800109be000c1858f5523160a5cc114003844a34c40c5824f249e0a5c3a7875507961be40968003120a1b447b6400194fa08945b586b3052e62f41528001231a0c3c11b409189a60e7c7e88091005219440178e5b21f64edc463409189aa544c226406d801a00a40d7831b00420dfc28096c901221af41cf86bd07aa134c0d68029060e1354017865721f6356c24c8155099e254c2f483db00d90246014837f001a0dcc0d7831b004214041ae80910722024440281ad02b213542fe802f01aa177426996c900520c1c05a867916d60ad414b82ca816b177401483070932055426784450bd20f6c69880b481ab137425540b592a617ac67982a117d2098499695ff05260d52048d6c9073e134c0d68029060e135432b802f1ab6119424c8155099e11144a985e907b634c4036d7ff031a57fc09e81472005003603684e3001a140401486510186030403d802705720efc253406d801a02d40368090816b1404006802906fe1af456f96612db612cc01740918a020034048921d004214040069607100a024401481ad2cc201e417a832b24da0c8c92485252e35024606180c1004a01e401482f51a4d01b61c8903a801b00a4036800d06fe134c221406d81220034010851709a21774014839f016a17f46ae80d5036201b411183070a860ca40ae8825054a050c09881471a323ea418940d5873e17f46ae80b500da17746ac8097860e0bd4195926d0cca0a941918229051a5c6a048c4d30019019e332971b06450086014837f0a02162c2c8802130e2581c38e93d700f601e404b806709a606cc1cf86470d7a15bc3344067812e140401092eb0b16164438e85972e6a111c24c93d700ce02440148651035a0434726826e812f162c2c880210122025c0e88c42812f1eec014402180520dcc1bf850106ba008404b839101aa2ee418d8495029a00a411584d9060e0cac53d802f03620f1424e856908520eaca04869910021b1c0c241b980a603c607895fe830b254c69783d5030a06e441895ff23b60f94279414d805208acbd183072bda06cc0a6849d118600bc1ed83c504ab0f544a98d2f030a57fc0dcc1470296436a0c2c1b9074103c60c2814724d2052c75490c720fa422414d90d90a1203c20c2c2270432087c87240d58b22162c04d81ad01a9025e010802906e60dfc2808651030a0c5c18d839f092a18dc35e84d300520c1c01780970366191c24e832904aa075e15889530bd617746ec81d708e214ec1f8848f066a0ce40ee4335836e12ec24b8f5314dd075e6ec89530bd6075c18883350c0609048ae95ff047e332a19accdf1b1a57fa188c1470296425212ad69f07ae0fdc33441d7844617746ec81d70c06014c12a814b2bfe0fac08a40538926052c24d80532bfd075e6ec822303ae09540a582a52bfe0a5c1f14255844611546e592690549075e249870512890616280802906fe0dcc01084d3073e0bd40c280978362025a0c2c0290646074405a806d044600bc22185dd0e5a16442c583070bd606cc0eb8453030a095415883292861095611185dd04aa0214c5e88e309e2387c3018389106219ac47388a5070e26b2161c06f046b12e46fe4021a5d600a4006831b062e16442c5837306fe140404d81ad01aa162c2c8810d035e026c0148651073e1af418882c32e761204301802104aa0ac4027826e8043008411a88f48587162c2c886bd06221774014802f035a06bc04d8307058619e481e828d05950c462c8858b09150b0e35e85dd035e162c2c8802f035a026c2cb80290ca20c1cc678603094233841fc802b04aa11840fc828d066a0b2c209824f1afe0cec3a786e30daa0b0c1c6831109be01cc26e8c510666309a188cecd110e3d32161c2c322a90b2e2f5818b05960a4c18884df00e61374856429399e60a4c76d42cb8ae2460a0c5c24f054900360148719035e06b400683911f0900361bf84490bba158c1658f211a1e0a5c0c58223001a62f228bc39117710b36c2e8daf04a90a9611182cd264a0cea115c22b054a075453d8210849f051c12745138f36493a0c5cd0f04463c842f582cb059a62f439f80870dfa225473d818b1e1914061be802889670ae487d44ab89be2f4c62f92371645128e2f685f9012105d66928dad02ea364a24dc4f11dd205d482d4493a17641740ba8eea85d303ec17443b5876a4132127c13d02963ffa0eec1dd049e4e9a247c4551ead11c6c37904888a742c468b43f1842e114a0c9cdd51a1636740c98d4a832b0fc40ca446faa6202b2235d5351a7111a6195951d042111961cf951321f50b2e70d82cb1c9101568db91b309d646ba019c05500651186b3d91030bf910f697884a707f21212164cef902ea418a13fc43d2a5909866ae827f04c20b2222ec3dd07ce388a229c21d21c5105e1f593a682f7105c229817b08aa088c10e90f688ab))))) (q (q (q (ReplayFast.packedGroup 6 0x1340208667000e00dc365930f263638acb178d1e813f027c950821d1b65028e05182c71b4d014e02480431a75013600383e507ce38aa020c04d0082014c05a86bb1e1102d602080290c6218b405a86812a8e23f2029c053008218d408283950052044472a975d11910446026863500a600a418f8041000e0eb40888f6b289a00740f684cb2c6d044631a810d892a498a082c0530c62163431a85070c5a025c01486811bd60c7cb638302812f161c04b40b580a6013431886350a0618b4082868080a70134020859300a61254b2b40978b1a18d4308981f1191014e020804d071e18c431a85030c5a0e4c014868100a60d32020c04d012e125405a80412a89039636587251051035600380370d9a1d5c1a18dd726a64cb205ac0b50222551205ac09701ca013204bc0b3016a013404b83ff04fd025e06a8029009a025c24a804129cd042e00383ad021a125408540e5892a4c1206ac0e5012f035404b8007075a134c0b3810b9ed63c7a04bc0290c6218d404b832304f633b2082c31f01e308c4c4b40e581ca013400383ad0b2612540928f6b1e3e135a072c04d0b2655ec24a84d681ab11ac05ac4d3175d0136318862d0d0a013431686310d0600a431a8393072a0c7c11892c71191013605a804c8133001c01b943b0292026205ac4d30159013602e80b52a8a01340858eb281a74e8c4c090bf03c502d631a8507016a00a418f945f072d007e256801e816b165431a862d0c621a0c1c893a30b1a034c1be96070169034ec53805c816b0adcc4f88c88147052c0a48d9a813f4a846eb409d918637aa04cc13f1acd025e144959b1af205f46a54091ab72034c68581811af101ee13e850c80d70464354406780d6019c014800105ea01ea035c067000201ac0d6809900520bd418f85ff07360b842fa84d11cae166203dc31f04ea547c012945e80db49b44ac832b0cca5d2a035c0010052019c17083b080cf00041cb400dafca467a000c001034e0032029c58d0c6a161c1c9832331961832020c04d08d6042c75a401b8036164c2ca84d30362027a019c58d0b0e114a016d86b291100866d68d6302e6061c6c998371a4900260048d9b027a359a004c13b028e35a2000c001000e00dc1d686350a060d74014830706fe0df40108569005a0e441398323029e36b4bcd8df91b8a568c00c842f07560fa40c681470012137ca04869903ce39043fb8723092a47fc3d1955726061552016c02100520dfc35e802100520df41bf80010a060d74016979b085e0eac26f8e413172134c0ba402d8a0615a40a786bd184236b4bcd8e3714be533c21783ab15c213bc32a897480430004014800d035a06c493f837d0c62163431a85870042183cc47832c80434c142c985953172008404f801a8043163428385051a5202040358079090a23a42d38bae801b0004318926d0051000e17a926d00ce0caa000c0010352000c0008393071e00a41b9837f0a020d743288307034e00bc0108317063600b424a86370066003497881b5289a120c02082c33085010602084b9154a2b2483a8ab28067194c97885dd092a136408b81c9005e069c0da8029060e513424e895307aa003401986e500a6610c7ce83eb00da02448a3824900f5024604888a7077102467c480a3162e07ec7ad407b914e57fa036cef1221a09748ab4053952a0b9c27e8041097218f45528ac914de5354559404195de2aec83a8aac8067117ca1084f700821ea43d386c30e1a47fc246803305de44ca019ca9514f2255c579402d839200bc0d38029060e00b481084df09ba335c97885f718ae309c5578467308500b6978831509ad0086000800307260e3c28080210066072401781a7005219441838053001a138c21e82c30059014e0e381a7005258042f484e3289a00b43ed809d053e3e741e68096806700041c78393000600840e481c70a023f642ee81a70052194427184a7087a51349e086131a621f241fe89c3006605ec0a2802d053e33441b08f9d082d008600080290ca24f94252400da0d6407c8ca81fb22e5000e0d1800180060004978400380060e440008029001a0c6c18b802106fe1404328830700a612542688637093a1af42ee85fd005e01b4b0380c3018234dc0d9807b010a128c323832907ae041467280d501ca02d404881b7213a40a48468b171e59024606a8d3725da1e7c04881dd227e0d2c84691410972132205ac0b52bfd039601b80351f4e3a542789110816b051c934814b06221cec6e590ba80db17f42ee83071aba254c03680b50362191c194880503ae0f5c1fb8ce501aa0394238853b076a0cd40ee40e581aa254c0dc40d5808e010c67d8f3f09e23d0205ac5fd00da254c6ae85dd036602d476b853b076a04cc2788ccb1ea656cc7fb40b58bfa01b44a985dd049e35741838a7b01aa011405a95f5051a0a940e9824081ab3574aff9765199608fc12040b5809201146e68d9709e24062036c3db020a0ebc0364091a2721b7c9d3406d8272077c08a82c880a70004014800d06360c5c01086512f46014c0858ae900da18da029c501001a00042fb802f0052158400183910b360dfc35e83070366014c04880b501aa137426f8415215a01ca06ac2530952066c0fd84f1206502d601486512cf60fe425040918b1e162424540538002135a001c0010052003418d8317004214043288307073e) (q (ReplayFast.packedGroup 6 0x9cc31a832301690016aa38005013a055c02c80fd07fe020c31a811100b2001404e80750d7640341ca8157009a161c02080fd000e0eb431885950c6a0c7c1418f8101650106002809d00b20ffc02685950c6a141c03a83950d764034a498287008204340fa4041809a0164002809d07fe01d435d9493072a16548068287029e19f40fb8171096a136422f81b5008218d418f81451a22125427d81332b4e1eac595953d0f6a3fb4bfc4075800a016404e8157009a18c431680750731016608c809d000a18c43168059072a08cc3404059813a1254026809d012e1aec33e84e30c6a498c02080592b4e49dc464409d8c5a18c434186bb000a18c49d18f1500ba02160d38ffa809b0014316809d02ae02141ff80fd009a02cc1c98f2a809b027404283ff000a055c07e80830c6218b41c783930d0208c40264085800a18c4316808507261a02042c09d000a19f41198085009a04663858004809b125402640d58b2a161c14293b505cd02766ed80048013378c6e982951a810016aa380d50c6a002408c831f2a86001404e815506ad0466c53809d816607dc26c80d5316e0024ad386350646027415e80410d7603c60a7850313e227cc4fc953d13ea172485b409daa8e001426680d50c6218b4340800508060272076c21f1aed03ae0038e091c86349454c8dc481ab00241cb40858c6216342c385030c5a1844078868080b327a44fa89ef2a7a11b47194009800a001c1d686310b26161c042800901da055406a8f6b162a546402c82771f020e4429c40d580120e4400486310c5a035402c868081ab18c431686810a060014042800901da3cf40aa804108064d0472090e9106a230a00ec00707ba0f94710400980121aec00e404b800e0eb402485cd1099007600280eb07fe02147e540098c6218b4340800501da002420c85030a0a2f34707809f1c5236b400380370032584c0a38df8801303b4707800502aa161c07583ff0a0614145e680070c62163431689370bba159c02580531c520f74042801d01c6027c00286670a0a18b498286a5035a0c1c00480d481db021405940eb81d6021400383ad1ed602cc00e90e90082001c1d68f6b260a20d446c401d803a5562075c0ed000e0eb49a880eb010a140c2828005179a199c01b85071b5238946f195831c7e01241128df5028e4bb411095610eaa370412b8fe90685041618d81f481db021400383ad1ed6140c002858d0b0e19f430898972a6e08c40598e412ab243a40768dad09de38da076c5950b0e0a14c518aa6810b001424a86310c5a0214076805907221a02076c39f0d3e0014042845f09b212d4020814f01da140c9818a4d148628dc52d84f30cba19049e740ed9012203c36186c709e65d22042c6310c5a0214340839101d902660a0809881db03b431a8105022308a446441058c62141c31698b11b0903b626986350c6218b404286810b2a0c8c34f90550b2a161c14284310c6a0c8c6c380eb0b0e163430785030a0a00145e68007075a4d440208667006e014c2a5953d2ace548c69a93291aa502660a38d52810b001433e809909a6021204cc58d0b0e140cc5b82310c22625a042c041000a19f404285030a0a2f340888098816b165431a90548133001c6d68e371b8a358c6c98df9043e1dccb024085800a19f4026c0410cce18c431a862d1ad6358c6fc98a11635001605684d3015a0174002804d0c6a4e8c0f18231063e08b4a959488809b165431a800506b201749d1862d0c621a0c0208007075a164c2c38507010a03b41fb80b50a9204142258121009a0c0c18f8d9f013236946bc8beb08420d1c5b04099800e0eb42c985870896576c09c8099068e098c10f9569152101360908007009a04646d28d791a1a368a08cc25702420064098931b0e26028c0dd411180a663442ab4105810a001402e86350a0e517c069c31f314d02d604285950c6a00141ac80a32746141c05a80d306060c7c0fb90ab0209034e00285950c6a0d6404280b527461364299804124163ab40ed8a412676292205ac62d0c621a0c9d18605057a14cc02086350a06141ca2f8a411486280c522831f0b3a17044f785e30d6a3e944e0920b1491026602695db00e254ac0ae4085872e0016069862d0c621a0c1c8862d0c621a0c34f805d2746383c05180410cce001c2ca863501d6027c04c9055060e04440928085024200146d28dbd1be2362c6ef88ab12d902160208845108e02d404288ba822318d431686310d06165402e869f0132415418393a31c1e027c075804d014601043338007006e581c0a6811900864bb43aa8111009a001c01b804325dd053631a862d0c621a0c2ca805d0d3e026482a83072746383c04f80eb009a028c0208667000e00dc42292ed0eaa0444422804d0299044619f8d9a81330df402680eb00ba4e8c707809f0222199c28185052a5605cc6d38d67008a026425696351b4505cea95804d0082001c01b96ad02bb35bc2788d70822301741be8007006e028c020884525da1e7c28193a30cce1414a95814d2c6a04420a6c007006e4caa0a2cead13821efc70941399b7e13c46de4133800e34546da8a931c0d038e00c8d9901c6342a098c0072b5e572c6c54121abc2342a08ccd2d1a7a13c469f40eb803236940758d98822b117400341119b4e359c2638da2820b001c1d68d9d28063454abb8d82816b) (ReplayFast.packedGroup 6 0x28041b189ec812f30541b28aee81230b641cf40858caa613203ac0052a0d01762e185cf1455014e3178270809709e4b6e404786c641e2019c5d1078d00b62e881be804304ec38d401d85a641b200dc37d03d500662738ba480231764102400f808602aa004c2b310fd001e26d8b10800b006c38595470036001c1d68005001e2c52002c01b001200440598005000e007400c8d0b084a00b40424019800a012c00d8009002202cc010801d000e0fa401b8019008e295c04284251a4a204cac7909900660f640298d0702764bba023c0050322063c0008d14804300440048005001e43a404c80850042342c016c19900023672010c4ef031e3472007c01b001d007600d955880230014025801b0166633c0258009002236ac02580970462001400380091b4a107cab2801b0b2a18d42c3802d24620a144dd846f00020c7a008c01b000e00444708e33083e13bc50a4011812e08c410980050a06100c2b485dd003602cc0aa80211386559400c8007005a01742778dcf1be23474ac78047028e063c00e801080bb16542c3828521d20064003803711f62854553818f26a634740a383e5261601d2016c0050a0601742b440098096006c0028007075a02cc00498cf1ed50026025802d07fe0244a9680088123006c4098e408013006c690802d000e012c0598155001238fc1f48da9003200dc2838de307b202446fa8147013a01e411483831ba61774023932d04be095c0828e04813b006c05985870a0e14140f981f1024a0c6c46b40918036001c1d68f7b01a900b600d804b0166006c7178155001238fc6d48005000e140c016958f1c4a027423184211a42042c0488a29145a14dc513409d800e0e9400d8e2f1c7e0fa400c80050a06213c1d987250eda1e4436d847908ae35040d796211b1e218c690402d803638bc71f8005000e16342c3842f005a183c04c84211a42042c79e87ac813300145688503186e14dc61c4009803636a400c8005000e00dc28195650ad2008420180971bc617744e18213046237d46e98147008e026499693a7276a0a34ac880088133006c00383dd2b1e389204bc0050a39024600d800500021eb2042d597000a287203ac41f08f9017600d9305000e0eb47b5858d0126529c07b80212d2901661838830809702b400dd5470035010697b8568805b0014ab94021800a10e200dc01b034e551200dc021009600b400286350b0e18b4042805d0036482c35195433172182418f8a571c0e370cc4998d71a45006e02e802d010a0164010804b09b21254020850728be006caa24041857a01043048074810b0164010804b005a001c1d685030a0e14142698495010a5204a2f822f28fa049c4658ded15b5021631a80d280eb18d418f800514ae624c078405d8052008401686350a0e134c048945f063d0166010804b005a00142c3862d00b2017403a920b0d46550c7cd98b90c12569c52b89b71c0e370c1318d2280eb0174016802100b20af426c863500ea182493198b72b4e03c203ac05d005a0084025863500ea498cc5b95b101d501d631698b905c21bd202ec02d0042012cc5b8007075a4d4402c80050c6a140c19295a7105627dc4f889f3132614dc00c80991ac2370c0768df680b318d428380290326517c1924021805a0e3c01680050002012c010849504e60e44020c005000e0eb4aab95a314a10086020869f00960164016802105ca0172020c02d00ea134c0204075809600b403a805905ba017602e889b02a2551203ac391004101660028001009600b42c6858700ea134c02c81c114ad01d600280010b1a161c0e08007315a60dc139800514ae35846d58e331b22370c6a18df7105a010c10f877280b3001c6b08dab00b238ca025c02d000a18c431a85032b7e15a43bc832c805b00b4318804b02a60212025c04b0c5a00b404e809700ea4bdc90598b901c6562c0028495012e001c01b84d30122295c6f28e071c7637dc6918e271b221b5c44886db0c2901d6016804b013a025c24a85870b1a183c0028007075a140c051809f00ea00a46f48f392ba20c1c93e8d032806381c2a4884f1875028e2c3858d0c1e00146d58d9b1b4e37241f6409f8b0e16343078005000e295c6f28e331c76565436b8149108a35f204bc0050b1a161c000869f012d0276025802d000a140c2b49813314d012e016804b02a618c4042404b80960e5a03ac0052bb2577c217404d884e27141b38a5a809700b424a802d009a0014000858d0b0e12f4307958b00ea62e426980e3014604540038037075a165431a90550636012c04f92ef1b6101d61be98a6809b00140008007075a140c2b48a571bca36ac36b8df7028e01349a8958b2105013600c8007006e58646ba92ef008606c46a1402d80ea00b42c3862d0d46482c35c80050a0615a408880b4805b01d434f800500ba16342c3804d216200cc306802d0195013634f80050002013203ac05d021a00142c68587023201d408680050a0615a40d186bd1ac6364c04e817d1c1104668589260822318d4283926303e9043603a8396816b00142ca86350b0e0c94141802914ae37947038dc328ba096c4db407580ba01d40028001016a00ccaa240b5813a001435e409d800a16342c380978c1a561203ac00500ba100cc25822d0a0615a4019948880430014010958480b3348c1988d90809b140c2b495848083))) (q (ReplayFast.packedGroup 6 0x324081400f87fe0fec1fa836a8017002c09090468017002c84d81a72012041c03e8079228e084c0408013001e3ec49c940138016426c0d39009020e451c109808124c2199c007d009027a58a2005c013001e040403c8081001610fc923877b07ad002e0108f4f01b6004c007802f22de10641098d4d09e245dc8b9844122c60f9424a800b1f8d00868a381470026003c08082132c0e009c8b7802100b25642010c0e9086e10d48bb802122c613bc01b83e5108a4caa02cc101010203ac2ec83d6804f023421980f3021a5a02009c00f083205648a38ed10026426c19381470db1004e7688089228e084c0d39009027a041c050400f8202451c03c808100b23d3c00984852136051c0ac821300f202048b78135004e426c7688327001d004e02c8f4f07aa040403c8081034e402408380131da2009e05e802707a1004e8a3801301b200c48a381a7201204f4080821300d204d61f2817c80b305640809147042658844aa8ed122de00c473a81352136069c8048045027a041c44a86fb0dfe1c1cb2392ed00b2458c1f59177092245ca09ac10112aa45bcb108ed1042606c480481352c8104860d18184820326ac080410389323f1a080c1850202068c8234101a2d206a47a79009020e451c44a86ff0dd25834009c01322dd016682381830112061a011c1a91641004e0d1808100263b4401181a72012411c083813d042603f409687010df61d5c390872506760c1c21681ff083210fc219843b04ae458c1cc827b024243c46c081e50bde45e2011c1a720123f1c0bf944a8027008c0d39009027a084c03e808101fa01648bc8231138644940099047020e0224050c12d0e021bec3ab870706760c1c01481608027069c80481a11e9e455c1868013060e60d202cc0310426069c80480a1208e06847a780d900b23f1c80e818b289501660d39009008a1264c1a805922e5028605081a72012041c0ac8251112a45cc37d84990de23f1c14f83a68047084c04081a72012458c011917907d2040401483070206411c0bf81831abe45dc24a9392820700c40d39009027a01140d08f4f01b257fa080c3e90062069c804813d04260114081818f208e06847a7818d01b2512caff81011f8e0c1c81c418f834e4024083818da0120944a259173092a3f1a081c1a7201204f48bb8d9501b206a47a7402380fa020407e89c3224a069c8048023020e040c8238fc7034260d47a79157060e004a011c1a7201201f404080fd1386449411890f1027a084c09687010e521d5c10a963d06760a347e383070252008c8ab829b2d023d3a0bfd0471f8e05fc14f827f22ed062e1838028830f05848234185aefe426a0c0c401138505f6190916282f358840759606804345dc0bc9047004206b48044021836a0e2c8bb8179208e06448a8914700520c6c45390f1060e063c768817d1e9e036c8a38147067600843a982570e2a5b6c6a681c282fb62ccb038029035643c412b83070042402209ac3df07ca45a49e09162801f021c02180e10062003c995409d826a02720bdd3132762230a055c5ad029e5acc133407386be1072037ccd905cd015e5098057186600a4c248bc706d230ac0398c1b186a0c1417a81131861015e0fb8c31186a195402b86b9185e4b9c40687b5307e2a94509802900de2f1c9e98b1d08a2151c616406f942600a41bf830703ee30c461a86551856015c35c8c2f25ce2034398983f154a168c1b2823b12b2076c13382bd00de120c1cb81a7034602aa02bc057246a2a9202bc17b185e07dc6188a1304ae05f4a0d837f0b0a30b42a38379178e0d944ac91b90606015ca37856882fb00a4509417b942605cec098028826f4c0ca6740918abe4b9409b847f038e02420b8c4fd0a8e4a920aec9e513b227440ae835d02e2277c0b989b506ce0d7c4f189cf03ee278432a817b12b105ce0ae89d102e6273c1b1983f13c505ce0b889df13ca29dc0b9817d13c207dc4f1876113ad05f60b889df13ca276432a888502f7076c4ed89d702eb12e421141738ca227940b889df0b8605741ae84d919b2278c4ed82f514f6028c4ee80ad110627820b8c171140e278a0b8c17113b205740b989e110121b0c1ae89d127ea0d9c1b189d3136a273c170801b00da0e5c0cf92f082e70d744e881f70d76278c1cc836705c226d20b8c9e513ae4e5c4ea415d93ca05748ff817113c23bd44ea417182e2277c4f28a7703ee278c4ed85a513ae5edc2e489b113b905c60ae91ff13ca30044eb415d8f621f9c3fb94ed13c627940fb89e10caa19342728a0713be5f9c4ed400380060e12009c13d04da0a6c3a786f90da6004c44a40aba2fa414c8a581fb201d025e055809682a3028c014414f8b5a4dd20a6c085147e1964533403d9dca00f204ec09d0a15019e31d950a800b00140334145800a09a20a0c00510a504e6002824a8267001494c4131800a17f2093c0050a8501ee002807a824b00148754121800a3c4a08cc00504f90456002880682270014a29409b800a026a088c0052491043600296b8821700141534105800a585207bc005022503c6002951281db001491440eb800a4aaa071c00529910186002806081ab00149b340d3800a49ea065c0050b3102d600286368167167cbfc40ad8d564c0c32e8a3681570da41b88a9c8147001441d409f8b5a16ac4dd409d8c0e26e41b189b68133) (q (ReplayFast.packedGroup 6 0x28bc0c68149145e0204c1f89bc810302dc4ff8a310336063c2d0808103320572040c387058202020ccca31031e16840cc97f904ca1f4a05bca310caa0524517818f0b4233744de8377032202da0cdc5c314610666299853d03273fe45144191858202820a4ca230b4228c40c7865d0142300440687b50166089440786c7107220dc51284db007e13cc0738149096e4bba0c7c419156d06360fb8a2c830b28443648a1882434e5c07640af9ff2296a04cc5331ff261ea033c09902da283c0ac84b90cb2019c1ad87ef0fd21ed490a86c327ea20bc51089cd09c6104452a965714624ddcb82835d2ef2298a033c66714aa621c33285a500ce14cc7fc815d024e27ec04c815902da04845074099a5e20262033c5a50d2212e432c835b00ce1fa426c86c3007229ec2ac9376813328840578a3080f728fc0768a39140e03b451c8a3d030a16cc0c682e100f61aec9848a23146e173c32d86ab10121b0c0c7809926ee28d20c7c6bb05c261d203dc18d01da28e40c285b3147a280451d863b05ae05741c382fb101a20249a186c3069227b41be82f5110a28d40ed84fd0b4a220c9ed850f2fd628dc26c83ad080e175403d844e831b26fc5008a3d06ce03b451c81850b66063451d863b029e1fdc8ff8ef5144506361b3806905b21aec9a385650ace04341cf4185947a280402b8a3509fa19040c289bf04760d9c0a787ff10e6288a0c2c0ed1472015c0c6815d05a616d42eb97d316da5b4410182092c420df40f98184831b28d432080ed147228041c38999137e16d4170818d14761aec9848a37259a28ca0c6c5ab14021e544f68999137e0e1c51a864105f62214406880903b64d0cbf986c30a1e106c9cd40ed805e02b602d88090d862034056815d031e28f407689ed1bba0d74907809881db016c40680ad02ba063c51e859f0b864f4c17a8a0101da26fc1b3965d032103b602d880d015a05740c78a3d2ec628dc5118cfd146902b602d880d0f6a170c0568a0101da0dec4df82c12ff65d3402b40ed947a016c40486c3015a280440687b519ba26fc228921b13da194403a80ed176502b62e18387047a02b451e859f0f2a4a144f6835d05ea28d40ab8190815b0e1c02d880d0f6a02b44df85a30582016451140ad83ee28ec49e80572f9a28d202dd70900b605741c38a0125ce05a4042405b8b8602b4973818d1ff247e41078617010a28f451185330782421c233805b146a27b402b85bd249607844df4191822628ea0c6ca231dea06320c7c18f146e06443da94f100ae24f40c989be831f1ed40c78ff915ae015a0c9ca230b46602c0c8c53d0319063e3da893d137e168c511981d1ff106360fb8a3a830f136c2b9846d0b42170c3d387d309e613dc2f385e107de052407382252875061616982432ef905fe02c8a3082fb07dc013417b8a8e352205cc0b91eea13bc7994175849a0b12076c66501d9058e231856b090e13ca08ec11d025d03ae33180d525e20c0417f816b01d50586293817481570d9c11d80aa82af16742a382f511025e720a3d30128c64c0a09bc5331ff2057209aca2113fa26ec4cc8a1e81c7198c7b382fd01c6502a097c5d10d61048e3288122824308f4023411f908605ea048c84301210436421892c820b210c137410390861512080c84308fd03ce4218f8e81d7210c20740d9908608ca067c84311e9032e42188ee8193210c47440bd90862392041c843010502e627684eb1e6102862e18ffc811b300409b4081930e230203ed21f0d5501a62d6828f02b9016e157878f0f9d01662e297fc80a35bcc05c97fa809f16ec12280ca805716ac2e7868b09b64e743ff87f70f061e348ff924527061e1c355867f0532187cbc04027805227da011c02d02b9008600092e0801f047c290400b830a069c80481a3208e041c01181a7201206a40d1904722ae003c0109125004e45cc0ab8f4f05360ac4045800b2bca221c06780d71f3a3b4447b916f22d20ffc244961f079258dc9b988a0804f3d3c14d813f095a51e48b487010dfe1ca437495e500b63e74100916f0a225a7a010c021051a013c0d390090346411c08381a91e9e002c013802b22e658dc7688023110d00ae0138021001e069c80484ad22d2083c1eb402780420a3400781a72012068c823810703523d3c0139173027e12b48b483f322de3e74b1c40278352068c8238f4f034e402408383ff07ea45bc8b4960d00471b9c37e8895228d00860d48f4f0346411c005802122e6009c10885110cca00ac1ff83fb07ea008a015c157034e402426794e700a1009e010917302ae069c80481a3208e041c0d48f4f008a00ac0e581cf21e200d41068bcd22d2009c26794e70cc6014608280291fa9009e04583ff07f645bc8b1960d074a4e82011d16922de458c1d2900a8043068c82381a72012041c09f828b001e069c80484ad22d200848bc813f0346411c0d48f4f00164f048b1802307e645bc0fe8227228d008e0838023042204b437d870714f600a44ad4023805608341e9402187ee0b8c291852a802700a4531400f834e40240d19047020e003c8b9812f0df61c1c0d48f4f0116455c5fd816300520d1ca73800122a1003e0d1915703523d3c0058157001e004c07e80831aca4494158829b1131004e0d181a9001e002c00980511259004e0d4916f1f3a069c80481a31e9e45a41b5802307be) (ReplayFast.packedGroup 6 0x7c8a880bd237257e4883822f01060fe41f991a3235200dc1d280650436005c28891310396084200fc081202a04fc374800f001646bc07e8153008a5a1c898818123720fbc11295e7059e468c3e18ee68017003c040901500c6416400f80d701f603bc07a800b1ec23b9c02a91b3027e0fac038845723524f048d180890df61bfc98d86e9059e582415f95e48113018c82c80552366020480a813f28f101c60408bb1202901560319059001e007c07780f51c3a3b9c7b0845f093212548d18b4f236e531c0c1845712be46a41d19624803f007c24a91b700e23d8406f806320b2022c00f8081202a12648d180551dce060cb0d948b12b5015600781cd2cad007e00f80552366020480a813f00c64164083849d234601c47b081fd051501c60d4800e803f01548d9806320b2003c0a98081202a084c24e91a300e246e445991a9003e021e0d48f6080e3089c8c0405588be015401740638346003e00790b300e246cc0aa8499092a468c8db802f09de46bc07c806307d20f748dc886f2351018e03891b302aa003c8598495236e00bc27791af01f20ffc04182130932468c01b80870102405409d804500c61dac04484192c8a0ecc8d483a32c2d022603891b3216612548db802f09de46bc1ff952d001d01c603891a32166127404c91b680e342cc043808922a201c404a9180810f03a404391ae812b003c10f8219220e44c413a9264811342cc073807104464602038c4b5001e020480a90b302760114af386ff005e13b49c691b72d12416413f810707e614848d4400f81024054859813b1dce038404a8495093a46cc8d183e7005e4e34054905902ee041c0448071001e46a2038c00b2d3e01c411282172372148c8984071810201c480a4089812a1254017938d236612748d183e721663b9c0708081202a04ec02280ff011212b48d483f312f20f4424291b90746460420c82271a25022677380a920b202248598081202a041c0bb8fe70df61c1c0af834500f502a62698095a16646dc0548499234642cc8db8ee7084a06540409015015e41640838089291a0252057d0b301c2020480a813b035e02c47b040a9a3660266276802e810f039c07080db22a23b9c7b096212b2210cc21f810a8103069c1cd407d827a4602037c43b07f203e405f40658a421c0c25683ce80b7199406940498f4a1ddc32897e6802b16840c78081008600540248a6914ca195402d8a0d00ca057403797f90fa647fc090406f8a6614f40574065802a010c0248a6501020194529405b99ba0bf44e5928703220572024c05b002a0204037804900fa009c321802b15a101f602d806f002a02040c78a3b240a29ec52c4049802a01bc42e885900b602040c7807d0ca20bd405a865315a2171402494e9030d01f6037805b002a0204013921b0fee47fc9cb8a3a80df016c021806f010e02640d2807c8133136c2b9408780b6063c04c8a7b010d026677a8080810f203440487b50d8602cc9fa853d148501be02d8081031e1684043806f06ba29ec17a80ed272e48140638a4c810f01f4040805b0c76095c015804319ba3c0a03ec05b010201be2e285a12cb9016e00a8a67300e005453380810b425c2c3ea86c327ea292a00ac043010217140c7806f00b612d400a802f09b601f430b937c802b1a2c20485c50b42292c2628a3f02c602649be84f3002a29741e086190f5614cc33093c30f8a1e343da80b680b701bc040818f00b6292c04c8087147d026620485c508b21e243618098810f292c1e48a5d010e1ffc04cc7f514a9021e33086490b8a16843da81c50bc1016e0378081031e016c01780498b4219740509397101a1ed40598225081217143c6845b01ba11641e180490f06246440486c309b601f43fa886d0976039202dc06f107e20f4519805b23fe061a037c18f0102010c20c85dd090629a434684090b8a168451e865d18024814050880d1012296c3c687b50cc2043c22d85d902ba0a4414b8e0d2401010e02181f70102063c20c85dd00de120c533802f14a260fc32684fd09ca47ec2c2858909ae01ac043880d180228ea043c9c90d1a10242e285a10f1a1ed4bcf92c908b60164a788a0b02ba031415e88ad17664f4c0ba81ee80df063c04081f7008610642ee848300de00bc0438081005e16840c785c50e120eb42a38015096a05ba043c4090b8a168452a8849109a195477a8827113e203405084bf0982039c3c1878d0f6a21b422c94f1105215449dd406f805e10242e285a108321364326982523f61614043806f14aa195477a8093101a02843c687b5115a1164a789265078214cc2968bb2810f10242e285a12d7a203477a923d139a283c11d868f02e1010e272837f07020ddc0fb80810086282c533802710ba21644e485c5029a1aac1518a50808710642ee848303ee02040c7802f06ee0e041bf8099081217142d08043141e2734347823b02e22952021c4090b8a168434686551dea0284406880b1012203c15e87830f1a1ed4b5e87990f4a1b1c48c845b08b25fe4062804301ba15442a78149216a1b2c36d8725105210ac04380a90582096412e815d240236eca9082b08293195426084f9109604ec30d84b101d9026620485c50b4247ac7168e31072246348b680991dea209c406866b0bc902662ee8a0f139a08ec160920102ba1f5404c85e0816f0a440ae40818292)))) (q (q (ReplayFast.packedGroup 6 0x297c0218a1c801b014400681f70316009c1bf80410d72297c5689849024e194c332806108da0ab401e8bef084e48145f0403d88da168401e82bd014100f626e8397036a069ca26803f007a2b1a030c1f70316009c0288061055a2ab2030c1f700821ae452f800d00a2062c013837f00ae30044068731024e199462784ff30922f444ac81db0b86168c1b2823b2fd2099c20382bd072e1394b2b405183ee062cc0c8026801b07dc0c58027303207dc0c5802706fe00340ac8188801b07dc02086b914be2b4462e846d247a305c0c5802706fe00341568c5d15e20d9405390532d423a2a006c1f700821ae452f8ad118ba13740c5802706fe19444ac81270cca33dc2e081ad0656250402884e5034601ac0064051808207dc91e8c170316009c1bf86b914be2b44146838d0ece1d4c1568c5d2d922bc41b280a704763b4c028822306790106020804783ee0082020c1f7140e010452f403d86ca029c73e8ed3007a3b0a020c0152712287201ec13d0a2500aebc587ba800f001c015403b82aa040a00cc0031441004600189cb09b626ea005c02900c9001600f801b0009000e00192f102b205b40d689cd137a26fc4dc800b138e62341dd80c90272057491b808b06ba0202005c003139a138c4de8411137e4e5c40687b50f824bc40b689b9035e059c0b5802f05ce05642ce80752d52602c02c89c9138a14cc15e86490cc20354175811d02ba082c23d8011093e04149e08fb30081000e978841109c6002cc46802f00324e24001803b089a1204b2b816d02060e1455480ce807710ecb3190fa800762349788499035a00649c483bb09c610440b6816b035e032409c803b00de00f493281d501e202246848003098500f60ae8045059a03c41b7403ba5e2138c226966101120ae200cc02f311a0ef41dd92f10822138cb2b816b035e06b4064813902ba00ec01e844d2cc2032c00c403d88223934098403b8b66104401d844d024a303c0ea81d10e86018401e804709da0a6c62a40619ed213b418e4047807a13b46e58f4a80770514b4782b50cf20a5c05c8b6a8033018433a82b880174bc40ac803b0b460064a7d807700161af4a71809714a6281411d80470133028c03240978226168c175809714d2283c32090a6812f0bac04b823b069e4a444088c0100f5025e2e18a0d013201fe32e807a80ef53ec271809729c655c404e8077014601fa04bd4fb29c6259a03fca0b06ce299203bc65502465e7200cc03b09c6538c04b80a5302e193497881670e5e006409484cf0949006603b807f2cc20062052c4e329c600bc9788411070a1af453d85691766595c0d6902323ea4384a2584ef09da3fc48f698cf23e5025e0fb80a3070900ee978816d141206b451c8a6300ba00ec0328651012e606453085ad2cba0bd49598a5e813316a4c3f409786ba540c007403b8476197442b885525e205641af807305da0d3c3af875d149e4d0c39887490b520784906942b0e8e00ec9c2985707d2089c0a193a6812b18ec40588090f4a1b0c9fa83b680cb00bc03289f902fa01944fc89eb13f6281c4f8807513e9022e97894fb02b20d7416f406593da27ac4fd802f272e2024361806513d21fd44f8406580ca19044f8406580ca16944f84065882227ec4f5939710121b0c03286910b9e5edc349835d09b2538cb2b9779013901964fa801513d2538c03240759dea4a9cb82406593d627d4017869100ca02744f889e713d6119c4fd801513d233f432089f324960574097838710121f7c361802700ea5eb2032c9fb0b3e173c4f6806513e101d626d89e925e2056426c86630c92044c03a80f705d6279c39781af023a057416a8089094a611c940952b0dba15b2044c6490cc6014c69580ea810f287c00a8a608107198ca1b8053175501161c2804480fb1aec00f807d0106611c842810c8107007c31c407d8d76198c2b38f6680cb1904bdb400f801e19ca031c63d223d014e0aa814080970e6400d839a8083132c2668082803f1aec331811e8037069c1ca838f00160af400d80290ca20104195926d29ce25640fc86650456250416c82d105520aac0328097001e007c02584270a7a5c6494d87d71016146c60085a30b3e2b22025c36906ca2b245728c0125725c62020c38f06a64f6417b95dd063d006e0d38395071e002c0de8d4f0656014c00d81f70d464e6497b922300c60ec493b804b08ee35cc14686dd00822ecc88d8f7f13123c1a029c353241e11a200dc1a7037a0cac0178395071e002c03e808705c2006c2ac8b2b01160844332832f00a60222045cb2b1042022677b807b09726144b05401b803601b2043c38f01030ec404e407d834e0cac1ca838f00160b44932809d071e2562038d80714cd019611792650576018a029c0530c5e18cc06c868080c70e3c1ca923325ee0ba202ac0d11335011604e800a806f18ac812401f853a2a841b48af2801f003c1b4836515d5003e54d83711821002e0058fdd01024054007800b1fba0204a259014801f00a418380a48017003c00581a320b1002e0409015020e002c03e812c80171c043ab801f2366003c00591af01fa054c1ff80830426020480a807d2c02199c1a09180803f003c043801f01ba454400591af001e054c05e91b90e021d5cb4d9180803f022c0409015027e1bfc37486fb020e003c00591af01fa054c02295e5051a) (q (ReplayFast.packedGroup 6 0x16c48d402d802e00840608045001202f405280d506320122010c02d006600ec004823b002e0d9c2d6814f0ffe1cc40188041003200ec0208a6310d600bc0108a3080830d9c01ac14f0fee47fc2d6865d0f2e30045154033809e00b601d80090122005c05280c30cce300404b804705460262004c017005e02dc4e389cd0b3e300401a800908da15cc48d89c90082027200bc02f007601f40a6804d00d2030c04b8091016e02f425c802d0006029c00b815d006614cc33687e723fe4e5c054403380fa02f47fc8062802f16bc25c83870ba2255c039948501c200cc1f0880b0c4e0bcc17887e7081610343cc9301002e1f34113805e805b12e430d861d0c7e00b4032815d063202bc981880b0f3212bc1e480a880d3013403e814d005e00ec03f8a67139201a404a864300ca0c6452c85c91f3e016e001805a812b16b403e8797145901fe026807d029a00bc01d8011097218ec001809f051e54449ba879702ba17243fe87a506b614cc0c9404d80fa05342ee802f0076035c04e807f06ce2724411881f1eee002401a863b279e209c27984f5012a29ec981804c80c702bc031804680ff00bc03e80bd013a035c023806314f602ba031c63d0a6e051a00cc0c5003100362cf800c80b7136c50e40538c86037a01dc02f141e27fc058803b13fa01fc2e786ab10121b0c3fa8a04807701fc01d404f8c86026201dc9ff0b9e1aac4068809101e1ed436186c713fe02c405d803b140a282c2d2937706ba013c504846719fa602c02c84270a660af43308685096a504427c404f86ba000c01d8a0b0822138cb2b90b8807702c402788090d8600ec9bb8a048077013c01d88090d8602c431d80e930f1013e77a89fe807702c401d85a5140900ee50480b10c7601ec20884b90b66195405d835d0006138c97882d7140a05742e892b1101a202c9a187a50ce2018c21385d50222013c04d803b00ca0c24287805b0cca0eb408280b500a636da01dc2f5063e498c08c81ed00760404a5540e986ba199c2ee80c10095035605780b30a7a245c054404982ba195412b80e90162005406a84e3140a5ad42a389e708a201243eb40e9858226641c381e9008d039e16082570b8e0364048817b14a902e605c8a3a81cb612401440e1847a0e1c2e886ac817300bc01480b909be039440486c301c1039665d930314f632b2070d3db1949037e9ce921b006903764e6809100ca50acb5a813680e301c43fb80672496057466e80db80ca1d6c50780d305da5fb4bb4407194c6024432098790006538c06980678146053453180db02ba01c4533837d060e02442d2864110d6219c18c888505ea29740ed89910b82019a06dc07114ce0df418380910b4a190443588670b8e221417a81db1322019e21188710b7a1f5c0a583eb17ed0046048806714cd00260048010808b002402240d980125b5206bc0092ae1021e004808681ab002409a409d80120272026c0090099034e004973881a3002470840cf80122caa007c009001d032e0048d328193002407940c780123bda062c0090989030e00488608183002435e40bf801233ba05ec00914c902e60048cb8816f00244e540b3801228f2058c009141902be0048a5a8153002451740a78012287a052c00914c1025e0048864812700245dd4091801229a2047c0091979022e0048cf88113002465a40818012323203cc00916ad01de0048c9480eb002467f406f80122bca035c009182101860048cf080af00241c2405180122f0a023c00914a500ee0a9803a8087284400a8a2a806b000c4dd4031806a00c4135881e8083203440787b50d8e5fe427985332e6500fe6458aec804f0004001402589be1a62010c59f0d26200436387ff0f6a119c02c980b308a13dc11283ef09765f7a006c5a5149d00260cb8029008200240ae8025001a008432a80273026019401f89bb008601cc4fe4043a57e009a01fc4e1004f00940068a1b004e151c50b4027801a00840128a1b001205742e88655307e26eca70845080130094010800d0082009c4dd83812ec60b44004808f143228440fc8a1b0a7a622c77a402780420094020800d007e019431f802f004e1ae42d897c9012214cc50c814700ad009e020802514360104012800d004200bc01f806510664bec4fe8a170b860d7c176863f03c221ec2a380270c5216f419b888d021211d42398de6808324f4001403fb032604c1bf800d0042009450d8157142d009691e8a070042010c006805d1456293c5048ef509fa2034bcf983f138d0086012803f0086008201fca0714c600960178173004900f607e9420804b139401e923d004a304c1b282570042137420c80412d4200fc72591ac808300f491e802518260d9401080a709ba3b8c01fc37f00510096010803d014e095c26e8419001a07dc2368041007e011c01289852d42587c4be8efe804b3bec88a80c3018201e401281f0808f011c34f869d29f901060ed9415005100f6c1f803c807f168431e85470b7a5f5c2bd87b8807b00a41bf8021007a11b420c84e50312024c0d184831d0100f6c1f8aec804300f4625803f0d724e2451081f7007e1ae4010403f807a2884014803d18b200340fb837f1882256453d81db02c2015a01ec5b709d2046c32780290005009e176820704760d7cbc4400d804e00340fb983f1391009e12b800d000600340fb80410d72) (ReplayFast.packedGroup 5 0x1400340098016000400480910012002c009800100320054650835d0c7661e43ff87b500420af40bf40198002299a00ac02f0016002400080108027000453140098016004c0048001014a297c31d800106ba28e401a89c68027002c00082bd06ba170c0178009000e0534065837300ca1aac050880908ce1b0c6ee80a88017004c1c8835d01c60094014800b00ae00ec17682d10045004e017801d0cc2004c012802d00120e4400d8015017e01bc0288bcb0a663d9a00ac021057a00643ea80590062320402c8015172100c602c8abe802b190400a402d804a00a4009801d06ba00ec52a809106ea4ddc3ff934301b900961c8837d0105007600e80138146004a00ec01d0043167c2d1806f06fa00a4048401d857a007402c8c811c2e4bfc644401d8fae1f5494d80190116034404787f300ed0066361835d0e3e00940048018802b0784055400d82da001a004c3750a02001e03d8007001200440174009800e003435d8a63005e02440048a31002a17142338a2114aa01c40338a5d00ca034c066400d800e0244004803b00fa198c00b8a6300960194b2f87ff0f82003452e865f0b824c4c7b393b1019214cc1cf8519034e31d2006c00700fa298c048803b0012005c032965f0fee034cbb1815d14aa08f42e380db0d2a28842048a30800f00ec003807d003a008417a806500ba0d8c321800d2f6d00860898006803b00ec00e8009000e019432e802111920cac01b82ff025654ac0d3802d02ba0e1c20e835d072e015416d81f2805b01f405285c32ec602a40578917079214cc3128ede80430194176807d014a19740fc802d06ba5214010815c805b07e403285c30cc630044068739005a0e5c0e381a71ff649dc02a8f2f2d0a0a041c3815d048605e415b402d857a0b44604815c803b028c003c65d0076001c0ae83870ba24a8c40786c71012485411e8009005e00742da82e1005a019420e942706a20d74063815909724bc40538397036a13e423180a8805b0df49ea8e0300d9007632e800702ba002406080170076019420e80cf01d2031a00bc37d0095001e004824305a2005c2da85d7003a001c032837d022a5dba003c02d002e00bc004803b2ec6190c1b182430cba001c51485c9026654442d58a10800f190cbe981f9272e001c40687c105ae0612016c009002e5f4c0fc802181525d8c19980ae802f002401d805d01824ac440486c3004201940169763002d00b600694e4804361f40044017814a035405e40038006029a004c02f002e0024010814d01820114016809101b200645338a630972039c17c815d063261ea016c0210012005c017803b005a0d9c020863b14be))) (q (ReplayFast.packedGroup 4 0x17440ae8515041e28a200cc00710121b0c00c801bb092019200cc00719ba014c017401380220024009401780120046008815b000d0046003984900ca004401780ad18022024361877f002e001a008c007147e00bc00c80e3002100660039849001605a400e4017a9c6007a007c1130015003600d8017001e003400c83932da1007601480068033007400b803d0031002603e8008803f17740434005800a002200ec24700110066a5a8008802f0b5c004400f8bae0022006c5b50013006401782f53092002453d8113024e001c52f80c1001a137c00b801500960ca40078027091a06d43fb880123fe1c3c00e81170055007600484df033a00fc3a0808d18cd0066014800702da00640b28a5e8033002431d802f000e28e425c94e314364df40214009814a01d4044865d0032002403c80e500d61f2c04982f514f6044c4a0800112b100660528029001b0bd4464832b034e030400a4009814a0024060800100950026044800906320184843807503f2147c1e48080801300a4052400580120064002800c803300149018006802b012c004839e8017177406040098016005400482d905c2007c002839100360af41ae9425005e01940ae85d1010a1aac40688090e621b0c02980b704724e1402340158012007c0028013805e004451f400b8012) (q (ReplayFast.packedGroup 2 0x198c093801c800f0544005800680130bd4007400780120002001c0070026005c00180130022002405e802f016612e4048803901521364413401799ba001a009c00719ba00644df801306da006a009c007002e337400c89bf0b5a02e431d8013010a1e5c5114019800e0044002801300324ac498193970b7e) (ReplayFast.packedGroup 1 0x600040148959000a069c02594e70656002c0e7806d001a0ec2002c001005200541cb800900090006003800101c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39036 : (runProg 6 (evenMask 217) (s39036,get4 s39036 0) p39036).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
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
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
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
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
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
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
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
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6005 := (m.poolC false [5, 39] [48] 0 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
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
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 39] [48] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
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
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6659 := (m.poolC false [39, 45] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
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
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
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
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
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
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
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
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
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
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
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
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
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
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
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
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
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
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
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
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h64 h78 h79 h91 h92 h96 h106 h109 h111 h114
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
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
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s39036 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3878,Z7198,(R u1 Z4 1)⟩,⟨(R Z942 u27 27),(R (R Z4817 u78 78) u107 107),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u68 Z1863 68),(R Z5572 u114 114),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2901,Z6546,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z173 68),Z4174,(R Z7410 u64 64),(R u68 Z173 68)⟩,⟨Z1123,(R Z5077 u103 103),Z1123,Z1123⟩,⟨Z2072,(R (R (R Z5742 u103 103) u114 114) u127 127),Z2072,Z2072⟩,⟨(R Z3100 u92 92),Z6764,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z387,Z4498,Z7525,Z387⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5204,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5872 u127 127),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3428,(R Z6877 u64 64),Z3428,Z3428⟩⟩,⟨⟨Z660,(R (R Z4691 u114 114) u127 127),(R (R Z7696 u64 64) u92 92),Z660⟩,⟨(R u96 Z1541 96),(R Z5362 u127 127),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u53 Z2735 53),(R Z6250 u92 92),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3672,Z7038,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3978 u78 78),(R Z7289 u64 64),(R u65 Z26 65)⟩,⟨(R u4 Z986 4),(R (R Z4848 u78 78) u127 127),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1937,(R Z5658 u103 103),Z1937,Z1937⟩,⟨(R u57 Z2921 57),Z6630,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z228,Z4236,(R Z7439 u92 92),Z228⟩,⟨Z1152,(R Z5114 u127 127),Z1152,Z1152⟩,⟨(R u106 (R Z2183 u105 105) 106),(R (R (R Z5801 u107 107) u112 112) u127 127),(R u106 (R Z2183 u105 105) 106),(R u106 (R Z2183 u105 105) 106)⟩,⟨(R Z3205 u125 125),Z6783,(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4537 u103 103),Z7574,(R Z466 u42 42)⟩,⟨(R Z1337 u92 92),(R Z5252 u114 114),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2647,Z6014,Z2647,Z2647⟩,⟨Z3495,Z6917,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z733 79),Z4721,(R Z7739 u95 95),(R u79 Z733 79)⟩,⟨(R u96 (R Z1658 u92 92) 96),(R Z5398 u112 112),(R u96 (R Z1658 u92 92) 96),(R u96 (R Z1658 u92 92) 96)⟩,⟨(R u53 Z2756 53),Z6318,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3730,Z7070,Z3730,Z3730⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4016 u78 78) u107 107),Z7337,Z88⟩,⟨(R u53 Z1043 53),(R (R (R Z4883 u78 78) u112 112) u114 114),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1968,(R (R Z5692 u112 112) u127 127),Z1968,Z1968⟩,⟨(R u57 Z2951 57),(R Z6698 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4291 u114 114),(R (R Z7460 u64 64) u95 95),(R Z279 u78 78)⟩,⟨Z1186,(R (R Z5158 u107 107) u112 112),Z1186,Z1186⟩,⟨Z2261,(R (R Z5839 u112 112) u114 114),Z2261,Z2261⟩,⟨Z3319,(R Z6818 u92 92),Z3319,Z3319⟩⟩,⟨⟨(R u4 Z557 4),(R Z4606 u107 107),(R Z7638 u92 92),(R u4 Z557 4)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z5284 u107 107) u127 127),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2673,Z6086,Z2673,Z2673⟩,⟨Z3548,Z6966,Z3548,Z3548⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R (R Z4761 u78 78) u112 112),(R Z7782 u95 95),(R (R Z782 u15 15) u32 32)⟩,⟨Z1765,(R Z5416 u127 127),Z1765,Z1765⟩,⟨(R u53 Z2807 53),Z6386,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3789,(R Z7098 u95 95),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4041 u78 78),Z7371,(R u4 Z157 4)⟩,⟨Z1092,(R Z4899 u78 78),Z1092,Z1092⟩,⟨Z2031,(R (R (R Z5718 u103 103) u107 107) u112 112),Z2031,Z2031⟩,⟨(R u121 Z3027 121),Z6735,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4398 u114 114),(R Z7488 u64 64),(R u4 Z345 4)⟩,⟨(R u96 Z1223 96),Z5183,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2368,(R Z5855 u114 114),Z2368,Z2368⟩,⟨Z3380,Z6843,Z3380,Z3380⟩⟩,⟨⟨(R (R Z621 u15 15) u45 45),(R Z4667 u112 112),Z7665,(R (R Z621 u15 15) u45 45)⟩,⟨Z1506,Z5328,Z1506,Z1506⟩,⟨Z2700,Z6162,Z2700,Z2700⟩,⟨Z3596,(R Z7000 u64 64),Z3596,Z3596⟩⟩,⟨⟨Z882,(R Z4781 u78 78),(R Z7829 u64 64),Z882⟩,⟨(R u4 Z1827 4),(R Z5539 u103 103),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2880 u64 64),Z6474,(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨Z3837,(R Z7141 u95 95),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3882,(R Z7237 u64 64),(R u1 Z10 1)⟩,⟨(R u91 Z954 91),(R Z4822 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u53 Z1874 53),Z5578,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2905,(R Z6566 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u1 Z180 1),(R Z4186 u127 127),Z7418,(R u1 Z180 1)⟩,⟨Z1127,Z5084,Z1127,Z1127⟩,⟨(R (R Z2081 u103 103) u112 112),(R (R Z5746 u103 103) u127 127),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R Z3104 u92 92),(R Z6768 u92 92),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R u1 Z405 1),Z4505,(R Z7534 u95 95),(R u1 Z405 1)⟩,⟨Z1299,Z5223,Z1299,Z1299⟩,⟨Z2576,Z5966,Z2576,Z2576⟩,⟨Z3445,Z6886,Z3445,Z3445⟩⟩,⟨⟨Z664,Z4697,(R (R Z7711 u64 64) u92 92),Z664⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),(R Z5368 u103 103),(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨(R u117 Z2740 117),Z6269,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3682,Z7053,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3986 u78 78),(R Z7296 u92 92),(R u65 Z31 65)⟩,⟨(R u68 Z999 68),(R (R Z4854 u78 78) u103 103),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1946,(R (R Z5662 u103 103) u127 127),Z1946,Z1946⟩,⟨(R u57 Z2929 57),(R Z6650 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z249,Z4248,Z7446,Z249⟩,⟨Z1161,(R Z5132 u114 114),Z1161,Z1161⟩,⟨(R u106 (R Z2187 u105 105) 106),(R (R (R Z5806 u107 107) u114 114) u127 127),(R u106 (R Z2187 u105 105) 106),(R u106 (R Z2187 u105 105) 106)⟩,⟨(R Z3209 u125 125),Z6788,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4543 u103 103),(R Z7582 u92 92),(R Z487 u78 78)⟩,⟨(R u91 Z1387 91),(R (R Z5261 u103 103) u112 112),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2660,Z6034,Z2660,Z2660⟩,⟨Z3505,Z6933,Z3505,Z3505⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R Z4725 u127 127),(R Z7753 u64 64),(R u111 (R u79 Z740 79) 111)⟩,⟨(R u65 Z1698 65),(R (R Z5402 u112 112) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2760 53),Z6334,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3759,Z7075,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4025 u78 78) u114 114),(R (R Z7344 u92 92) u95 95),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1059 117),(R (R Z4887 u78 78) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1972,(R Z5696 u114 114),Z1972,Z1972⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6716,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R Z303 u15 15),Z4304,Z7464,(R Z303 u15 15)⟩,⟨Z1205,(R Z5163 u107 107),Z1205,Z1205⟩,⟨(R Z2268 u42 42),(R Z5843 u112 112),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3341,Z6823,Z3341,Z3341⟩⟩,⟨⟨(R u4 Z564 4),(R Z4614 u107 107),(R Z7643 u95 95),(R u4 Z564 4)⟩,⟨Z1469,(R Z5295 u112 112),Z1469,Z1469⟩,⟨Z2678,Z6106,Z2678,Z2678⟩,⟨Z3566,Z6976,Z3566,Z3566⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4765 u78 78),(R Z7787 u95 95),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1782,(R Z5525 u112 112),Z1782,Z1782⟩,⟨(R u53 Z2817 53),Z6410,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3801,(R (R Z7119 u92 92) u95 95),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4046 u78 78) u127 127),Z7388,(R u68 Z161 68)⟩,⟨Z1100,(R (R Z4903 u78 78) u127 127),Z1100,Z1100⟩,⟨Z2039,(R (R Z5722 u103 103) u107 107),Z2039,Z2039⟩,⟨Z3066,(R Z6739 u95 95),Z3066,Z3066⟩⟩,⟨⟨(R u4 Z352 4),Z4414,(R Z7501 u92 92),(R u4 Z352 4)⟩,⟨Z1231,Z5187,Z1231,Z1231⟩,⟨(R u106 Z2391 106),(R (R Z5859 u114 114) u127 127),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3386,(R Z6850 u95 95),Z3386,Z3386⟩⟩,⟨⟨(R u79 Z639 79),(R (R Z4671 u112 112) u127 127),(R Z7672 u64 64),(R u79 Z639 79)⟩,⟨Z1510,(R Z5334 u114 114),Z1510,Z1510⟩,⟨(R Z2713 u114 114),(R Z6190 u92 92),(R Z2713 u114 114),(R Z2713 u114 114)⟩,⟨Z3610,Z7014,Z3610,Z3610⟩⟩,⟨⟨Z891,(R Z4787 u78 78),Z7838,Z891⟩,⟨(R u4 Z1834 4),(R (R Z5553 u107 107) u114 114),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2884 u64 64),(R Z6494 u92 92),(R Z2884 u64 64),(R Z2884 u64 64)⟩,⟨Z3859,Z7159,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3886,Z7253,(R u1 Z14 1)⟩,⟨Z966,(R (R Z4838 u78 78) u103 103),Z966,Z966⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5582,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨Z2909,(R Z6582 u95 95),Z2909,Z2909⟩⟩,⟨⟨(R u65 Z207 65),(R Z4210 u103 103),Z7426,(R u65 Z207 65)⟩,⟨Z1132,Z5103,Z1132,Z1132⟩,⟨(R u106 Z2173 106),(R Z5750 u103 103),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3158,Z6774,Z3158,Z3158⟩⟩,⟨⟨(R u65 Z424 65),(R Z4511 u127 127),Z7541,(R u65 Z424 65)⟩,⟨Z1310,(R Z5229 u114 114),Z1310,Z1310⟩,⟨Z2613,Z5982,Z2613,Z2613⟩,⟨Z3469,Z6896,Z3469,Z3469⟩⟩,⟨⟨Z668,(R Z4706 u127 127),(R Z7723 u92 92),Z668⟩,⟨(R u96 Z1647 96),(R (R Z5372 u103 103) u127 127),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u117 Z2745 117),Z6286,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3690,Z7058,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z3995 u78 78),Z7302,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1012 68),(R (R (R Z4858 u78 78) u103 103) u127 127),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1950,(R Z5677 u107 107),Z1950,Z1950⟩,⟨(R u121 Z2936 121),Z6659,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z254,(R Z4269 u103 103),Z7451,Z254⟩,⟨(R Z1176 u95 95),(R Z5137 u127 127),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R Z2212 u47 47),(R (R Z5810 u107 107) u127 127),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R Z3235 u47 47) u64 64),Z6794,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R (R Z4549 u103 103) u127 127),(R Z7596 u64 64),(R (R Z518 u15 15) u27 27)⟩,⟨(R (R u91 Z1391 91) u92 92),(R Z5266 u103 103),(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,⟨Z2665,Z6050,Z2665,Z2665⟩,⟨Z3531,Z6940,Z3531,Z3531⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R Z4730 u127 127),Z7759,(R u111 (R u79 Z749 79) 111)⟩,⟨Z1724,Z5408,Z1724,Z1724⟩,⟨(R u117 Z2781 117),Z6354,(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3775,Z7080,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4031 u78 78),(R (R Z7352 u64 64) u92 92),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z4891 u78 78) u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1976,Z5700,Z1976,Z1976⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6725,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u79 Z315 79),(R Z4310 u127 127),Z7475,(R u79 Z315 79)⟩,⟨(R u96 Z1210 96),(R Z5175 u112 112),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u111 (R u109 Z2323 109) 111),(R Z5847 u112 112),(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,⟨Z3355,(R Z6828 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4620 u107 107) u127 127),(R Z7651 u64 64),(R u68 Z581 68)⟩,⟨Z1473,(R Z5301 u114 114),Z1473,Z1473⟩,⟨Z2684,Z6122,Z2684,Z2684⟩,⟨Z3582,(R Z6982 u92 92),Z3582,Z3582⟩⟩,⟨⟨(R u65 Z843 65),(R Z4770 u78 78),Z7798,(R u65 Z843 65)⟩,⟨(R (R Z1813 u103 103) u107 107),Z5529,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u53 Z2821 53),Z6430,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3823,(R Z7126 u92 92),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4134,(R Z7397 u64 64),(R u68 Z165 68)⟩,⟨Z1110,(R Z5066 u112 112),Z1110,Z1110⟩,⟨Z2046,(R (R Z5733 u103 103) u112 112),Z2046,Z2046⟩,⟨(R Z3075 u64 64),Z6743,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4419 u127 127),(R Z7511 u64 64),(R u68 Z366 68)⟩,⟨(R u57 Z1253 57),(R Z5191 u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2472,Z5864,Z2472,Z2472⟩,⟨Z3413,(R (R Z6855 u64 64) u95 95),Z3413,Z3413⟩⟩,⟨⟨(R u109 Z645 109),(R Z4678 u114 114),Z7678,(R u109 Z645 109)⟩,⟨Z1520,(R Z5339 u127 127),Z1520,Z1520⟩,⟨Z2717,Z6214,Z2717,Z2717⟩,⟨Z3635,Z7020,Z3635,Z3635⟩⟩,⟨⟨(R Z913 u114 114),(R (R Z4793 u78 78) u114 114),(R Z7845 u64 64),(R Z913 u114 114)⟩,⟨(R u68 Z1848 68),(R Z5557 u107 107),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2892,(R Z6510 u92 92),Z2892,Z2892⟩,⟨Z3863,(R Z7172 u64 64),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3954,Z7273,(R u65 Z21 65)⟩,⟨(R u4 Z978 4),(R Z4844 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1924,(R Z5586 u127 127),Z1924,Z1924⟩,⟨(R u57 Z2916 57),Z6610,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4220 u107 107),Z7432,(R u65 Z214 65)⟩,⟨Z1143,(R Z5109 u114 114),Z1143,Z1143⟩,⟨(R u106 Z2177 106),(R (R Z5797 u107 107) u112 112),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z3182 u64 64),Z6779,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z452,(R (R Z4528 u103 103) u112 112),(R Z7563 u64 64),Z452⟩,⟨Z1322,(R Z5234 u127 127),Z1322,Z1322⟩,⟨Z2635,Z6002,Z2635,Z2635⟩,⟨Z3475,Z6907,Z3475,Z3475⟩⟩,⟨⟨Z672,(R Z4717 u127 127),(R (R Z7729 u64 64) u92 92),Z672⟩,⟨(R u96 (R (R Z1654 u92 92) u95 95) 96),(R Z5387 u107 107),(R u96 (R (R Z1654 u92 92) u95 95) 96),(R u96 (R (R Z1654 u92 92) u95 95) 96)⟩,⟨(R (R u117 Z2752 117) u125 125),Z6302,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,⟨Z3719,Z7064,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4007 u78 78) u103 103),Z7310,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z4872 u78 78) u107 107),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1961,(R Z5688 u112 112),Z1961,Z1961⟩,⟨Z2946,Z6674,Z2946,Z2946⟩⟩,⟨⟨Z270,(R Z4277 u107 107),(R Z7455 u95 95),Z270⟩,⟨(R Z1180 u95 95),(R Z5144 u103 103),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2248,(R Z5814 u107 107),Z2248,Z2248⟩,⟨(R u96 Z3305 96),Z6801,(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4596 u107 107) u112 112),(R (R Z7634 u92 92) u95 95),(R u4 Z548 4)⟩,⟨Z1410,(R Z5280 u107 107),Z1410,Z1410⟩,⟨Z2669,Z6070,Z2669,Z2669⟩,⟨Z3540,(R Z6958 u64 64),Z3540,Z3540⟩⟩,⟨⟨Z773,(R Z4754 u78 78),(R Z7768 u64 64),Z773⟩,⟨(R Z1738 u42 42),Z5412,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u117 Z2788 117),Z6374,(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3782,(R Z7086 u95 95),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4037 u78 78),(R Z7361 u64 64),(R u4 Z152 4)⟩,⟨Z1079,(R Z4895 u78 78),Z1079,Z1079⟩,⟨(R Z1998 u47 47),(R Z5704 u127 127),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z3002 57),Z6731,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4386 u107 107),Z7481,(R u4 Z335 4)⟩,⟨(R u96 Z1217 96),(R Z5179 u114 114),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2348,(R (R Z5851 u112 112) u127 127),Z2348,Z2348⟩,⟨Z3373,(R Z6834 u92 92),Z3373,Z3373⟩⟩,⟨⟨Z599,(R Z4654 u112 112),Z7660,Z599⟩,⟨(R Z1498 u125 125),(R Z5309 u127 127),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2692,Z6142,Z2692,Z2692⟩,⟨Z3589,(R Z6988 u92 92),Z3589,Z3589⟩⟩,⟨⟨Z859,(R (R Z4777 u78 78) u112 112),Z7810,Z859⟩,⟨(R (R Z1817 u103 103) u107 107),(R (R Z5535 u103 103) u112 112),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u117 Z2845 117),Z6454,(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3829,Z7133,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4154 u107 107),Z7403,(R u68 Z169 68)⟩,⟨Z1118,Z5071,Z1118,Z1118⟩,⟨Z2053,(R (R (R Z5737 u103 103) u112 112) u127 127),Z2053,Z2053⟩,⟨Z3089,Z6748,Z3089,Z3089⟩⟩,⟨⟨(R u68 Z373 68),(R Z4486 u112 112),(R Z7518 u92 92),(R u68 Z373 68)⟩,⟨(R u121 Z1270 121),(R Z5197 u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z5868 u127 127),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3422,Z6869,Z3422,Z3422⟩⟩,⟨⟨Z656,(R Z4683 u114 114),(R Z7687 u64 64),Z656⟩,⟨Z1533,(R Z5357 u114 114),Z1533,Z1533⟩,⟨(R u53 Z2725 53),Z6234,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3642,Z7027,Z3642,Z3642⟩⟩,⟨⟨Z917,(R Z4797 u78 78),Z917,Z917⟩,⟨(R u68 Z1857 68),(R Z5568 u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2896,(R (R Z6530 u64 64) u92 92),Z2896,Z2896⟩,⟨Z3874,(R Z7193 u95 95),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3879,(R Z7201 u64 64),(R u1 Z5 1)⟩,⟨(R u91 Z948 91),(R (R Z4819 u78 78) u112 112),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1864 68),(R Z5575 u114 114),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2902,Z6550,Z2902,Z2902⟩⟩,⟨⟨(R u68 Z174 68),Z4175,Z7411,(R u68 Z174 68)⟩,⟨Z1124,(R Z5079 u107 107),Z1124,Z1124⟩,⟨(R (R Z2077 u103 103) u112 112),(R Z5743 u103 103),(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R Z3101 u92 92),Z6765,(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨(R u1 Z389 1),Z4501,Z7526,(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),Z5205,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5954,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3430,Z6879,Z3430,Z3430⟩⟩,⟨⟨Z661,(R (R Z4692 u114 114) u127 127),(R (R Z7701 u92 92) u95 95),Z661⟩,⟨Z1544,(R (R Z5364 u103 103) u107 107),Z1544,Z1544⟩,⟨(R u53 Z2736 53),Z6254,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3675,(R Z7042 u92 92),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3979 u78 78),(R Z7292 u64 64),(R u65 Z28 65)⟩,⟨(R u4 Z987 4),(R (R (R Z4850 u78 78) u103 103) u107 107),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1939,(R Z5659 u103 103),Z1939,Z1939⟩,⟨(R u57 Z2922 57),Z6634,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z236,Z4238,(R Z7440 u92 92),Z236⟩,⟨Z1154,(R Z5127 u103 103),Z1154,Z1154⟩,⟨(R u106 (R Z2184 u105 105) 106),(R (R Z5803 u107 107) u114 114),(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,⟨(R Z3206 u125 125),(R Z6784 u95 95),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4539 u103 103),Z7576,(R u106 Z470 106)⟩,⟨(R Z1338 u92 92),Z5256,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2649,Z6022,Z2649,Z2649⟩,⟨Z3496,Z6919,Z3496,Z3496⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),Z4722,(R Z7747 u64 64),(R u111 (R u79 Z735 79) 111)⟩,⟨Z1659,(R Z5399 u112 112),Z1659,Z1659⟩,⟨(R u53 Z2757 53),Z6322,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3732,(R Z7071 u92 92),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4021 u78 78) u112 112),Z7338,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1053 117),(R (R Z4884 u78 78) u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1969,(R Z5693 u114 114),Z1969,Z1969⟩,⟨(R u57 Z2953 57),(R Z6710 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z280 u78 78),Z4298,Z7461,(R Z280 u78 78)⟩,⟨Z1195,(R (R Z5159 u107 107) u114 114),Z1195,Z1195⟩,⟨(R Z2264 u42 42),(R (R Z5840 u112 112) u114 114),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3331,Z6819,Z3331,Z3331⟩⟩,⟨⟨(R u4 Z560 4),(R Z4607 u107 107),(R Z7639 u92 92),(R u4 Z560 4)⟩,⟨(R Z1420 u32 32),(R (R Z5292 u112 112) u114 114),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2674,Z6094,Z2674,Z2674⟩,⟨Z3550,Z6967,Z3550,Z3550⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4762 u78 78) u114 114),(R Z7783 u95 95),(R (R Z783 u15 15) u32 32)⟩,⟨Z1770,(R Z5417 u127 127),Z1770,Z1770⟩,⟨(R u53 Z2808 53),Z6394,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3795,Z7113,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4042 u78 78),Z7383,(R u4 Z158 4)⟩,⟨Z1093,(R (R Z4900 u78 78) u127 127),Z1093,Z1093⟩,⟨Z2032,(R (R (R Z5719 u103 103) u107 107) u114 114),Z2032,Z2032⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6736,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4402,(R Z7490 u92 92),(R u4 Z346 4)⟩,⟨Z1224,Z5184,Z1224,Z1224⟩,⟨(R u109 (R u106 Z2379 106) 109),(R (R Z5856 u114 114) u127 127),(R u109 (R u106 Z2379 106) 109),(R u109 (R u106 Z2379 106) 109)⟩,⟨Z3382,Z6844,Z3382,Z3382⟩⟩,⟨⟨(R (R Z625 u15 15) u45 45),(R Z4668 u112 112),(R Z7666 u64 64),(R (R Z625 u15 15) u45 45)⟩,⟨Z1507,(R Z5329 u103 103),Z1507,Z1507⟩,⟨Z2701,(R Z6166 u64 64),Z2701,Z2701⟩,⟨Z3606,(R Z7005 u95 95),Z3606,Z3606⟩⟩,⟨⟨Z885,(R Z4782 u78 78),Z7833,Z885⟩,⟨(R u4 Z1828 4),(R Z5540 u103 103),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2881 u64 64),Z6478,(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨Z3839,(R (R Z7144 u64 64) u95 95),Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3883,(R Z7244 u92 92),(R u1 Z11 1)⟩,⟨Z956,(R Z4823 u78 78),Z956,Z956⟩,⟨(R u53 Z1877 53),Z5579,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2906,(R Z6570 u95 95),Z2906,Z2906⟩⟩,⟨⟨(R u1 Z186 1),Z4190,(R Z7422 u64 64),(R u1 Z186 1)⟩,⟨Z1128,Z5085,Z1128,Z1128⟩,⟨(R Z2082 u112 112),(R Z5747 u103 103),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6769,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4506,(R Z7535 u95 95),(R u65 Z415 65)⟩,⟨Z1300,(R Z5224 u103 103),Z1300,Z1300⟩,⟨Z2581,Z5970,Z2581,Z2581⟩,⟨Z3446,Z6887,Z3446,Z3446⟩⟩,⟨⟨Z665,Z4702,(R Z7712 u92 92),Z665⟩,⟨(R (R (R Z1576 u15 15) u27 27) u32 32),(R Z5369 u103 103),(R (R (R Z1576 u15 15) u27 27) u32 32),(R (R (R Z1576 u15 15) u27 27) u32 32)⟩,⟨(R u117 Z2741 117),Z6270,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3683,Z7055,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3987 u78 78),Z7297,(R u65 Z33 65)⟩,⟨(R u68 Z1002 68),(R (R Z4855 u78 78) u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1947,(R (R Z5673 u107 107) u112 112),Z1947,Z1947⟩,⟨(R u121 Z2930 121),Z6654,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z250,(R Z4250 u127 127),Z7447,Z250⟩,⟨Z1162,Z5134,Z1162,Z1162⟩,⟨Z2191,(R Z5807 u107 107),Z2191,Z2191⟩,⟨(R (R Z3232 u47 47) u64 64),Z6789,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z493,(R Z4544 u103 103),(R Z7586 u92 92),Z493⟩,⟨(R (R (R u91 Z1388 91) u92 92) u95 95),(R Z5263 u103 103),(R (R (R u91 Z1388 91) u92 92) u95 95),(R (R (R u91 Z1388 91) u92 92) u95 95)⟩,⟨Z2661,Z6038,Z2661,Z2661⟩,⟨Z3527,Z6934,Z3527,Z3527⟩⟩,⟨⟨(R u79 Z742 79),(R Z4726 u127 127),Z7754,(R u79 Z742 79)⟩,⟨(R Z1706 u105 105),(R Z5405 u114 114),(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨(R u53 Z2761 53),Z6342,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3761,Z7076,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4026 u78 78) u114 114),(R Z7347 u92 92),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1062 117),(R (R (R Z4888 u78 78) u112 112) u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1973,(R (R Z5697 u114 114) u127 127),Z1973,Z1973⟩,⟨(R u121 Z2976 121),Z6718,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z304,Z4306,(R Z7467 u64 64),Z304⟩,⟨(R Z1206 u32 32),(R (R Z5164 u107 107) u127 127),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u106 Z2282 106),(R Z5844 u112 112),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3351,Z6824,Z3351,Z3351⟩⟩,⟨⟨(R u4 Z566 4),(R Z4615 u107 107),Z7646,(R u4 Z566 4)⟩,⟨Z1470,(R Z5296 u112 112),Z1470,Z1470⟩,⟨Z2679,Z6110,Z2679,Z2679⟩,⟨Z3568,Z6977,Z3568,Z3568⟩⟩,⟨⟨Z811,(R Z4766 u78 78),(R Z7792 u95 95),Z811⟩,⟨Z1787,(R Z5526 u114 114),Z1787,Z1787⟩,⟨(R u53 Z2818 53),Z6418,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3803,(R Z7122 u92 92),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4047 u78 78) u127 127),(R Z7391 u64 64),(R u68 Z162 68)⟩,⟨Z1101,Z5057,Z1101,Z1101⟩,⟨Z2041,(R (R Z5723 u103 103) u107 107),Z2041,Z2041⟩,⟨Z3072,Z6740,Z3072,Z3072⟩⟩,⟨⟨(R u4 Z353 4),Z4416,Z7502,(R u4 Z353 4)⟩,⟨Z1235,Z5188,Z1235,Z1235⟩,⟨Z2465,(R Z5860 u114 114),Z2465,Z2465⟩,⟨Z3388,(R Z6851 u95 95),Z3388,Z3388⟩⟩,⟨⟨(R u109 (R u79 Z640 79) 109),(R (R Z4672 u112 112) u127 127),Z7673,(R u109 (R u79 Z640 79) 109)⟩,⟨Z1517,Z5336,Z1517,Z1517⟩,⟨(R Z2714 u114 114),Z6202,(R Z2714 u114 114),(R Z2714 u114 114)⟩,⟨Z3613,(R Z7015 u64 64),Z3613,Z3613⟩⟩,⟨⟨Z895,(R (R Z4788 u78 78) u103 103),(R Z7839 u64 64),Z895⟩,⟨(R u4 Z1836 4),(R Z5554 u107 107),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2885 u64 64),(R (R Z6498 u92 92) u95 95),(R Z2885 u64 64),(R Z2885 u64 64)⟩,⟨Z3860,(R Z7162 u64 64),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3907,Z7255,(R u1 Z15 1)⟩,⟨Z970,(R (R Z4840 u78 78) u107 107),Z970,Z970⟩,⟨(R u117 Z1907 117),(R Z5583 u127 127),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2910,(R Z6594 u95 95),Z2910,Z2910⟩⟩,⟨⟨(R u65 Z208 65),(R Z4211 u103 103),Z7428,(R u65 Z208 65)⟩,⟨Z1134,(R Z5104 u103 103),Z1134,Z1134⟩,⟨(R u106 Z2174 106),(R (R Z5751 u103 103) u127 127),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R Z3179 u64 64),Z6775,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4519 u103 103) u107 107),(R Z7545 u64 64),(R u65 Z430 65)⟩,⟨Z1311,Z5231,Z1311,Z1311⟩,⟨Z2619,(R Z5986 u92 92),Z2619,Z2619⟩,⟨Z3470,Z6897,Z3470,Z3470⟩⟩,⟨⟨Z669,(R Z4707 u127 127),(R Z7725 u92 92),Z669⟩,⟨(R u96 Z1648 96),(R (R Z5383 u107 107) u112 112),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u117 Z2747 117),(R Z6290 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3691,(R Z7059 u95 95),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4003 u78 78),Z7303,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1015 68),(R (R (R Z4869 u78 78) u107 107) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1954,(R Z5678 u107 107),Z1954,Z1954⟩,⟨(R u121 Z2938 121),Z6666,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z257,(R Z4270 u103 103),(R Z7452 u64 64),Z257⟩,⟨(R Z1177 u95 95),(R (R Z5139 u103 103) u107 107),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R Z2214 u47 47),(R Z5811 u107 107),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R Z3237 u47 47),Z6796,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R (R Z4550 u103 103) u127 127),(R Z7601 u95 95),(R u91 (R u79 Z525 79) 91)⟩,⟨(R (R (R u91 Z1392 91) u92 92) u95 95),(R (R Z5267 u103 103) u127 127),(R (R (R u91 Z1392 91) u92 92) u95 95),(R (R (R u91 Z1392 91) u92 92) u95 95)⟩,⟨Z2666,Z6054,Z2666,Z2666⟩,⟨Z3533,Z6941,Z3533,Z3533⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),(R Z4732 u127 127),(R Z7762 u64 64),(R (R u79 Z752 79) u95 95)⟩,⟨(R Z1734 u42 42),Z5409,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2782 117),(R Z6358 u92 92),(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3776,(R Z7081 u64 64),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4032 u78 78),Z7356,(R u4 Z147 4)⟩,⟨(R u117 Z1069 117),(R (R Z4892 u78 78) u114 114),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1978,(R Z5701 u127 127),Z1978,Z1978⟩,⟨Z2999,Z6726,Z2999,Z2999⟩⟩,⟨⟨(R u79 Z321 79),(R Z4311 u127 127),Z7477,(R u79 Z321 79)⟩,⟨Z1212,(R Z5176 u112 112),Z1212,Z1212⟩,⟨(R u111 (R u109 Z2325 109) 111),(R Z5848 u112 112),(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,⟨Z3357,(R Z6829 u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4649 u112 112) u114 114),(R Z7655 u95 95),(R u68 Z583 68)⟩,⟨(R (R Z1495 u95 95) u125 125),Z5305,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2689,(R Z6126 u92 92),Z2689,Z2689⟩,⟨Z3583,(R (R Z6983 u92 92) u95 95),Z3583,Z3583⟩⟩,⟨⟨(R u65 Z845 65),(R Z4772 u78 78),Z7803,(R u65 Z845 65)⟩,⟨(R Z1814 u103 103),Z5530,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2822 53),Z6434,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3826,(R (R Z7127 u64 64) u92 92),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4142,Z7399,(R u68 Z166 68)⟩,⟨Z1113,(R Z5067 u114 114),Z1113,Z1113⟩,⟨Z2047,(R (R Z5734 u103 103) u112 112),Z2047,Z2047⟩,⟨Z3083,Z6744,Z3083,Z3083⟩⟩,⟨⟨(R u68 Z367 68),(R Z4420 u127 127),(R (R Z7513 u92 92) u95 95),(R u68 Z367 68)⟩,⟨(R u57 Z1254 57),(R Z5192 u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z5865 u127 127),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3415,(R Z6862 u64 64),Z3415,Z3415⟩⟩,⟨⟨Z653,(R Z4679 u114 114),(R Z7681 u64 64),Z653⟩,⟨(R u96 Z1527 96),(R Z5352 u103 103),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2718 u114 114),Z6218,(R Z2718 u114 114),(R Z2718 u114 114)⟩,⟨Z3637,(R Z7021 u64 64),Z3637,Z3637⟩⟩,⟨⟨(R Z914 u114 114),(R Z4794 u78 78),(R Z7848 u64 64),(R Z914 u114 114)⟩,⟨(R u68 Z1851 68),(R (R Z5558 u107 107) u127 127),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2893,(R Z6514 u92 92),Z2893,Z2893⟩,⟨Z3866,Z7184,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3958,Z7279,(R u65 Z22 65)⟩,⟨(R u4 Z980 4),(R Z4845 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1929,(R (R Z5654 u103 103) u107 107),Z1929,Z1929⟩,⟨(R u57 Z2917 57),Z6614,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4226 u112 112),(R Z7433 u64 64),(R u65 Z218 65)⟩,⟨Z1146,Z5111,Z1146,Z1146⟩,⟨(R u106 Z2178 106),(R (R Z5798 u107 107) u112 112),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3183,Z6780,Z3183,Z3183⟩⟩,⟨⟨Z461,(R Z4534 u103 103),(R Z7566 u64 64),Z461⟩,⟨Z1331,(R Z5247 u103 103),Z1331,Z1331⟩,⟨Z2636,Z6005,Z2636,Z2636⟩,⟨Z3489,Z6910,Z3489,Z3489⟩⟩,⟨⟨Z676,(R Z4718 u127 127),(R Z7734 u95 95),Z676⟩,⟨(R u96 (R (R Z1655 u92 92) u95 95) 96),(R Z5388 u107 107),(R u96 (R (R Z1655 u92 92) u95 95) 96),(R u96 (R (R Z1655 u92 92) u95 95) 96)⟩,⟨Z2753,(R Z6306 u92 92),Z2753,Z2753⟩,⟨Z3725,Z7066,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4008 u78 78) u103 103),(R Z7319 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z4873 u78 78) u107 107),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1963,(R Z5689 u112 112),Z1963,Z1963⟩,⟨(R u57 Z2947 57),Z6682,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4278 u107 107),(R Z7456 u95 95),(R Z275 u78 78)⟩,⟨(R Z1181 u95 95),(R Z5145 u103 103),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2249,(R (R Z5815 u107 107) u127 127),Z2249,Z2249⟩,⟨(R u96 Z3308 96),Z6802,(R u96 Z3308 96),(R u96 Z3308 96)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4598 u107 107) u114 114),(R Z7635 u92 92),(R u4 Z551 4)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5281 u107 107),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2670,Z6074,Z2670,Z2670⟩,⟨Z3545,(R Z6960 u92 92),Z3545,Z3545⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4756 u78 78),(R Z7778 u95 95),(R (R Z779 u15 15) u32 32)⟩,⟨(R u106 Z1743 106),Z5413,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u117 Z2789 117),Z6377,(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨Z3783,Z7087,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4038 u78 78),(R Z7364 u95 95),(R u4 Z153 4)⟩,⟨Z1087,(R Z4896 u78 78),Z1087,Z1087⟩,⟨(R Z2001 u47 47),Z5705,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z3010 57),Z6732,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4388 u107 107),(R Z7482 u64 64),(R u4 Z339 4)⟩,⟨(R u96 Z1219 96),(R Z5180 u114 114),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2362,(R (R Z5852 u112 112) u127 127),Z2362,Z2362⟩,⟨Z3375,(R Z6835 u92 92),Z3375,Z3375⟩⟩,⟨⟨Z605,(R Z4658 u112 112),Z7661,Z605⟩,⟨(R (R Z1499 u95 95) u125 125),Z5310,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2697,Z6146,Z2697,Z2697⟩,⟨Z3591,(R (R Z6991 u64 64) u92 92),Z3591,Z3591⟩⟩,⟨⟨Z864,(R (R Z4778 u78 78) u114 114),(R Z7811 u64 64),Z864⟩,⟨Z1818,(R (R Z5536 u103 103) u114 114),Z1818,Z1818⟩,⟨(R (R Z2857 u103 103) u127 127),Z6462,(R (R Z2857 u103 103) u127 127),(R (R Z2857 u103 103) u127 127)⟩,⟨Z3830,Z7135,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4166 u114 114),Z7405,(R u68 Z170 68)⟩,⟨Z1119,(R Z5072 u127 127),Z1119,Z1119⟩,⟨Z2055,(R (R Z5739 u103 103) u114 114),Z2055,Z2055⟩,⟨Z3092,Z6749,Z3092,Z3092⟩⟩,⟨⟨(R u68 Z377 68),(R Z4487 u112 112),(R Z7520 u92 92),(R u68 Z377 68)⟩,⟨(R u121 Z1271 121),(R Z5199 u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2480 u64 64),Z5869,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3424,Z6870,Z3424,Z3424⟩⟩,⟨⟨Z657,(R Z4686 u114 114),(R (R Z7688 u92 92) u95 95),Z657⟩,⟨Z1535,Z5359,Z1535,Z1535⟩,⟨(R u53 Z2728 53),Z6238,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3647,(R Z7030 u64 64),Z3647,Z3647⟩⟩,⟨⟨(R Z938 u27 27),(R (R Z4798 u78 78) u127 127),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1859 68),(R Z5569 u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2898,Z6538,Z2898,Z2898⟩,⟨Z3875,Z7195,Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3880,(R Z7227 u92 92),(R u1 Z8 1)⟩,⟨Z950,(R (R Z4820 u78 78) u114 114),Z950,Z950⟩,⟨Z1865,(R (R Z5576 u114 114) u127 127),Z1865,Z1865⟩,⟨Z2903,Z6554,Z2903,Z2903⟩⟩,⟨⟨Z175,Z4178,(R Z7412 u92 92),Z175⟩,⟨Z1125,(R Z5081 u112 112),Z1125,Z1125⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z5744 u103 103),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R Z3102 u92 92),Z6766,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u1 Z392 1),Z4502,Z7529,(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),Z5206,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5958,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3441,(R Z6880 u64 64),Z3441,Z3441⟩⟩,⟨⟨Z662,Z4694,(R (R (R Z7704 u64 64) u92 92) u95 95),Z662⟩,⟨(R Z1551 u78 78),(R (R Z5366 u103 103) u112 112),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u117 Z2737 117),Z6262,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3677,Z7049,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3982 u78 78),Z7294,(R u65 Z29 65)⟩,⟨(R u4 Z989 4),(R (R (R Z4852 u78 78) u103 103) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1942,(R Z5660 u103 103),Z1942,Z1942⟩,⟨(R u57 Z2927 57),Z6638,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z243,Z4243,(R (R Z7443 u64 64) u92 92),Z243⟩,⟨Z1156,(R Z5129 u107 107),Z1156,Z1156⟩,⟨(R u106 (R Z2185 u105 105) 106),(R (R Z5804 u107 107) u114 114),(R u106 (R Z2185 u105 105) 106),(R u106 (R Z2185 u105 105) 106)⟩,⟨(R Z3207 u125 125),Z6785,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4541 u103 103),(R Z7577 u64 64),(R u106 Z476 106)⟩,⟨Z1339,(R Z5257 u127 127),Z1339,Z1339⟩,⟨Z2657,(R Z6026 u64 64),Z2657,Z2657⟩,⟨Z3498,(R Z6923 u95 95),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z736 79),Z4723,Z7748,(R u79 Z736 79)⟩,⟨(R u1 Z1663 1),(R Z5400 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2758 53),Z6326,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3756,Z7072,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4023 u78 78) u112 112),Z7339,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1056 117),(R (R Z4885 u78 78) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1970,(R Z5694 u114 114),Z1970,Z1970⟩,⟨(R u57 Z2955 57),Z6713,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z281,Z4302,Z7462,Z281⟩,⟨(R Z1203 u32 32),(R Z5161 u107 107),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2266 u42 42),(R (R Z5841 u112 112) u114 114),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3335,(R Z6820 u95 95),Z3335,Z3335⟩⟩,⟨⟨(R u4 Z561 4),(R Z4610 u107 107),(R Z7641 u92 92),(R u4 Z561 4)⟩,⟨Z1447,(R Z5293 u112 112),Z1447,Z1447⟩,⟨Z2675,(R Z6098 u64 64),Z2675,Z2675⟩,⟨Z3551,(R Z6970 u64 64),Z3551,Z3551⟩⟩,⟨⟨(R Z784 u32 32),(R Z4763 u78 78),(R Z7785 u95 95),(R Z784 u32 32)⟩,⟨Z1771,(R Z5521 u103 103),Z1771,Z1771⟩,⟨(R u53 Z2809 53),(R Z6398 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3799,Z7114,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4043 u78 78),Z7384,(R u68 Z159 68)⟩,⟨Z1097,(R Z4901 u78 78),Z1097,Z1097⟩,⟨Z2033,(R (R Z5720 u103 103) u107 107),Z2033,Z2033⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6737 u92 92),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4406,Z7499,(R u4 Z347 4)⟩,⟨(R u96 Z1226 96),Z5185,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u109 (R u106 Z2380 106) 109),(R Z5857 u114 114),(R u109 (R u106 Z2380 106) 109),(R u109 (R u106 Z2380 106) 109)⟩,⟨Z3384,Z6846,Z3384,Z3384⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4669 u112 112) u127 127),Z7669,(R u79 Z637 79)⟩,⟨Z1508,(R Z5331 u107 107),Z1508,Z1508⟩,⟨Z2709,Z6170,Z2709,Z2709⟩,⟨Z3608,(R (R Z7008 u64 64) u95 95),Z3608,Z3608⟩⟩,⟨⟨Z887,(R (R Z4783 u78 78) u127 127),Z7835,Z887⟩,⟨(R u4 Z1831 4),(R (R Z5541 u103 103) u127 127),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2882,Z6486,Z2882,Z2882⟩,⟨Z3854,(R Z7151 u64 64),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3884,(R (R Z7247 u64 64) u92 92),(R u1 Z12 1)⟩,⟨(R u91 Z958 91),(R Z4824 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u53 Z1881 53),(R Z5580 u127 127),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2907,(R Z6577 u95 95),Z2907,Z2907⟩⟩,⟨⟨(R u65 Z202 65),Z4198,(R Z7423 u92 92),(R u65 Z202 65)⟩,⟨Z1129,Z5086,Z1129,Z1129⟩,⟨(R u57 Z2097 57),(R Z5748 u103 103),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6770 u95 95),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4507,(R (R Z7538 u64 64) u95 95),(R u65 Z418 65)⟩,⟨Z1302,(R Z5226 u107 107),Z1302,Z1302⟩,⟨Z2582,Z5974,Z2582,Z2582⟩,⟨Z3452,Z6888,Z3452,Z3452⟩⟩,⟨⟨Z666,Z4704,(R Z7719 u92 92),Z666⟩,⟨(R (R (R Z1578 u15 15) u27 27) u32 32),(R Z5370 u103 103),(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z1578 u15 15) u27 27) u32 32)⟩,⟨(R u117 Z2742 117),Z6274,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3684,Z7056,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3988 u78 78),(R Z7298 u95 95),(R u65 Z34 65)⟩,⟨(R u68 Z1006 68),(R (R Z4856 u78 78) u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1948,(R (R Z5674 u107 107) u114 114),Z1948,Z1948⟩,⟨(R u121 Z2932 121),Z6657,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z251,Z4258,Z7448,Z251⟩,⟨Z1165,Z5135,Z1165,Z1165⟩,⟨Z2198,(R Z5808 u107 107),Z2198,Z2198⟩,⟨(R Z3233 u64 64),Z6791,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4546 u103 103),(R (R Z7587 u64 64) u92 92),(R (R Z514 u15 15) u27 27)⟩,⟨(R (R (R u91 Z1389 91) u92 92) u95 95),(R Z5264 u103 103),(R (R (R u91 Z1389 91) u92 92) u95 95),(R (R (R u91 Z1389 91) u92 92) u95 95)⟩,⟨Z2662,Z6042,Z2662,Z2662⟩,⟨Z3528,(R Z6935 u92 92),Z3528,Z3528⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),(R Z4727 u127 127),Z7755,(R u111 (R u79 Z744 79) 111)⟩,⟨Z1712,(R Z5406 u114 114),Z1712,Z1712⟩,⟨(R u53 Z2762 53),(R Z6346 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3762,Z7077,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4027 u78 78) u114 114),(R Z7348 u92 92),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1064 117),(R (R Z4889 u78 78) u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1974,Z5698,Z1974,Z1974⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6719,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R Z306 u15 15),Z4308,Z7468,(R Z306 u15 15)⟩,⟨(R Z1207 u32 32),(R (R Z5172 u112 112) u114 114),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u106 Z2284 106),(R Z5845 u112 112),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3352,Z6825,Z3352,Z3352⟩⟩,⟨⟨(R u68 Z574 68),(R Z4616 u107 107),Z7648,(R u68 Z574 68)⟩,⟨Z1471,(R (R Z5297 u112 112) u127 127),Z1471,Z1471⟩,⟨Z2681,Z6114,Z2681,Z2681⟩,⟨Z3570,Z6978,Z3570,Z3570⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4767 u78 78) u127 127),(R (R Z7793 u64 64) u95 95),(R u1 Z814 1)⟩,⟨Z1788,Z5527,Z1788,Z1788⟩,⟨(R u53 Z2819 53),Z6422,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3806,(R Z7123 u92 92),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4122,Z7393,(R u68 Z163 68)⟩,⟨Z1102,Z5061,Z1102,Z1102⟩,⟨Z2044,(R (R (R Z5724 u103 103) u107 107) u127 127),Z2044,Z2044⟩,⟨(R Z3073 u64 64),Z6741,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4417 u127 127),Z7508,(R u68 Z361 68)⟩,⟨(R u57 Z1242 57),(R Z5189 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2467,(R (R Z5861 u114 114) u127 127),Z2467,Z2467⟩,⟨Z3390,(R Z6852 u95 95),Z3390,Z3390⟩⟩,⟨⟨(R u109 (R u79 Z641 79) 109),(R Z4674 u114 114),Z7674,(R u109 (R u79 Z641 79) 109)⟩,⟨Z1518,Z5337,Z1518,Z1518⟩,⟨(R Z2715 u114 114),Z6206,(R Z2715 u114 114),(R Z2715 u114 114)⟩,⟨Z3620,Z7017,Z3620,Z3620⟩⟩,⟨⟨Z901,(R (R Z4790 u78 78) u107 107),(R Z7842 u64 64),Z901⟩,⟨(R u4 Z1837 4),(R Z5555 u107 107),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2890,(R Z6502 u92 92),Z2890,Z2890⟩,⟨Z3861,Z7168,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3930 u103 103),(R Z7256 u64 64),(R u1 Z17 1)⟩,⟨(R u4 Z973 4),(R (R Z4842 u78 78) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5584,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2911,Z6602,Z2911,Z2911⟩⟩,⟨⟨(R u65 Z212 65),(R Z4218 u107 107),Z7429,(R u65 Z212 65)⟩,⟨Z1135,(R Z5106 u107 107),Z1135,Z1135⟩,⟨(R u106 Z2175 106),(R (R Z5752 u103 103) u127 127),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R Z3180 u64 64),Z6777,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z436 u105 105),(R (R Z4520 u103 103) u107 107),Z7553,(R Z436 u105 105)⟩,⟨Z1313,Z5232,Z1313,Z1313⟩,⟨Z2623,Z5990,Z2623,Z2623⟩,⟨Z3471,(R Z6900 u64 64),Z3471,Z3471⟩⟩,⟨⟨Z670,Z4714,(R (R Z7726 u64 64) u92 92),Z670⟩,⟨(R u96 Z1652 96),(R Z5385 u107 107),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u117 Z2748 117),Z6294,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3692,Z7062,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4004 u78 78),Z7305,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1018 u92 92),(R (R (R Z4870 u78 78) u107 107) u114 114),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1957,(R (R Z5679 u107 107) u127 127),Z1957,Z1957⟩,⟨(R u121 Z2943 121),(R Z6669 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z258,(R Z4271 u103 103),(R Z7453 u95 95),Z258⟩,⟨Z1178,(R (R Z5141 u103 103) u112 112),Z1178,Z1178⟩,⟨Z2242,(R Z5812 u107 107),Z2242,Z2242⟩,⟨Z3301,Z6798,Z3301,Z3301⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R (R Z4551 u103 103) u127 127),(R (R Z7604 u64 64) u95 95),(R u91 (R u79 Z531 79) 91)⟩,⟨(R (R u91 Z1393 91) u95 95),(R (R Z5278 u107 107) u112 112),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨Z2667,(R Z6058 u92 92),Z2667,Z2667⟩,⟨Z3534,Z6942,Z3534,Z3534⟩⟩,⟨⟨Z758,(R Z4751 u78 78),Z7764,Z758⟩,⟨Z1735,Z5410,Z1735,Z1735⟩,⟨(R u117 Z2783 117),Z6362,(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3778,Z7083,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4033 u78 78),Z7358,(R u4 Z150 4)⟩,⟨Z1070,(R (R (R Z4893 u78 78) u114 114) u127 127),Z1070,Z1070⟩,⟨Z1981,Z5702,Z1981,Z1981⟩,⟨(R u57 Z3000 57),Z6727,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z330 u103 103),Z4374,(R Z7478 u64 64),(R Z330 u103 103)⟩,⟨(R u96 Z1213 96),(R (R Z5177 u112 112) u127 127),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u111 (R u109 Z2336 109) 111),(R (R Z5849 u112 112) u127 127),(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,⟨Z3359,(R (R Z6830 u92 92) u95 95),Z3359,Z3359⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4650 u112 112) u114 114),(R Z7656 u95 95),(R u68 Z587 68)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z5306 u127 127),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨Z2690,Z6130,Z2690,Z2690⟩,⟨Z3585,(R Z6986 u92 92),Z3585,Z3585⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4773 u78 78) u103 103),Z7806,(R u65 Z849 65)⟩,⟨(R Z1815 u107 107),(R Z5531 u127 127),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u117 Z2833 117),Z6442,(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3827,(R Z7128 u95 95),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4144,(R Z7400 u92 92),(R u68 Z167 68)⟩,⟨Z1114,Z5069,Z1114,Z1114⟩,⟨Z2050,(R (R Z5735 u103 103) u112 112),Z2050,Z2050⟩,⟨Z3084,Z6746,Z3084,Z3084⟩⟩,⟨⟨(R u68 Z371 68),(R Z4470 u103 103),(R Z7516 u92 92),(R u68 Z371 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5194,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R (R Z2477 u47 47) u64 64),Z5866,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3417,Z6863,Z3417,Z3417⟩⟩,⟨⟨Z654,(R Z4681 u114 114),Z7683,Z654⟩,⟨(R u96 Z1528 96),(R Z5354 u107 107),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u53 Z2721 53),Z6226,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3639,Z7022,Z3639,Z3639⟩⟩,⟨⟨(R Z915 u114 114),(R Z4795 u78 78),(R Z7851 u64 64),(R Z915 u114 114)⟩,⟨(R u68 Z1853 68),(R (R Z5566 u112 112) u114 114),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2894,(R Z6518 u92 92),Z2894,Z2894⟩,⟨Z3868,Z7190,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3967,(R Z7282 u64 64),(R u65 Z24 65)⟩,⟨(R u4 Z982 4),(R Z4846 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1931,(R (R Z5656 u103 103) u112 112),Z1931,Z1931⟩,⟨(R u57 Z2918 57),Z6622,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4228 u112 112),(R (R Z7435 u92 92) u95 95),(R u65 Z219 65)⟩,⟨Z1150,Z5112,Z1150,Z1150⟩,⟨(R u106 Z2180 106),(R (R Z5799 u107 107) u112 112),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3198,Z6781,Z3198,Z3198⟩⟩,⟨⟨(R Z462 u42 42),(R Z4535 u103 103),(R Z7567 u92 92),(R Z462 u42 42)⟩,⟨Z1334,(R Z5249 u107 107),Z1334,Z1334⟩,⟨Z2637,Z6006,Z2637,Z2637⟩,⟨Z3491,Z6915,Z3491,Z3491⟩⟩,⟨⟨Z678,(R Z4719 u127 127),(R Z7735 u95 95),Z678⟩,⟨(R u96 (R Z1656 u95 95) 96),(R (R Z5389 u107 107) u127 127),(R u96 (R Z1656 u95 95) 96),(R u96 (R Z1656 u95 95) 96)⟩,⟨(R u53 Z2754 53),Z6310,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3727,(R Z7067 u64 64),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4013 u78 78) u107 107),(R Z7323 u95 95),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z4874 u78 78) u107 107),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1965,(R Z5690 u112 112),Z1965,Z1965⟩,⟨(R u57 Z2948 57),(R Z6686 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4280 u107 107),(R Z7457 u95 95),(R Z276 u78 78)⟩,⟨Z1182,(R Z5146 u103 103),Z1182,Z1182⟩,⟨Z2250,(R (R Z5816 u107 107) u127 127),Z2250,Z2250⟩,⟨(R (R Z3311 u112 112) u127 127),(R Z6805 u64 64),(R (R Z3311 u112 112) u127 127),(R (R Z3311 u112 112) u127 127)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4602 u107 107),(R Z7636 u92 92),(R u4 Z554 4)⟩,⟨(R (R Z1416 u27 27) u32 32),(R Z5282 u107 107),(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨Z2671,Z6078,Z2671,Z2671⟩,⟨Z3546,Z6964,Z3546,Z3546⟩⟩,⟨⟨(R Z780 u15 15),(R (R Z4757 u78 78) u103 103),(R Z7780 u95 95),(R Z780 u15 15)⟩,⟨(R u106 Z1749 106),(R Z5414 u127 127),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2805 u114 114),Z6378,(R Z2805 u114 114),(R Z2805 u114 114)⟩,⟨Z3784,Z7090,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4039 u78 78),(R Z7365 u95 95),(R u4 Z154 4)⟩,⟨Z1088,(R (R Z4897 u78 78) u127 127),Z1088,Z1088⟩,⟨(R Z2002 u47 47),(R Z5706 u127 127),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u57 Z3011 57),Z6733,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4394 u112 112),Z7484,(R u4 Z340 4)⟩,⟨Z1221,(R Z5181 u114 114),Z1221,Z1221⟩,⟨Z2363,(R Z5853 u114 114),Z2363,Z2363⟩,⟨Z3376,(R (R Z6838 u64 64) u92 92),Z3376,Z3376⟩⟩,⟨⟨Z607,(R Z4665 u112 112),Z7662,Z607⟩,⟨Z1500,(R Z5311 u127 127),Z1500,Z1500⟩,⟨Z2698,Z6150,Z2698,Z2698⟩,⟨Z3593,(R Z6992 u95 95),Z3593,Z3593⟩⟩,⟨⟨Z869,(R Z4779 u78 78),(R Z7814 u64 64),Z869⟩,⟨(R u4 Z1822 4),(R Z5537 u103 103),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2859,Z6466,Z2859,Z2859⟩,⟨Z3831,(R Z7136 u64 64),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4168 u114 114),Z7406,(R u68 Z171 68)⟩,⟨Z1121,Z5074,Z1121,Z1121⟩,⟨Z2056,(R (R Z5740 u103 103) u114 114),Z2056,Z2056⟩,⟨Z3095,Z6754,Z3095,Z3095⟩⟩,⟨⟨(R u68 Z378 68),(R Z4490 u114 114),(R (R Z7521 u64 64) u92 92),(R u68 Z378 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5201 u112 112),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5870 u127 127),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3425,(R Z6873 u64 64),Z3425,Z3425⟩⟩,⟨⟨Z658,(R (R Z4689 u114 114) u127 127),(R Z7691 u92 92),Z658⟩,⟨(R u96 Z1537 96),Z5360,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u53 Z2729 53),Z6242,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3651,Z7032,Z3651,Z3651⟩⟩,⟨⟨Z940,(R Z4814 u78 78),Z940,Z940⟩,⟨(R u68 Z1860 68),(R Z5570 u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2899,Z6542,Z2899,Z2899⟩,⟨Z3876,Z7196,Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3881,Z7233,(R u1 Z9 1)⟩,⟨(R u91 Z952 91),(R Z4821 u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1871,Z5577,Z1871,Z1871⟩,⟨Z2904,Z6562,Z2904,Z2904⟩⟩,⟨⟨(R u1 Z176 1),Z4182,(R Z7414 u95 95),(R u1 Z176 1)⟩,⟨Z1126,(R Z5082 u114 114),Z1126,Z1126⟩,⟨(R (R Z2080 u103 103) u112 112),(R Z5745 u103 103),(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R Z3103 u92 92),Z6767,(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨(R u1 Z398 1),Z4503,(R Z7530 u64 64),(R u1 Z398 1)⟩,⟨Z1288,(R Z5207 u127 127),Z1288,Z1288⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5962,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3443,(R Z6883 u64 64),Z3443,Z3443⟩⟩,⟨⟨Z663,Z4695,(R Z7705 u92 92),Z663⟩,⟨Z1568,(R (R Z5367 u103 103) u114 114),Z1568,Z1568⟩,⟨(R u117 Z2738 117),Z6266,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3680,(R Z7052 u64 64),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3984 u78 78),Z7295,(R u65 Z30 65)⟩,⟨(R u4 Z990 4),(R (R (R Z4853 u78 78) u103 103) u114 114),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1945,(R Z5661 u103 103),Z1945,Z1945⟩,⟨(R u57 Z2928 57),Z6646,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z248,Z4246,(R Z7444 u95 95),Z248⟩,⟨Z1158,(R Z5131 u112 112),Z1158,Z1158⟩,⟨(R u106 (R Z2186 u105 105) 106),(R (R Z5805 u107 107) u114 114),(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨(R Z3208 u125 125),Z6787,(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4542 u103 103),(R (R Z7579 u92 92) u95 95),(R u106 Z482 106)⟩,⟨(R u91 Z1381 91),(R (R Z5259 u103 103) u107 107),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2659,Z6030,Z2659,Z2659⟩,⟨Z3500,Z6927,Z3500,Z3500⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),Z4724,Z7750,(R u111 (R u79 Z738 79) 111)⟩,⟨(R u65 Z1689 65),(R Z5401 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2759 53),Z6330,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3758,(R Z7073 u95 95),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4024 u78 78) u112 112),(R Z7342 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1058 117),(R (R Z4886 u78 78) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1971,(R Z5695 u114 114),Z1971,Z1971⟩,⟨(R u121 Z2973 121),Z6714,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z302 u15 15),Z4303,Z7463,(R Z302 u15 15)⟩,⟨(R Z1204 u32 32),(R Z5162 u107 107),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2267,(R (R (R Z5842 u112 112) u114 114) u127 127),Z2267,Z2267⟩,⟨Z3337,Z6821,Z3337,Z3337⟩⟩,⟨⟨(R u4 Z563 4),(R Z4613 u107 107),(R (R Z7642 u64 64) u92 92),(R u4 Z563 4)⟩,⟨Z1450,(R Z5294 u112 112),Z1450,Z1450⟩,⟨Z2677,Z6102,Z2677,Z2677⟩,⟨Z3563,(R Z6971 u92 92),Z3563,Z3563⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z4764 u78 78),(R (R Z7786 u64 64) u95 95),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1773,(R Z5523 u107 107),Z1773,Z1773⟩,⟨(R u53 Z2810 53),Z6402,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3800,(R Z7117 u64 64),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4045 u78 78) u127 127),(R Z7387 u64 64),(R u68 Z160 68)⟩,⟨Z1098,(R (R Z4902 u78 78) u127 127),Z1098,Z1098⟩,⟨Z2038,(R (R Z5721 u103 103) u107 107),Z2038,Z2038⟩,⟨Z3052,Z6738,Z3052,Z3052⟩⟩,⟨⟨(R u4 Z351 4),Z4411,(R Z7500 u64 64),(R u4 Z351 4)⟩,⟨(R u96 Z1228 96),(R Z5186 u127 127),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u109 Z2382 109),(R Z5858 u114 114),(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3385,(R Z6847 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u109 (R u79 Z638 79) 109),(R (R Z4670 u112 112) u127 127),Z7671,(R u109 (R u79 Z638 79) 109)⟩,⟨Z1509,(R Z5333 u112 112),Z1509,Z1509⟩,⟨Z2710,Z6174,Z2710,Z2710⟩,⟨Z3609,Z7009,Z3609,Z3609⟩⟩,⟨⟨Z888,(R Z4785 u78 78),(R Z7836 u64 64),Z888⟩,⟨(R u4 Z1833 4),(R (R Z5552 u107 107) u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2883 u64 64),(R Z6490 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨Z3858,Z7154,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3885,Z7251,(R u1 Z13 1)⟩,⟨(R u91 Z961 91),(R (R Z4825 u78 78) u127 127),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u117 Z1903 117),Z5581,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2908,(R Z6578 u95 95),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z206 65),Z4206,(R Z7425 u95 95),(R u65 Z206 65)⟩,⟨Z1131,(R Z5087 u127 127),Z1131,Z1131⟩,⟨(R u57 Z2099 57),(R (R Z5749 u103 103) u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6773,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4510 u127 127),Z7540,(R u65 Z421 65)⟩,⟨Z1305,(R Z5228 u112 112),Z1305,Z1305⟩,⟨Z2585,Z5978,Z2585,Z2585⟩,⟨Z3456,(R Z6892 u95 95),Z3456,Z3456⟩⟩,⟨⟨Z667,(R Z4705 u127 127),(R (R Z7722 u64 64) u92 92),Z667⟩,⟨(R u96 Z1646 96),(R Z5371 u103 103),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u117 Z2744 117),Z6278,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3686,(R Z7057 u92 92),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z35,(R Z3994 u78 78),Z7301,Z35⟩,⟨(R u68 Z1008 68),(R (R Z4857 u78 78) u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1949,(R Z5676 u107 107),Z1949,Z1949⟩,⟨(R u121 Z2934 121),Z6658,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z253,Z4266,Z7449,Z253⟩,⟨Z1167,Z5136,Z1167,Z1167⟩,⟨(R Z2210 u47 47),(R Z5809 u107 107),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z6792 u64 64),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4548 u103 103),Z7593,(R Z515 u15 15)⟩,⟨(R (R (R u91 Z1390 91) u92 92) u95 95),(R Z5265 u103 103),(R (R (R u91 Z1390 91) u92 92) u95 95),(R (R (R u91 Z1390 91) u92 92) u95 95)⟩,⟨Z2663,Z6046,Z2663,Z2663⟩,⟨Z3530,(R Z6937 u95 95),Z3530,Z3530⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R Z4728 u127 127),(R Z7758 u64 64),(R u111 (R u79 Z746 79) 111)⟩,⟨Z1715,(R (R Z5407 u114 114) u127 127),Z1715,Z1715⟩,⟨(R u53 Z2763 53),Z6350,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3763,Z7078,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4028 u78 78) u114 114),(R Z7349 u92 92),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1065 117),(R (R Z4890 u78 78) u114 114),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1975,Z5699,Z1975,Z1975⟩,⟨(R u121 Z2979 121),(R Z6722 u95 95),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z307 u15 15),(R Z4309 u127 127),Z7474,(R Z307 u15 15)⟩,⟨(R Z1208 u32 32),(R Z5174 u112 112),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R Z2293 u107 107) u112 112),(R (R Z5846 u112 112) u127 127),(R (R Z2293 u107 107) u112 112),(R (R Z2293 u107 107) u112 112)⟩,⟨Z3353,Z6827,Z3353,Z3353⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4619 u107 107) u127 127),Z7650,(R u68 Z577 68)⟩,⟨Z1472,(R Z5299 u114 114),Z1472,Z1472⟩,⟨Z2683,Z6118,Z2683,Z2683⟩,⟨Z3581,(R Z6981 u64 64),Z3581,Z3581⟩⟩,⟨⟨(R u65 Z840 65),(R Z4768 u78 78),Z7797,(R u65 Z840 65)⟩,⟨Z1789,Z5528,Z1789,Z1789⟩,⟨(R u53 Z2820 53),Z6426,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3808,(R Z7124 u92 92),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4126,(R Z7394 u64 64),(R u68 Z164 68)⟩,⟨Z1108,(R Z5064 u107 107),Z1108,Z1108⟩,⟨Z2045,(R (R (R Z5732 u103 103) u112 112) u114 114),Z2045,Z2045⟩,⟨(R Z3074 u64 64),Z6742,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4418 u127 127),Z7510,(R u68 Z365 68)⟩,⟨(R u57 Z1244 57),Z5190,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2469,(R (R Z5862 u114 114) u127 127),Z2469,Z2469⟩,⟨Z3412,(R Z6854 u95 95),Z3412,Z3412⟩⟩,⟨⟨(R u109 Z644 109),(R Z4676 u114 114),(R Z7677 u64 64),(R u109 Z644 109)⟩,⟨Z1519,Z5338,Z1519,Z1519⟩,⟨(R Z2716 u114 114),Z6210,(R Z2716 u114 114),(R Z2716 u114 114)⟩,⟨Z3633,Z7018,Z3633,Z3633⟩⟩,⟨⟨Z911,(R (R Z4792 u78 78) u112 112),Z7844,Z911⟩,⟨(R u4 Z1838 4),(R Z5556 u107 107),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2891,(R Z6506 u92 92),Z2891,Z2891⟩,⟨Z3862,(R Z7169 u64 64),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3950 u114 114),Z7272,(R u1 Z18 1)⟩,⟨(R u4 Z976 4),(R (R Z4843 u78 78) u114 114),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z5585 u127 127),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u57 Z2914 57),Z6606,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4219 u107 107),Z7430,(R u65 Z213 65)⟩,⟨Z1137,(R Z5108 u112 112),Z1137,Z1137⟩,⟨(R u106 Z2176 106),(R (R (R Z5796 u107 107) u112 112) u114 114),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z3181 u64 64),(R Z6778 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z440,(R (R Z4526 u103 103) u112 112),(R Z7556 u64 64),Z440⟩,⟨Z1320,Z5233,Z1320,Z1320⟩,⟨Z2634,Z5998,Z2634,Z2634⟩,⟨Z3472,Z6903,Z3472,Z3472⟩⟩,⟨⟨Z671,Z4716,(R Z7728 u92 92),Z671⟩,⟨(R u96 (R (R Z1653 u92 92) u95 95) 96),(R Z5386 u107 107),(R u96 (R (R Z1653 u92 92) u95 95) 96),(R u96 (R (R Z1653 u92 92) u95 95) 96)⟩,⟨(R u117 Z2751 117),Z6298,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3696,Z7063,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4005 u78 78) u103 103),(R Z7306 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1023,(R (R Z4871 u78 78) u107 107),Z1023,Z1023⟩,⟨Z1959,(R (R Z5687 u112 112) u114 114),Z1959,Z1959⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),(R Z6670 u64 64),(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩⟩,⟨⟨Z264,(R Z4272 u103 103),(R Z7454 u95 95),Z264⟩,⟨(R Z1179 u95 95),(R (R Z5142 u103 103) u114 114),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2247,(R (R Z5813 u107 107) u127 127),Z2247,Z2247⟩,⟨(R u96 Z3303 96),Z6800,(R u96 Z3303 96),(R u96 Z3303 96)⟩⟩,⟨⟨Z546,(R (R Z4594 u107 107) u112 112),(R Z7633 u92 92),Z546⟩,⟨Z1409,(R (R Z5279 u107 107) u114 114),Z1409,Z1409⟩,⟨Z2668,Z6062,Z2668,Z2668⟩,⟨Z3536,(R Z6945 u64 64),Z3536,Z3536⟩⟩,⟨⟨Z771,(R Z4752 u78 78),(R Z7765 u64 64),Z771⟩,⟨(R Z1736 u42 42),(R Z5411 u127 127),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2787 117),Z6370,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3780,Z7085,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4035 u78 78),Z7360,(R u4 Z151 4)⟩,⟨Z1076,(R Z4894 u78 78),Z1076,Z1076⟩,⟨Z1984,Z5703,Z1984,Z1984⟩,⟨(R u57 Z3001 57),(R Z6730 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z334,(R Z4378 u103 103),Z7479,Z334⟩,⟨(R u96 Z1216 96),(R Z5178 u114 114),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),(R Z5850 u112 112),(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,⟨Z3372,(R Z6833 u92 92),Z3372,Z3372⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4652 u112 112) u114 114),(R (R Z7659 u64 64) u95 95),(R u68 Z590 68)⟩,⟨(R (R Z1497 u95 95) u125 125),Z5308,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨Z2691,Z6138,Z2691,Z2691⟩,⟨Z3586,(R Z6987 u92 92),Z3586,Z3586⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4775 u78 78) u107 107),(R Z7807 u64 64),(R u65 Z851 65)⟩,⟨(R (R Z1816 u103 103) u107 107),(R (R Z5533 u103 103) u107 107),(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨(R u117 Z2836 117),(R Z6450 u92 92),(R u117 Z2836 117),(R u117 Z2836 117)⟩,⟨Z3828,Z7131,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4146 u103 103),(R Z7402 u95 95),(R u68 Z168 68)⟩,⟨Z1116,Z5070,Z1116,Z1116⟩,⟨Z2052,(R (R Z5736 u103 103) u112 112),Z2052,Z2052⟩,⟨Z3086,(R Z6747 u64 64),Z3086,Z3086⟩⟩,⟨⟨(R u68 Z372 68),(R Z4478 u107 107),(R Z7517 u92 92),(R u68 Z372 68)⟩,⟨(R u121 Z1268 121),Z5196,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z5867 u127 127),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3418,Z6865,Z3418,Z3418⟩⟩,⟨⟨Z655,(R Z4682 u114 114),(R Z7684 u64 64),Z655⟩,⟨(R u96 Z1530 96),(R Z5356 u112 112),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u53 Z2724 53),(R Z6230 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3641,Z7023,Z3641,Z3641⟩⟩,⟨⟨(R Z916 u114 114),(R Z4796 u78 78),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u68 Z1854 68),(R Z5567 u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2895,(R Z6526 u92 92),Z2895,Z2895⟩,⟨Z3873,(R Z7191 u92 92),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3977 u78 78),(R Z7286 u64 64),(R u65 Z25 65)⟩,⟨(R u4 Z984 4),(R Z4847 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1935,(R (R Z5657 u103 103) u114 114),Z1935,Z1935⟩,⟨(R u57 Z2920 57),(R Z6626 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z225,(R Z4230 u114 114),(R Z7438 u92 92),Z225⟩,⟨Z1151,Z5113,Z1151,Z1151⟩,⟨(R u106 Z2182 106),(R (R Z5800 u107 107) u112 112),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3200,(R Z6782 u92 92),Z3200,Z3200⟩⟩,⟨⟨(R Z464 u42 42),(R Z4536 u103 103),Z7573,(R Z464 u42 42)⟩,⟨(R Z1336 u92 92),(R Z5251 u112 112),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2639,Z6010,Z2639,Z2639⟩,⟨Z3493,(R Z6916 u64 64),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z732 79),(R Z4720 u127 127),(R Z7737 u95 95),(R u79 Z732 79)⟩,⟨(R u96 (R (R Z1657 u92 92) u95 95) 96),(R (R Z5397 u112 112) u114 114),(R u96 (R (R Z1657 u92 92) u95 95) 96),(R u96 (R (R Z1657 u92 92) u95 95) 96)⟩,⟨(R u53 Z2755 53),(R Z6314 u95 95),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3729,Z7069,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4015 u78 78) u107 107),(R Z7332 u92 92),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1041 53),(R (R (R Z4875 u78 78) u107 107) u127 127),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1966,(R Z5691 u112 112),Z1966,Z1966⟩,⟨(R u57 Z2950 57),Z6694,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z277,(R Z4290 u114 114),(R Z7459 u95 95),Z277⟩,⟨Z1183,(R (R Z5147 u103 103) u127 127),Z1183,Z1183⟩,⟨Z2259,(R (R Z5838 u112 112) u114 114),Z2259,Z2259⟩,⟨Z3317,(R Z6809 u95 95),Z3317,Z3317⟩⟩,⟨⟨(R u4 Z555 4),(R Z4603 u107 107),(R Z7637 u92 92),(R u4 Z555 4)⟩,⟨(R Z1418 u27 27),(R Z5283 u107 107),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2672,Z6082,Z2672,Z2672⟩,⟨Z3547,Z6965,Z3547,Z3547⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R (R Z4759 u78 78) u107 107),(R (R Z7781 u64 64) u95 95),(R (R Z781 u15 15) u32 32)⟩,⟨(R Z1761 u114 114),Z5415,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2806,Z6382,Z2806,Z2806⟩,⟨Z3787,(R Z7094 u64 64),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4040 u78 78),(R (R Z7369 u64 64) u95 95),(R u4 Z156 4)⟩,⟨Z1090,(R Z4898 u78 78),Z1090,Z1090⟩,⟨Z2030,(R Z5707 u127 127),Z2030,Z2030⟩,⟨(R u57 Z3013 57),Z6734,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4396 u112 112),(R Z7485 u64 64),(R u4 Z341 4)⟩,⟨(R u96 Z1222 96),(R (R Z5182 u114 114) u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2364,(R Z5854 u114 114),Z2364,Z2364⟩,⟨Z3378,Z6842,Z3378,Z3378⟩⟩,⟨⟨(R Z620 u15 15),(R Z4666 u112 112),Z7663,(R Z620 u15 15)⟩,⟨Z1505,(R Z5312 u127 127),Z1505,Z1505⟩,⟨Z2699,Z6154,Z2699,Z2699⟩,⟨Z3594,Z6997,Z3594,Z3594⟩⟩,⟨⟨Z873,(R Z4780 u78 78),(R Z7817 u64 64),Z873⟩,⟨(R u4 Z1825 4),(R Z5538 u103 103),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2878,Z6470,Z2878,Z2878⟩,⟨Z3832,(R Z7140 u95 95),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4170,Z7407,(R u68 Z172 68)⟩,⟨Z1122,Z5076,Z1122,Z1122⟩,⟨Z2068,(R (R Z5741 u103 103) u114 114),Z2068,Z2068⟩,⟨Z3099,Z6760,Z3099,Z3099⟩⟩,⟨⟨(R u68 Z379 68),Z4494,(R Z7522 u95 95),(R u68 Z379 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5202 u114 114),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5871 u127 127),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3427,Z6874,Z3427,Z3427⟩⟩,⟨⟨Z659,(R (R Z4690 u114 114) u127 127),(R Z7695 u92 92),Z659⟩,⟨(R u96 Z1539 96),Z5361,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u53 Z2732 53),Z6246,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3671,(R Z7036 u64 64),Z3671,Z3671⟩⟩,⟨⟨(R Z941 u27 27),(R (R Z4815 u78 78) u103 103),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1862 68),(R (R Z5571 u112 112) u127 127),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2900,Z6545,Z2900,Z2900⟩,⟨Z3877,Z7197,Z3877,Z3877⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39036 ok39036)
