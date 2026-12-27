import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s25201 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 112158508154885) (lf 155653) (lf 155653)) (node (lf 1400971) (lf 1080990361923141690) (lf 1400971) (lf 1400971)) (node (lf 12691900407449987498008) (lf 6124985643284297842702) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 1121531562716496056) (lf 127556637229126) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 11476770955) (lf 117653515976732) (lf 11476770955) (lf 11476770955)) (node (lf 34638441930791) (lf 1022395190134030348) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709890961569) (lf 8191048004439824875540) (lf 123709890961569) (lf 123709890961569)) (lf 3227941)) (node (node (lf 83573018345606) (lf 1026916379263418414) (lf 83573018345606) (lf 83573018345606)) (node (lf 14430052551) (lf 1022438072027676698) (lf 14430052551) (lf 14430052551)) (node (lf 136904835899561) (lf 122055857782806) (lf 136904835899561) (lf 136904835899561)) (lf 3285391)) (node (node (lf 10551816850932691550222) (lf 139646433460276) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 62128917192781) (lf 1044959922079203408) (lf 62128917192781) (lf 62128917192781)) (node (lf 1085498367919587504) (lf 114359947362336) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 1026916381478387758))) (node (node (node (lf 1335443) (lf 123153624596485) (lf 1335443) (lf 1335443)) (node (lf 26941189349415) (lf 9371954907919625748556) (lf 26941189349415) (lf 26941189349415)) (node (lf 14967087259) (lf 6125012664882062114830) (lf 14967087259) (lf 14967087259)) (lf 140204310257855)) (node (node (lf 9961448974183116652550) (lf 139646432919580) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11585104751532957909034) (lf 1022398488803180558) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 107598678076773038304280644) (lf 7969849205141493235732) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277113)) (node (node (lf 10805780631) (lf 8855401021365870575662) (lf 10805780631) (lf 10805780631)) (node (lf 14564270279) (lf 1022413883442593828) (lf 14564270279) (lf 14564270279)) (node (lf 614443) (lf 8560081968405024210970) (lf 614443) (lf 614443)) (lf 3187075)) (node (node (lf 11208532131) (lf 1008923970718318646) (lf 11208532131) (lf 11208532131)) (node (lf 132506252353737) (lf 5903597691702104670220) (lf 132506252353737) (lf 132506252353737)) (node (lf 2023651) (lf 127554355527716) (lf 2023651) (lf 2023651)) (lf 125351036878855))) (node (node (node (lf 581639) (lf 1144040758115811430) (lf 581639) (lf 581639)) (node (lf 8781505959783715651750) (lf 1117010363654537302) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6510338135) (lf 8191075022739054264334) (lf 6510338135) (lf 6510338135)) (lf 3227913)) (node (node (lf 10805715087) (lf 1026943867054456860) (lf 10805715087) (lf 10805715087)) (node (lf 17114325167) (lf 1022408384810631188) (lf 17114325167) (lf 17114325167)) (node (lf 131407277777095) (lf 84672461881366) (lf 131407277777095) (lf 131407277777095)) (lf 3342663)) (node (node (lf 18143888236557) (lf 1144009971320455214) (lf 18143888236557) (lf 18143888236557)) (node (lf 100344237589254090412032012) (lf 1022435873809694758) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175177957) (lf 114359544709146) (lf 16175177957) (lf 16175177957)) (lf 95666437472284)) (node (node (lf 783718705347707014) (lf 1144039658134208566) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 134155184308372) (lf 8191048000041778364428) (lf 134155184308372) (lf 134155184308372)) (node (lf 8121147495) (lf 8560118009296671146032) (lf 8121147495) (lf 8121147495)) (lf 126452763508790))) (node (node (node (lf 1646727) (lf 1116988373152940060) (lf 1646727) (lf 1646727)) (node (lf 1450153) (lf 1035953266943115364) (lf 1450153) (lf 1450153)) (node (lf 53332689952801) (lf 8191210130727875624974) (lf 53332689952801) (lf 53332689952801)) (lf 3227927)) (node (node (lf 12013723795) (lf 131949717749788) (lf 12013723795) (lf 12013723795)) (node (lf 13356277955) (lf 1022425977131155478) (lf 13356277955) (lf 13356277955)) (node (lf 66527500755017) (lf 8560081966206000955414) (lf 66527500755017) (lf 66527500755017)) (lf 3375457)) (node (node (lf 2214780943) (lf 1117010363385823284) (lf 2214780943) (lf 2214780943)) (node (lf 14966988999) (lf 1044959920468590648) (lf 14966988999) (lf 14966988999)) (node (lf 16175194287) (lf 7010591498306157215776) (lf 16175194287) (lf 16175194287)) (lf 126450682527751)) (node (node (lf 11342766245) (lf 1117004865827602490) (lf 11342766245) (lf 11342766245)) (node (lf 119311441649815) (lf 8117423153333391573004) (lf 119311441649815) (lf 119311441649815)) (node (lf 66527500640313) (lf 122058139484216) (lf 66527500640313) (lf 66527500640313)) (lf 123154228576314)))) (node (node (node (node (lf 155659) (lf 1008923973335646294) (lf 155659) (lf 155659)) (node (lf 11476967565) (lf 1117024657037197370) (lf 11476967565) (lf 11476967565)) (node (lf 15101272279) (lf 8191020979543525720078) (lf 15101272279) (lf 15101272279)) (node (lf 1007675) (lf 127557308317776) (lf 1007675) (lf 1007675))) (node (node (lf 765696608578928779) (lf 131948911968284) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 93696104730989123407855654) (lf 1022405085738827788) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1013431976714698912) (lf 7010483405318030360596) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3244331)) (node (node (lf 1253401) (lf 95665833558062) (lf 1253401) (lf 1253401)) (node (lf 4899528773) (lf 1022408385615937568) (lf 4899528773) (lf 4899528773)) (node (lf 9150666052579048063144) (lf 7010483408616565243930) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3482023)) (node (node (lf 10551960982613441822734) (lf 126450682773558) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 12396716465226405969936) (lf 1022439175700070488) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1085497268139327664) (lf 122056528871456) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 1144009971790233646))) (node (node (node (lf 106501) (lf 1080989263820882020) (lf 106501) (lf 106501)) (node (lf 34637904994319) (lf 8855446079352376918102) (lf 34637904994319) (lf 34637904994319)) (node (lf 1818778) (lf 7674539167076483022862) (lf 1818778) (lf 1818778)) (lf 140203706269886)) (node (node (lf 1187857) (lf 1035940071326973980) (lf 1187857) (lf 1187857)) (node (lf 94905178124557991190806554) (lf 1022408384407977998) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 134705812644005) (lf 114359142055956) (lf 134705812644005) (lf 134705812644005)) (lf 3440955)) (node (node (lf 12416393365) (lf 1008901982364893230) (lf 12416393365) (lf 12416393365)) (node (lf 15638012101) (lf 1022425978070679588) (lf 15638012101) (lf 15638012101)) (node (lf 1941675) (lf 101165404979226) (lf 1941675) (lf 1941675)) (lf 3416479)) (node (node (lf 1351717) (lf 1117010363385823286) (lf 1351717) (lf 1351717)) (node (lf 14832836805) (lf 8190993956846249820172) (lf 14832836805) (lf 14832836805)) (node (lf 2007157) (lf 7305739406784581795878) (lf 2007157) (lf 2007157)) (lf 136348368306228))) (node (node (node (lf 1630343) (lf 136348368339064) (lf 1630343) (lf 1630343)) (node (lf 1450033) (lf 9150612004428334268512) (lf 1450033) (lf 1450033)) (node (lf 1843423) (lf 90169483231246) (lf 1843423) (lf 1843423)) (lf 3178765)) (node (node (lf 11879456909) (lf 123153624596508) (lf 11879456909) (lf 11879456909)) (node (lf 1564833) (lf 1022425976996937748) (lf 1564833) (lf 1564833)) (node (lf 135805189808295) (lf 7674566193072293806102) (lf 135805189808295) (lf 135805189808295)) (lf 3244369)) (node (node (lf 51129237069837) (lf 136347495350324) (lf 51129237069837) (lf 51129237069837)) (node (lf 130306155323589) (lf 1022418282294476848) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941733) (lf 122056126218266) (lf 1941733) (lf 1941733)) (lf 3489890311)) (node (node (lf 1035923583015338118) (lf 1144040757645852726) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48934106587207) (lf 7674566187574735667212) (lf 48934106587207) (lf 48934106587207)) (node (lf 8523800663) (lf 108863462883376) (lf 8523800663) (lf 8523800663)) (lf 131950455947318))) (node (node (node (lf 1646725) (lf 3892740124) (lf 1646725) (lf 1646725)) (node (lf 16174686377) (lf 1117018060235931748) (lf 16174686377) (lf 16174686377)) (node (lf 53332287299617) (lf 114358739402766) (lf 53332287299617) (lf 53332287299617)) (lf 3473693)) (node (node (lf 10182728842672787832836) (lf 139646433460252) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 13758931139) (lf 1022439171270885398) (lf 13758931139) (lf 13758931139)) (node (lf 66527500738633) (lf 101165136543766) (lf 66527500738633) (lf 66527500738633)) (lf 3514795)) (node (node (lf 6375612431) (lf 1144037459110920244) (lf 6375612431) (lf 6375612431)) (node (lf 16040730767) (lf 15235268670) (lf 16040730767) (lf 16040730767)) (node (lf 2089199) (lf 7969849211738563002400) (lf 2089199) (lf 2089199)) (lf 136348502523932)) (node (node (lf 12416524453) (lf 1035945568885194810) (lf 12416524453) (lf 12416524453)) (node (lf 135804116066455) (lf 107761535320076) (lf 135804116066455) (lf 135804116066455)) (node (lf 113643491687329514818043960) (lf 118760007204926) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 126452763508794)))) (node (node (node (node (lf 1138821) (lf 1117010364392734806) (lf 1138821) (lf 1138821)) (node (lf 1450125) (lf 139646433460282) (lf 1450125) (lf 1450125)) (node (lf 136903762043033) (lf 6124994650483552600078) (lf 136903762043033) (lf 136903762043033)) (node (lf 1711436586065690716) (lf 122060555403356) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 9887797105876965343236) (lf 112155286781980) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 31339772813337) (lf 1022418279878557708) (lf 31339772813337) (lf 31339772813337)) (node (lf 827491) (lf 6789149498030877360148) (lf 827491) (lf 827491)) (lf 3244337)) (node (node (lf 5972893719) (lf 1008901980485533742) (lf 5972893719) (lf 5972893719)) (node (lf 5436416069) (lf 1022425977802244128) (lf 5436416069) (lf 5436416069)) (node (lf 9150666052578913616040) (lf 8560009910810986151962) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3539315)) (node (node (lf 6509830173) (lf 139646432919606) (lf 6509830173) (lf 6509830173)) (node (lf 16174948557) (lf 1044959922884509788) (lf 16174948557) (lf 16174948557)) (node (lf 974947) (lf 6789194542823244169252) (lf 974947) (lf 974947)) (lf 3892740101))) (node (node (node (lf 1155205) (lf 125352647884805) (lf 1155205) (lf 1155205)) (node (lf 91277957943850287122137102) (lf 8486529212276024311894) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 68725987057693) (lf 84671925010446) (lf 68725987057693) (lf 68725987057693)) (lf 3293443)) (node (node (lf 5435957263) (lf 1144026463994478620) (lf 5435957263) (lf 5435957263)) (node (lf 69823216705591) (lf 1022435872199081998) (lf 69823216705591) (lf 69823216705591)) (node (lf 8707908163813707907236) (lf 127553281785876) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3350935)) (node (node (lf 14564139161) (lf 9150620984139798331438) (lf 14564139161) (lf 14564139161)) (node (lf 1486229663507824650) (lf 1044959919126413348) (lf 1486229663507824650) (lf 1486229663507824650)) (node (lf 130857723248810) (lf 7969849208440028119066) (lf 130857723248810) (lf 130857723248810)) (lf 3539325)) (node (node (lf 10773348921001831055364) (lf 1080987063388209206) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14564237461) (lf 7010429357724455305228) (lf 14564237461) (lf 14564237461)) (node (lf 8389566565) (lf 104464745218086) (lf 8389566565) (lf 8389566565)) (lf 139646903238708))) (node (node (node (lf 204817) (lf 95661135872028) (lf 204817) (lf 204817)) (node (lf 11216124826914795094032) (lf 1035951067919859808) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1827031) (lf 8560081961807954444302) (lf 1827031) (lf 1827031)) (lf 3162383)) (node (node (lf 14027202705) (lf 1117018059967332380) (lf 14027202705) (lf 14027202705)) (node (lf 1515697) (lf 1022439171136667668) (lf 1515697) (lf 1515697)) (node (lf 1908841) (lf 87970996813846) (lf 1908841) (lf 1908841)) (lf 3539287)) (node (node (lf 51129237020685) (lf 131948912001076) (lf 51129237020685) (lf 51129237020685)) (node (lf 130306155323533) (lf 1044959919931719728) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523751535) (lf 90170691190816) (lf 8523751535) (lf 8523751535)) (lf 117656804573212)) (node (node (lf 3825541159) (lf 136347764326454) (lf 3825541159) (lf 3825541159)) (node (lf 48934106488855) (lf 7010510422517748121612) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 122057602613296) (lf 7986667575) (lf 7986667575)) (lf 8926494774))) (node (node (node (lf 1384601) (lf 125351036878876) (lf 1384601) (lf 1384601)) (node (lf 3959857203) (lf 9372026979807314968678) (lf 3959857203) (lf 3959857203)) (node (lf 12986944728738600452128) (lf 127552879132686) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3408159)) (node (node (lf 83572884127876) (lf 1026916379263402030) (lf 83572884127876) (lf 83572884127876)) (node (lf 8412634141899923931268) (lf 1022407285701640218) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807751456828358694338600) (lf 8191210135125922136086) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3359079)) (node (node (lf 6375563287) (lf 1144039658134208564) (lf 6375563287) (lf 6375563287)) (node (lf 130856783577286) (lf 1022435875957178438) (lf 130856783577286) (lf 130856783577286)) (node (lf 62129856716849) (lf 7305793446681575456800) (lf 62129856716849) (lf 62129856716849)) (lf 9060712476)) (node (node (lf 15637881001) (lf 1035951066443415610) (lf 15637881001) (lf 15637881001)) (node (lf 1108004270018969750) (lf 114358605185036) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 136905641238745) (lf 108864805060676) (lf 136905641238745) (lf 136905641238745)) (lf 8926494778)))) (node (node (node (node (lf 1204359) (lf 1026943869269082208) (lf 1204359) (lf 1204359)) (node (lf 15906152589) (lf 8412724216084984234060) (lf 15906152589) (lf 15906152589)) (node (lf 16711884953) (lf 8117243010447808053262) (lf 16711884953) (lf 16711884953)) (lf 14093884496544902529086)) (node (node (lf 918813498284261508) (lf 126450682773532) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11511308765289616048152) (lf 1022438071088152588) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1859779) (lf 7010591491709087449108) (lf 1859779) (lf 1859779)) (lf 3522869)) (node (node (lf 3825475609) (lf 1116988373153038382) (lf 3825475609) (lf 3825475609)) (node (lf 7047094345) (lf 1022439171941974048) (lf 7047094345) (lf 7047094345)) (node (lf 909411) (lf 7010510430214329516058) (lf 909411) (lf 909411)) (lf 3424633)) (node (node (lf 15100813465) (lf 1080976068271767606) (lf 15100813465) (lf 15100813465)) (node (lf 16174948497) (lf 15235530846) (lf 16174948497) (lf 16174948497)) (node (lf 111830139851395718072385586) (lf 8560118002699601379364) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 123151745187845))) (node (node (node (lf 1105927) (lf 1117019159478976517) (lf 1105927) (lf 1105927)) (node (lf 131403519221903) (lf 1035945570361720918) (lf 131403519221903) (lf 131403519221903)) (node (lf 1810637) (lf 7010483402019495477262) (lf 1810637) (lf 1810637)) (lf 3547567)) (node (node (lf 3288604689) (lf 1080981565829988380) (lf 3288604689) (lf 3288604689)) (node (lf 4228309039) (lf 1022399588717477908) (lf 4228309039) (lf 4228309039)) (node (lf 57731273252903) (lf 7674539171474529533974) (lf 57731273252903) (lf 57731273252903)) (lf 3162439)) (node (node (lf 3959660571) (lf 1080959576402952238) (lf 3959660571) (lf 3959660571)) (node (lf 51132727140421) (lf 1022421580158320678) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584194637) (lf 104463939911706) (lf 7584194637) (lf 7584194637)) (lf 3441023)) (node (node (lf 56628003282983) (lf 1035953265466703926) (lf 56628003282983) (lf 56628003282983)) (node (lf 16443482261) (lf 7010438364923710062604) (lf 16443482261) (lf 16443482261)) (node (lf 2040053) (lf 120957419880486) (lf 2040053) (lf 2040053)) (lf 117656670355510))) (node (node (node (lf 1106053) (lf 1008901980485435420) (lf 1106053) (lf 1106053)) (node (lf 16174686383) (lf 9372026976508780085344) (lf 16174686383) (lf 16174686383)) (node (lf 1843297) (lf 101164599672846) (lf 1843297) (lf 1843297)) (lf 3277077)) (node (node (lf 10134659219) (lf 1117019159478976540) (lf 10134659219) (lf 10134659219)) (node (lf 104465954111648) (lf 1022405086409916438) (lf 104465954111648) (lf 104465954111648)) (node (lf 57731273498665) (lf 7305658333195195957270) (lf 57731273498665) (lf 57731273498665)) (lf 3277145)) (node (node (lf 2214813719) (lf 963882476215304244) (lf 2214813719) (lf 2214813719)) (node (lf 1062963875027648652) (lf 1022431476971077688) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8523735087) (lf 7010555469509138186272) (lf 8523735087) (lf 8523735087)) (lf 125351036682245)) (node (node (lf 7046766629) (lf 1008918473160097850) (lf 7046766629) (lf 7046766629)) (node (lf 103367511432038939215052822) (lf 7010591487311040937996) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17114783975) (lf 108863999754296) (lf 17114783975) (lf 17114783975)) (lf 139647037456438))) (node (node (node (lf 1006739467) (lf 8321925148) (lf 1006739467) (lf 1006739467)) (node (lf 31339638464533) (lf 1117024657305698416) (lf 31339638464533) (lf 31339638464533)) (node (lf 123710025179345) (lf 8191029990041315360788) (lf 123710025179345) (lf 123710025179345)) (lf 3211553)) (node (node (lf 3691175955) (lf 95661404373038) (lf 3691175955) (lf 3691175955)) (node (lf 12027664485213765386246) (lf 1022421579353014298) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 136904835915977) (lf 114359276273686) (lf 136904835915977) (lf 136904835915977)) (lf 3539303)) (node (node (lf 4228046863) (lf 1117024657037197364) (lf 4228046863) (lf 4228046863)) (node (lf 130856783495310) (lf 15235334214) (lf 130856783495310) (lf 130856783495310)) (node (lf 132507192074449) (lf 8560181050895361425440) (lf 132507192074449) (lf 132507192074449)) (lf 95666437570606)) (node (node (lf 3154468875) (lf 1144037459110920250) (lf 3154468875) (lf 3154468875)) (node (lf 66526963769431) (lf 127552744914956) (lf 66526963769431) (lf 66526963769431)) (node (lf 1121531563521933528) (lf 127556503011396) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 1026932871938015237))))) (node (node (node (node (node (lf 548869) (lf 112159112527948) (lf 548869) (lf 548869)) (node (lf 11745452195) (lf 1117019159478976570) (lf 11745452195) (lf 11745452195)) (node (lf 12691900403601495359512) (lf 7010429358823966933006) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1121530463204868280) (lf 118761215164496) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10403045515) (lf 123151745204252) (lf 10403045515) (lf 10403045515)) (node (lf 34638441930775) (lf 1022398488668962828) (lf 34638441930775) (lf 34638441930775)) (node (lf 123709890896033) (lf 84672327663636) (lf 123709890896033) (lf 123709890896033)) (lf 3260709)) (node (node (lf 963853893275631750) (lf 1035923578652377134) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 15503909063) (lf 1044959918455324698) (lf 15503909063) (lf 15503909063)) (node (lf 136905372803273) (lf 127553416003606) (lf 136905372803273) (lf 136905372803273)) (lf 3375473)) (node (node (lf 10551960982613844508694) (lf 112155286782006) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 62127843418129) (lf 13959454800) (lf 62127843418129) (lf 62127843418129)) (node (lf 8892402629997261095088) (lf 8191327234213792120864) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 1035923580733145134))) (node (node (node (lf 1597587) (lf 123154228805728) (lf 1597587) (lf 1597587)) (node (lf 34637904994347) (lf 9150666036628746534988) (lf 34637904994347) (lf 34637904994347)) (node (lf 1818844) (lf 6789095451536813932558) (lf 1818844) (lf 1818844)) (lf 140203773386943)) (node (node (lf 11745239183) (lf 963882476215304220) (lf 11745239183) (lf 11745239183)) (node (lf 11585104751532957909018) (lf 1022399588314824718) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 107598678076773038304280612) (lf 8117423157731438084116) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3309881)) (node (node (lf 12416393367) (lf 9150548926545760272430) (lf 12416393367) (lf 12416393367)) (node (lf 15638012103) (lf 1022418281489170468) (lf 15638012103) (lf 15638012103)) (node (lf 109412288176133264657432618) (lf 96767358402586) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3219847)) (node (node (lf 12013838499) (lf 1026938369496236086) (lf 12013838499) (lf 12013838499)) (node (lf 132506252353681) (lf 6124958620587021942796) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023603) (lf 6789194543922755797030) (lf 2023603) (lf 2023603)) (lf 126452763508788))) (node (node (node (lf 1171591) (lf 131949717749765) (lf 1171591) (lf 1171591)) (node (lf 8781442908838841073806) (lf 1144031961553010774) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8523620447) (lf 87970459942926) (lf 8523620447) (lf 8523620447)) (lf 3260681)) (node (node (lf 11879456911) (lf 1035951066443415580) (lf 11879456911) (lf 11879456911)) (node (lf 17047216302) (lf 1022413882368851988) (lf 17047216302) (lf 17047216302)) (node (lf 131407277777063) (lf 6125039690877872898070) (lf 131407277777063) (lf 131407277777063)) (lf 3342667)) (node (node (lf 51129505521691) (lf 123151745204276) (lf 51129505521691) (lf 51129505521691)) (node (lf 100344827939109294114947084) (lf 1022438072832983078) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175177933) (lf 8191327230915257237530) (lf 16175177933) (lf 16175177933)) (lf 95666571690012)) (node (node (lf 8486285992611741450374) (lf 1080990361923141686) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 134154915709076) (lf 84671790792716) (lf 134154915709076) (lf 134154915709076)) (node (lf 8121147479) (lf 101166881374256) (lf 8121147479) (lf 8121147479)) (lf 131948911968261))) (node (node (node (lf 1187973) (lf 95665833492508) (lf 1187973) (lf 1187973)) (node (lf 1450129) (lf 9371981942711529554020) (lf 1450129) (lf 1450129)) (node (lf 53332555800657) (lf 104463134605326) (lf 53332555800657) (lf 53332555800657)) (lf 3277079)) (node (node (lf 12013756563) (lf 1144046255204073500) (lf 12013756563) (lf 12013756563)) (node (lf 124258103099587) (lf 1022431474689376278) (lf 124258103099587) (lf 124258103099587)) (node (lf 66527500754985) (lf 96767089967126) (lf 66527500754985) (lf 66527500754985)) (lf 3408225)) (node (node (lf 4228128791) (lf 1035951066443415604) (lf 4228128791) (lf 4228128791)) (node (lf 14027382927) (lf 15235219512) (lf 14027382927) (lf 14027382927)) (node (lf 17114718439) (lf 7969822190140798730272) (lf 17114718439) (lf 17114718439)) (lf 126452897726492)) (node (node (lf 11879653543) (lf 112158508154938) (lf 11879653543) (lf 11879653543)) (node (lf 135804250415255) (lf 8191210129628363997196) (lf 135804250415255) (lf 135804250415255)) (node (lf 13872496543863466164312) (lf 127555697705016) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 125351036928005)))) (node (node (node (node (lf 548875) (lf 1026938371845161046) (lf 548875) (lf 548875)) (node (lf 1400973) (lf 131949717749818) (lf 1400973) (lf 1400973)) (node (lf 14564384969) (lf 81373390077966) (lf 14564384969) (lf 14564384969)) (node (lf 14020088513050675347548) (lf 120960775323736) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1155085) (lf 136347495350300) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407855638) (lf 1022407284762116108) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1013431976446263456) (lf 7969714097152671875092) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3457327)) (node (node (lf 1677910037) (lf 1144009971319881774) (lf 1677910037) (lf 1677910037)) (node (lf 5436416071) (lf 1022413883174158368) (lf 5436416071) (lf 5436416071)) (node (lf 8855486620552901755048) (lf 7674566195271317061658) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3359091)) (node (node (lf 1318945) (lf 131948912001078) (lf 1318945) (lf 1318945)) (node (lf 12396716473473078722576) (lf 1044959922616074328) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 974965) (lf 127554087092256) (lf 974965) (lf 974965)) (lf 1144009971924451374))) (node (node (node (lf 172037) (lf 1117018059967332357) (lf 172037) (lf 172037)) (node (lf 34637770711055) (lf 9150593984532266614870) (lf 34637770711055) (lf 34637770711055)) (node (lf 1810525) (lf 7969687072256372719630) (lf 1810525) (lf 1810525)) (lf 1148553160883421374)) (node (node (lf 1140973581) (lf 1080976068271767580) (lf 1140973581) (lf 1140973581)) (node (lf 1564735) (lf 1022418280012775438) (lf 1564735) (lf 1564735)) (node (lf 128108474179749) (lf 118757188632596) (lf 128108474179749) (lf 128108474179749)) (lf 3473723)) (node (node (lf 14563877013) (lf 9371954891426951331886) (lf 14563877013) (lf 14563877013)) (node (lf 14564335817) (lf 1022431475628900388) (lf 14564335817) (lf 14564335817)) (node (lf 1958115) (lf 7231979445490303877146) (lf 1958115) (lf 1958115)) (lf 3441021)) (node (node (lf 55528894275619) (lf 117656066375734) (lf 55528894275619) (lf 55528894275619)) (node (lf 16443482329) (lf 78074720927756) (lf 16443482329) (lf 16443482329)) (node (lf 8389599349) (lf 7674674288259443916838) (lf 8389599349) (lf 8389599349)) (lf 136347495333895))) (node (node (node (lf 204807) (lf 1144050653720461432) (lf 204807) (lf 204807)) (node (lf 62125695688745) (lf 9371972933313251541088) (lf 62125695688745) (lf 62125695688745)) (node (lf 17114603743) (lf 91268994875406) (lf 17114603743) (lf 17114603743)) (lf 3195149)) (node (node (lf 14026940557) (lf 1144037459110920220) (lf 14026940557) (lf 14026940557)) (node (lf 12819308721) (lf 1022431474555158548) (lf 12819308721) (lf 12819308721)) (node (lf 9076870068535266394310) (lf 7969714098252183502870) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3260753)) (node (node (lf 18143888187405) (lf 8321941556) (lf 18143888187405) (lf 18143888187405)) (node (lf 114912724033677) (lf 1022431476434206768) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941709) (lf 127553684439066) (lf 1941709) (lf 1941709)) (lf 8925921308)) (node (node (lf 1384489) (lf 1117024657037197366) (lf 1384489) (lf 1384489)) (node (lf 48934106587159) (lf 8191075021639542636556) (lf 48934106587159) (lf 48934106587159)) (node (lf 8523800631) (lf 114361021104176) (lf 8523800631) (lf 8523800631)) (lf 136347495350277))) (node (node (node (lf 1253521) (lf 112155286732828) (lf 1253521) (lf 1253521)) (node (lf 16174686353) (lf 9372063007504822370404) (lf 16174686353) (lf 16174686353)) (node (lf 12986944728738600517712) (lf 118756785979406) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3490077)) (node (node (lf 10182836929063844724740) (lf 95661404356654) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 15369543875) (lf 1044959918186889238) (lf 15369543875) (lf 15369543875)) (node (lf 66527500738601) (lf 7674701301061115166742) (lf 66527500738601) (lf 66527500738601)) (lf 3375461)) (node (node (lf 6375858209) (lf 1035953265466703924) (lf 6375858209) (lf 6375858209)) (node (lf 16040845511) (lf 1022425980218163268) (lf 16040845511) (lf 16040845511)) (node (lf 17114718383) (lf 8117423164328507850784) (lf 17114718383) (lf 17114718383)) (lf 8321728517)) (node (node (lf 15637749925) (lf 1080981565829988410) (lf 15637749925) (lf 15637749925)) (node (lf 1108007568621101254) (lf 7674737324360576057356) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 136905775456473) (lf 120959030493246) (lf 136905775456473) (lf 136905775456473)) (lf 126450682773511)))) (node (node (node (node (lf 1204357) (lf 117656670666838) (lf 1204357) (lf 1204357)) (node (lf 1941681) (lf 8265105227498765598796) (lf 1941681) (lf 1941681)) (node (lf 15101272265) (lf 7010438366023221690382) (lf 15101272265) (lf 15101272265)) (node (lf 14020088513050675347548) (lf 127558113624156) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 9887797112474236461060) (lf 117653516009500) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 66524279136309) (lf 1022425976460066828) (lf 66524279136309) (lf 66524279136309)) (node (lf 843875) (lf 7010510426915794632724) (lf 843875) (lf 843875)) (lf 3309873)) (node (node (lf 2214797333) (lf 1026916379263451182) (lf 2214797333) (lf 2214797333)) (node (lf 5973286981) (lf 1022431475360464928) (lf 5973286981) (lf 5973286981)) (node (lf 909421) (lf 87971265249306) (lf 909421) (lf 909421)) (lf 3252619)) (node (node (lf 6509830169) (lf 963882476215304246) (lf 6509830169) (lf 6509830169)) (node (lf 14027432081) (lf 15235514460) (lf 14027432081) (lf 14027432081)) (node (lf 974899) (lf 7010555471708161441828) (lf 974899) (lf 974899)) (lf 8925954100))) (node (node (node (lf 1220741) (lf 125353252061284) (lf 1220741) (lf 1220741)) (node (lf 91277957943849737030778894) (lf 9150611998930776129622) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 68725718491165) (lf 6051252710184853962766) (lf 68725718491165) (lf 68725718491165)) (lf 3326211)) (node (node (lf 2214731789) (lf 1008923970718318620) (lf 2214731789) (lf 2214731789)) (node (lf 4228341807) (lf 1022438071222370318) (lf 4228341807) (lf 4228341807)) (node (lf 9003056068993060733092) (lf 5903651740395191353366) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3547567)) (node (node (lf 1269787) (lf 1035923580129165358) (lf 1269787) (lf 1269787)) (node (lf 1679437) (lf 15235055652) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 8117423161029972967450) (lf 1941613) (lf 1941613)) (lf 3359103)) (node (node (lf 15369314469) (lf 1117015860944044086) (lf 15369314469) (lf 15369314469)) (node (lf 16443449493) (lf 8191020978444014092300) (lf 16443449493) (lf 16443449493)) (node (lf 8389566517) (lf 108862791794726) (lf 8389566517) (lf 8389566517)) (lf 3892756485))) (node (node (node (lf 598033) (lf 95661404307484) (lf 598033) (lf 598033)) (node (lf 1369155862660448272) (lf 9371981940512506298464) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 17114587351) (lf 96766553096206) (lf 17114587351) (lf 17114587351)) (lf 3244303)) (node (node (lf 1204243) (lf 125352647884828) (lf 1204243) (lf 1204243)) (node (lf 1515681) (lf 1044959918052671508) (lf 1515681) (lf 1515681)) (node (lf 62129454243941) (lf 90170020102166) (lf 62129454243941) (lf 62129454243941)) (lf 3178841)) (node (node (lf 10478164982626875817996) (lf 136347495383092) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 121509793800333) (lf 15235153968) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584210991) (lf 6494001599448057430048) (lf 7584210991) (lf 7584210991)) (lf 123151744991237)) (node (node (lf 7046766631) (lf 1144050653250650166) (lf 7046766631) (lf 7046766631)) (node (lf 52232641372183) (lf 7010555458514021908492) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114800375) (lf 127555160834096) (lf 17114800375) (lf 17114800375)) (lf 139646432886789))) (node (node (node (lf 1646745) (lf 126450682724380) (lf 1646745) (lf 1646745)) (node (lf 3959873587) (lf 1117019159747559526) (lf 3959873587) (lf 3959873587)) (node (lf 12986944727638820388896) (lf 5903633724897170210836) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3440927)) (node (node (lf 1237015) (lf 1080959575597154350) (lf 1237015) (lf 1237015)) (node (lf 1630279) (lf 1022408385213284378) (lf 1630279) (lf 1630279)) (node (lf 132506789404901) (lf 104463671476246) (lf 132506789404901) (lf 132506789404901)) (lf 3408231)) (node (node (lf 4228079631) (lf 1080990361923141684) (lf 4228079631) (lf 4228079631)) (node (lf 122059750949006) (lf 1022438074980466758) (lf 122059750949006) (lf 122059750949006)) (node (lf 62129454063665) (lf 7674728328156437577760) (lf 62129454063665) (lf 62129454063665)) (lf 139646903238684)) (node (node (lf 8560118009301034123428) (lf 1080987063388209210) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1108007568553853078) (lf 118756651761676) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905641238713) (lf 114362363281476) (lf 136905641238713) (lf 136905641238713)) (lf 139646432919557)))) (node (node (node (node (lf 1204363) (lf 1035951068658057312) (lf 1204363) (lf 1204363)) (node (lf 1941645) (lf 8855446073854818779212) (lf 1941645) (lf 1941645)) (node (lf 136904298930377) (lf 82472901722126) (lf 136904298930377) (lf 136904298930377)) (lf 14093884496544902398014)) (node (node (lf 1171471) (lf 131948912001052) (lf 1171471) (lf 1171471)) (node (lf 16711622825) (lf 1022439170599796748) (lf 16711622825) (lf 16711622825)) (node (lf 1859747) (lf 7969822183543728963604) (lf 1859747) (lf 1859747)) (lf 3408183)) (node (node (lf 5972959257) (lf 95665833590830) (lf 5972959257) (lf 5972959257)) (node (lf 7047159881) (lf 1044959918857977888) (lf 7047159881) (lf 7047159881)) (node (lf 909387) (lf 91269800181786) (lf 909387) (lf 909387)) (lf 3449251)) (node (node (lf 15100813457) (lf 1117004865827602486) (lf 15100813457) (lf 15100813457)) (node (lf 132506252353741) (lf 15570108515) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023669) (lf 104464611000356) (lf 2023669) (lf 2023669)) (lf 123154228576308))) (node (node (node (lf 122887) (lf 1117019159478976519) (lf 122887) (lf 122887)) (node (lf 105015105904783) (lf 9150666042126304673878) (lf 105015105904783) (lf 105015105904783)) (node (lf 15101305037) (lf 7674566188674247294990) (lf 15101305037) (lf 15101305037)) (lf 3383707)) (node (node (lf 5436088337) (lf 1117010363385823260) (lf 5436088337) (lf 5436088337)) (node (lf 69823216672815) (lf 1022401787740766228) (lf 69823216672815) (lf 69823216672815)) (node (lf 108203214782563847118798918) (lf 7969687076654419230742) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3211591)) (node (node (lf 3959644171) (lf 9372026949020989390894) (lf 3959644171) (lf 3959644171)) (node (lf 44535388872717) (lf 1022424878693253158) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501029) (lf 107762474844186) (lf 8389501029) (lf 8389501029)) (lf 3473791)) (node (node (lf 56628003266595) (lf 1080989262411497526) (lf 56628003266595) (lf 56628003266595)) (node (lf 16443285653) (lf 8191029985643268849676) (lf 16443285653) (lf 16443285653)) (node (lf 2007269) (lf 122056931524646) (lf 2007269) (lf 2007269)) (lf 123154228576310))) (node (node (node (lf 1187975) (lf 1026916379263352860) (lf 1187975) (lf 1187975)) (node (lf 11879702697) (lf 1117015861212676192) (lf 11879702697) (lf 11879702697)) (node (lf 53332690051105) (lf 7674701296663068655630) (lf 53332690051105) (lf 53332690051105)) (lf 3293461)) (node (node (lf 10403094675) (lf 126452159528988) (lf 10403094675) (lf 10403094675)) (node (lf 1597507) (lf 1022407285433204758) (lf 1597507) (lf 1597507)) (node (lf 66528037642343) (lf 8560036930209727168534) (lf 66528037642343) (lf 66528037642343)) (lf 3293529)) (node (node (lf 2214813711) (lf 1008918473160097844) (lf 2214813711) (lf 2214813711)) (node (lf 1062970472298815628) (lf 1022435875017654328) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 16175194343) (lf 7674638256163890004000) (lf 16175194343) (lf 16175194343)) (lf 125353251864604)) (node (node (lf 3825606697) (lf 1026932871938015290) (lf 3825606697) (lf 3825606697)) (node (lf 122610110881991) (lf 101164465455116) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114783959) (lf 114361557975096) (lf 17114783959) (lf 17114783959)) (lf 112155286781957))) (node (node (node (lf 1812045835) (lf 139646432870428) (lf 1812045835) (lf 1812045835)) (node (lf 11363716797751741530148) (lf 9372063014101892137072) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 123710025179297) (lf 82473304375316) (lf 123710025179297) (lf 123710025179297)) (lf 3244321)) (node (node (lf 5838659603) (lf 918829986595913774) (lf 5838659603) (lf 5838659603)) (node (lf 12027736542807803314182) (lf 1022425977399590938) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 136904835915945) (lf 8191327228716233981974) (lf 136904835915945) (lf 136904835915945)) (lf 3260777)) (node (node (lf 6375530511) (lf 131949717749812) (lf 6375530511) (lf 6375530511)) (node (lf 1712209) (lf 1022435876628267088) (lf 1712209) (lf 1712209)) (node (lf 132507057856721) (lf 108862389141536) (lf 132507057856721) (lf 132507057856721)) (lf 918829990421299246)) (node (node (lf 10994520702000933650442) (lf 1035953265466703930) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 66526426882073) (lf 5534689832924518449166) (lf 66526426882073) (lf 66526426882073)) (node (lf 1121531563521933496) (lf 114362497499206) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 1026932874152804428))))) (node (node (node (node (node (lf 155655) (lf 1144026464464650316) (lf 155655) (lf 155655)) (node (lf 11879669925) (lf 126452159529018) (lf 11879669925) (lf 11879669925)) (node (lf 103972048137830297584074776) (lf 7305577264003856629774) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1024123) (lf 120960238452816) (lf 1024123) (lf 1024123))) (node (node (lf 11476787339) (lf 125351036895260) (lf 11476787339) (lf 11476787339)) (node (lf 31339772698647) (lf 1022399588180606988) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709622460577) (lf 6051252713483388846100) (lf 123709622460577) (lf 123709622460577)) (lf 3309861)) (node (node (lf 117657945956486) (lf 1080959575597170734) (lf 117657945956486) (lf 117657945956486)) (node (lf 8486466154191170060422) (lf 15234973722) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803241) (lf 6051252716781923729434) (lf 136905372803241) (lf 136905372803241)) (lf 3408241)) (node (node (lf 10551960982613844508686) (lf 123151745237046) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 62128917192777) (lf 15235416144) (lf 62128917192777) (lf 62128917192777)) (node (lf 1085498367919390896) (lf 118757993938976) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 1080959577006932014))) (node (node (node (lf 1597603) (lf 1144037459580928096) (lf 1597603) (lf 1597603)) (node (lf 34637904994343) (lf 9372026965513663807564) (lf 34637904994343) (lf 34637904994343)) (node (lf 14899970202) (lf 7010456380421731205134) (lf 14899970202) (lf 14899970202)) (lf 140204243271902)) (node (node (lf 11745222795) (lf 1008918473160097820) (lf 11745222795) (lf 11745222795)) (node (lf 11585104751532957843482) (lf 1022401787338113038) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 107598678076771388835266596) (lf 8191210134026410508308) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3359035)) (node (node (lf 14563877015) (lf 963865986091106350) (lf 14563877015) (lf 14563877015)) (node (lf 14027399365) (lf 1022421580024102948) (lf 14027399365) (lf 14027399365)) (node (lf 1958125) (lf 7010591495007622332442) (lf 1958125) (lf 1958125)) (lf 3375485)) (node (node (lf 11476983971) (lf 1035945568885194806) (lf 11476983971) (lf 11476983971)) (node (lf 8855446076609772716176) (lf 7010402336126691033100) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1859763) (lf 8560081975002093977638) (lf 1859763) (lf 1859763)) (lf 131948911951877))) (node (node (node (lf 1237127) (lf 131950321827952) (lf 1237127) (lf 1237127)) (node (lf 8781505959783715651726) (lf 8486529217773582450784) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8523604055) (lf 7010501416418004992014) (lf 8523604055) (lf 8523604055)) (lf 3293449)) (node (node (lf 14026940559) (lf 1080987063388209180) (lf 14026940559) (lf 14026940559)) (node (lf 1564857) (lf 1022418280415428628) (lf 1564857) (lf 1564857)) (node (lf 135805324288199) (lf 6789122477532624715798) (lf 135805324288199) (lf 135805324288199)) (lf 3457357)) (node (node (lf 15944730714125) (lf 125351036895284) (lf 15944730714125) (lf 15944730714125)) (node (lf 100344827939109294114897932) (lf 1044959919260631078) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1974509) (lf 118757591285786) (lf 1974509) (lf 1974509)) (lf 3489890309)) (node (node (lf 1035920284480454790) (lf 1117019159478976566) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 134155184144532) (lf 6493974566855176880140) (lf 134155184144532) (lf 134155184144532)) (node (lf 8121147447) (lf 104465416306736) (lf 8121147447) (lf 8121147447)) (lf 131950321729590))) (node (node (node (lf 1253509) (lf 1144009971319816220) (lf 1253509) (lf 1253509)) (node (lf 1974449) (lf 1080989263216902244) (lf 1974449) (lf 1974449)) (node (lf 53332555800609) (lf 107761669537806) (lf 53332555800609) (lf 53332555800609)) (lf 3375389)) (node (node (lf 801725406134829203) (lf 136347764326428) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 1613893) (lf 1022435872735952918) (lf 1613893) (lf 1613893)) (node (lf 66528037642341) (lf 7010591492808599076886) (lf 66528037642341) (lf 66528037642341)) (lf 3473761)) (node (node (lf 6375612439) (lf 1117015860944044084) (lf 6375612439) (lf 6375612439)) (node (lf 16040845521) (lf 1022439173955239998) (lf 16040845521) (lf 16040845521)) (node (lf 1958119) (lf 101165807632416) (lf 1958119) (lf 1958119)) (lf 131948911755271)) (node (node (lf 12416524455) (lf 1144026463994478650) (lf 12416524455) (lf 12416524455)) (node (lf 122609976533143) (lf 104463000387596) (lf 122609976533143) (lf 122609976533143)) (node (lf 13872496543863466164280) (lf 108864402407486) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 125353251864634)))) (node (node (node (node (lf 548883) (lf 1035945571099918422) (lf 548883) (lf 548883)) (node (lf 1450149) (lf 1144046255204073530) (lf 1450149) (lf 1450149)) (node (lf 16711885015) (lf 5682272792713718054926) (lf 16711885015) (lf 16711885015)) (node (lf 1711436586065756268) (lf 122060286967896) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 9887580933094851559428) (lf 8321941532) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 93696104730988573316399126) (lf 1022408384273760268) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1013430876934635680) (lf 8191075026037589147668) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3522863)) (node (node (lf 2214797335) (lf 918829986595946542) (lf 2214797335) (lf 2214797335)) (node (lf 5973286983) (lf 1022418281220735008) (lf 5973286983) (lf 5973286983)) (node (lf 9150634525732254580904) (lf 7969714100451206758426) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3391859)) (node (node (lf 2214830105) (lf 136347495383094) (lf 2214830105) (lf 2214830105)) (node (lf 101553901350691461164236816) (lf 15235481688) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 958547) (lf 6789149506826970382372) (lf 958547) (lf 958547)) (lf 3624304645))) (node (node (node (lf 303109) (lf 1117018060839911524) (lf 303109) (lf 303109)) (node (lf 91277957943850287122169894) (lf 1008923972597448790) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 68725987057741) (lf 8191048001141289992206) (lf 68725987057741) (lf 68725987057741)) (lf 3162371)) (node (node (lf 2214731791) (lf 1117004865827602460) (lf 2214731791) (lf 2214731791)) (node (lf 34638576148527) (lf 1022425976594284558) (lf 34638576148527) (lf 34638576148527)) (node (lf 9003074085041039229124) (lf 120956211920916) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3506491)) (node (node (lf 12416458905) (lf 9150611976940543574062) (lf 12416458905) (lf 12416458905)) (node (lf 15638077641) (lf 1022435873675477028) (lf 15638077641) (lf 15638077641)) (node (lf 1958059) (lf 7305766421785276301338) (lf 1958059) (lf 1958059)) (lf 3473789)) (node (node (lf 55528894308389) (lf 1026943867054456886) (lf 55528894308389) (lf 55528894308389)) (node (lf 14832836757) (lf 5903624713299868942348) (lf 14832836757) (lf 14832836757)) (node (lf 8121131109) (lf 8560118003799113007142) (lf 8121131109) (lf 8121131109)) (lf 8321925125))) (node (node (node (lf 335879) (lf 139646903238780) (lf 335879) (lf 335879)) (node (lf 62125695688721) (lf 8855473106447699329120) (lf 62125695688721) (lf 62125695688721)) (node (lf 15101321431) (lf 7010555459613533536270) (lf 15101321431) (lf 15101321431)) (lf 3244301)) (node (node (lf 11879587985) (lf 1035953265466703900) (lf 11879587985) (lf 11879587985)) (node (lf 12819308705) (lf 1022435872601735188) (lf 12819308705) (lf 12819308705)) (node (lf 9076870068535266394278) (lf 8117288050842128351254) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408215)) (node (node (lf 51129505521685) (lf 112155286782004) (lf 51129505521685) (lf 51129505521685)) (node (lf 130306960662733) (lf 1022435874480783408) (lf 130306960662733) (lf 130306960662733)) (node (lf 1957999) (lf 6493992592248802672672) (lf 1957999) (lf 1957999)) (lf 8925954076)) (node (node (lf 2751782949) (lf 131949717749814) (lf 2751782949) (lf 2751782949)) (node (lf 52232775721031) (lf 87970325725196) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798679) (lf 118759067680816) (lf 7986798679) (lf 7986798679)) (lf 136348368306230))) (node (node (node (lf 1384593) (lf 117653515960348) (lf 1384593) (lf 1384593)) (node (lf 1466419) (lf 9150666050922397696102) (lf 1466419) (lf 1466419)) (node (lf 106389051217826615441096736) (lf 120955809267726) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3522845)) (node (node (lf 10182836931263069331460) (lf 918829986595897390) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 13758963909) (lf 15234940950) (lf 13758963909) (lf 13758963909)) (node (lf 66528037642313) (lf 7969849206241004863510) (lf 66528037642313) (lf 66528037642313)) (lf 3424613)) (node (node (lf 1812127759) (lf 1080989262411497524) (lf 1812127759) (lf 1812127759)) (node (lf 14966907023) (lf 15235317828) (lf 14966907023) (lf 14966907023)) (node (lf 1958063) (lf 8191210140623480274976) (lf 1958063) (lf 1958063)) (lf 8926494748)) (node (node (lf 12416589993) (lf 1144031961552699450) (lf 12416589993) (lf 12416589993)) (node (lf 999917878962077846) (lf 7969885229540465754124) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 136905775456441) (lf 122058542137406) (lf 136905775456441) (lf 136905775456441)) (lf 131948912001029)))) (node (node (node (node (lf 1335429) (lf 1144031962022789206) (lf 1335429) (lf 1335429)) (node (lf 1351821) (lf 8486466156383682871372) (lf 1351821) (lf 1351821)) (node (lf 16711950553) (lf 7674521152677973508110) (lf 16711950553) (lf 16711950553)) (node (lf 2089087) (lf 127558247841886) (lf 2089087) (lf 2089087))) (node (node (lf 13758472331) (lf 123151745237020) (lf 13758472331) (lf 13758472331)) (node (lf 94300641405253634983526424) (lf 1022431474018287628) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1876195) (lf 7010555462912068419604) (lf 1876195) (lf 1876195)) (lf 3391797)) (node (node (lf 3825410069) (lf 1035923578652409902) (lf 3825410069) (lf 3825410069)) (node (lf 7047028805) (lf 1022435873407041568) (lf 7047028805) (lf 7047028805)) (node (lf 893003) (lf 7010501423015074758682) (lf 893003) (lf 893003)) (lf 3375481)) (node (node (lf 6509830161) (lf 1008918473160097846) (lf 6509830161) (lf 6509830161)) (node (lf 16174948553) (lf 1044959923018727518) (lf 16174948553) (lf 16174948553)) (node (lf 811059) (lf 8560081973902582349860) (lf 811059) (lf 811059)) (lf 112155286732805))) (node (node (node (lf 1351813) (lf 1144039658604183652) (lf 1351813) (lf 1351813)) (node (lf 97318524510351) (lf 8855473100950141190230) (lf 97318524510351) (lf 97318524510351)) (node (lf 1843421) (lf 6493974567954688507918) (lf 1843421) (lf 1843421)) (lf 3416479)) (node (node (lf 3288473613) (lf 1026938369496236060) (lf 3288473613) (lf 3288473613)) (node (lf 69823216705583) (lf 1044959917650018318) (lf 69823216705583) (lf 69823216705583)) (node (lf 9003074083391570215076) (lf 6493947550754970746902) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3195205)) (node (node (lf 1946378259) (lf 9371981913024715604014) (lf 1946378259) (lf 1946378259)) (node (lf 51132458688581) (lf 1022413883576811558) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584194661) (lf 8191210137324945391642) (lf 7584194661) (lf 7584194661)) (lf 3383707)) (node (node (lf 1026913085091496068) (lf 123153624596534) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 16443482309) (lf 81373255860236) (lf 16443482309) (lf 16443482309)) (node (lf 7852564533) (lf 114360350015526) (lf 7852564533) (lf 7852564533)) (lf 8925954102))) (node (node (node (lf 598041) (lf 918829986595848220) (lf 598041) (lf 598041)) (node (lf 1450159) (lf 9150666047623862812768) (lf 1450159) (lf 1450159)) (node (lf 2089183) (lf 7010591488410552565774) (lf 2089183) (lf 2089183)) (lf 3195157)) (node (node (lf 1543675923) (lf 1144039658134208540) (lf 1543675923) (lf 1543675923)) (node (lf 1450145) (lf 15234924564) (lf 1450145) (lf 1450145)) (node (lf 66527500755045) (lf 6494001593950499291158) (lf 66527500755045) (lf 66527500755045)) (lf 3211609)) (node (node (lf 10478164980977407000588) (lf 8321974324) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1062970472298815684) (lf 1022421581366280248) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 8523735143) (lf 6789149504627947126816) (lf 8523735143) (lf 8523735143)) (lf 123154228576284)) (node (node (lf 3288670245) (lf 139646433460278) (lf 3288670245) (lf 3288670245)) (node (lf 103367511432038939215151174) (lf 7674638245168773726220) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130791) (lf 8191210153817619808312) (lf 16712130791) (lf 16712130791)) (lf 139646903238710))) (node (node (node (lf 1646761) (lf 131948911951900) (lf 1646761) (lf 1646761)) (node (lf 3959840803) (lf 9372063008604333998182) (lf 3959840803) (lf 3959840803)) (node (lf 123710025212121) (lf 6789077440436839301140) (lf 123710025212121) (lf 123710025212121)) (lf 3490079)) (node (node (lf 1677910035) (lf 1116988373152989230) (lf 1677910035) (lf 1677910035)) (node (lf 56630687899719) (lf 1022413882771505178) (lf 56630687899719) (lf 56630687899719)) (node (lf 136904835916005) (lf 107762206408726) (lf 136904835916005) (lf 136904835916005)) (lf 3424615)) (node (node (lf 6375563279) (lf 1117019159478976564) (lf 6375563279) (lf 6375563279)) (node (lf 130855843971214) (lf 1022439174492110918) (lf 130855843971214) (lf 130855843971214)) (node (lf 13577312605488510992464) (lf 7969876233336327274528) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 95666437521454)) (node (node (lf 1400875) (lf 1117015860944044090) (lf 1400875) (lf 1400875)) (node (lf 1777753) (lf 120955675049996) (lf 1777753) (lf 1777753)) (node (lf 136905641107641) (lf 120959433146436) (lf 136905641107641) (lf 136905641107641)) (lf 139646903238714)))) (node (node (node (node (lf 1335435) (lf 1080987064797626464) (lf 1335435) (lf 1335435)) (node (lf 1062946280492531852) (lf 9150593979034708475980) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 136904298930329) (lf 5903651735997144842254) (lf 136904298930329) (lf 136904298930329)) (lf 14093884496544365527102)) (node (node (lf 3154255887) (lf 136347495383068) (lf 3154255887) (lf 3154255887)) (node (lf 16711622809) (lf 1044959917515800588) (lf 16711622809) (lf 16711622809)) (node (lf 1876069) (lf 101165002326036) (lf 1876069) (lf 1876069)) (lf 3424567)) (node (node (lf 5973155865) (lf 1144009971319914542) (lf 5973155865) (lf 5973155865)) (node (lf 13490512069) (lf 15235022880) (lf 13490512069) (lf 13490512069)) (node (lf 909355) (lf 7010555466210603302938) (lf 909355) (lf 909355)) (lf 3473785)) (node (node (lf 123156108083344) (lf 112158508154934) (lf 123156108083344) (lf 123156108083344)) (node (lf 123709085556881) (lf 15571116136) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007267) (lf 114360215797796) (lf 2007267) (lf 2007267)) (lf 125351036878853))) (node (node (node (lf 188423) (lf 126452763689062) (lf 188423) (lf 188423)) (node (lf 105015105872015) (lf 1080981566635507798) (lf 105015105872015) (lf 105015105872015)) (node (lf 1826911) (lf 7969714093854136991758) (lf 1826911) (lf 1826911)) (lf 3178761)) (node (node (lf 5436219409) (lf 117656066375708) (lf 5436219409) (lf 5436219409)) (node (lf 8523341879) (lf 1022405086275698708) (lf 8523341879) (lf 8523341879)) (node (lf 108203214782563847118798886) (lf 8191048005539336503318) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3227975)) (node (node (lf 10403070090) (lf 1116988373421981742) (lf 10403070090) (lf 10403070090)) (node (lf 51132727140365) (lf 1022425978204897318) (lf 51132727140365) (lf 51132727140365)) (node (lf 7315693645) (lf 108861986488346) (lf 7315693645) (lf 7315693645)) (lf 3506559)) (node (node (lf 56628540203047) (lf 1117018059967332406) (lf 56628540203047) (lf 56628540203047)) (node (lf 134155184308420) (lf 82472767504396) (lf 134155184308420) (lf 134155184308420)) (node (lf 2023543) (lf 127554489745446) (lf 2023543) (lf 2023543)) (lf 125353251864630))) (node (node (node (lf 1253511) (lf 1035923578652311580) (lf 1253511) (lf 1253511)) (node (lf 11879702673) (lf 9372063005305799114848) (lf 11879702673) (lf 11879702673)) (node (lf 53332690018385) (lf 7969849201842958352398) (lf 53332690018385) (lf 53332690018385)) (lf 3326229)) (node (node (lf 12013707411) (lf 1144040757645852700) (lf 12013707411) (lf 12013707411)) (node (lf 4765294659) (lf 1022408384944848918) (lf 4765294659) (lf 4765294659)) (node (lf 62129454243913) (lf 91269531746326) (lf 62129454243913) (lf 62129454243913)) (lf 3342681)) (node (node (lf 4228128795) (lf 1008923970718318644) (lf 4228128795) (lf 4228128795)) (node (lf 1062970472097415308) (lf 1022438074040942648) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 17114734831) (lf 8560081971703559094304) (lf 17114734831) (lf 17114734831)) (lf 125351036682247)) (node (node (lf 7046832169) (lf 1035940071326974010) (lf 7046832169) (lf 7046832169)) (node (lf 135804653084887) (lf 7674701295563557027852) (lf 135804653084887) (lf 135804653084887)) (node (lf 16577781975) (lf 118759604551736) (lf 16577781975) (lf 16577781975)) (lf 112159112134714))) (node (node (node (lf 9597722763) (lf 3892756508) (lf 9597722763) (lf 9597722763)) (node (lf 11363716797751741530132) (lf 1144046255204171888) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 123710025113761) (lf 5903651739295679725588) (lf 123710025113761) (lf 123710025113761)) (lf 3277089)) (node (node (lf 5838921751) (lf 963865983540707374) (lf 5838921751) (lf 5838921751)) (node (lf 98531217821732469624815622) (lf 1022431474957811738) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803301) (lf 118757322850326) (lf 136905372803301) (lf 136905372803301)) (lf 3359083)) (node (node (lf 6375858199) (lf 136347764326452) (lf 6375858199) (lf 6375858199)) (node (lf 53331750395977) (lf 1022438075651555408) (lf 53331750395977) (lf 53331750395977)) (node (lf 132506789224625) (lf 7969930276531855818784) (lf 132506789224625) (lf 132506789224625)) (lf 963865986695086126)) (node (node (lf 1433771) (lf 1080989262411497530) (lf 1433771) (lf 1433771)) (node (lf 12691900407449987498056) (lf 5682263785514463297550) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1121531563521802424) (lf 118760544075846) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 1080976069681348684))))) (node (node (node (node (node (lf 286727) (lf 1008923973201428566) (lf 286727) (lf 286727)) (node (lf 1400997) (lf 1144040757645852730) (lf 1400997) (lf 1400997)) (node (lf 12691900407449987383320) (lf 8117234003248553295886) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1040507) (lf 122059750096976) (lf 1040507) (lf 1040507))) (node (node (lf 11476885643) (lf 126450682740764) (lf 11476885643) (lf 11476885643)) (node (lf 34638307581975) (lf 1022401787203895308) (lf 34638307581975) (lf 34638307581975)) (node (lf 1013431976714764496) (lf 6789122476433113088020) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3309863)) (node (node (lf 117657878806662) (lf 1116988373153005614) (lf 117657878806662) (lf 117657878806662)) (node (lf 1646665) (lf 1022407286104293408) (lf 1646665) (lf 1646665)) (node (lf 9150666052579048063176) (lf 6789122479731647971354) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3457393)) (node (node (lf 10551960982613844475918) (lf 125351036928054) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 12396644407632368042000) (lf 1022438076188426328) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1085498367650955440) (lf 120957017227296) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 95666438111278))) (node (node (node (lf 7158066364012550996100) (lf 1035953267547095140) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941189316623) (lf 1144026463994871884) (lf 26941189316623) (lf 26941189316623)) (node (lf 1802394) (lf 7305604285601620901902) (lf 1802394) (lf 1802394)) (lf 140204243271870)) (node (node (lf 783705509597364358) (lf 1026932871938015260) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11585104749883086422042) (lf 1022405085873045518) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 130307766132933) (lf 104463537258516) (lf 130307766132933) (lf 130307766132933)) (lf 3391803)) (node (node (lf 10805780629) (lf 9150593962542034059310) (lf 10805780629) (lf 10805780629)) (node (lf 14564270277) (lf 1022424878559035428) (lf 14564270277) (lf 14564270277)) (node (lf 1941731) (lf 8191183115727181119514) (lf 1941731) (lf 1941731)) (lf 3391869)) (node (node (lf 12013854883) (lf 1080981565829988406) (lf 12013854883) (lf 12013854883)) (node (lf 5839151171) (lf 8117206980551277395980) (lf 5839151171) (lf 5839151171)) (node (lf 135256306630834) (lf 96768163708966) (lf 135256306630834) (lf 135256306630834)) (lf 131950321729588))) (node (node (node (lf 1368199) (lf 1144046255673950320) (lf 1368199) (lf 1368199)) (node (lf 8781505959783715618958) (lf 8855464099248444571744) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15101321431) (lf 7305649321597894688782) (lf 15101321431) (lf 15101321431)) (lf 3326217)) (node (node (lf 10805715085) (lf 1117015860944044060) (lf 10805715085) (lf 10805715085)) (node (lf 1564849) (lf 1022421578950361108) (lf 1564849) (lf 1564849)) (node (lf 128108608413863) (lf 7010483406417541988374) (lf 128108608413863) (lf 128108608413863)) (lf 3539277)) (node (node (lf 51129237069845) (lf 131948911968308) (lf 51129237069845) (lf 51129237069845)) (node (lf 121510062301381) (lf 15235072038) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906676941) (lf 120956614574106) (lf 15906676941) (lf 15906676941)) (lf 8925904924)) (node (node (lf 1035923583082487942) (lf 126452159529014) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1761367) (lf 7010483400919983849484) (lf 1761367) (lf 1761367)) (node (lf 8523800679) (lf 107763951239216) (lf 8523800679) (lf 8523800679)) (lf 131948911968263))) (node (node (node (lf 1384581) (lf 3624304668) (lf 1384581) (lf 1384581)) (node (lf 16174686353) (lf 9372026978707803340900) (lf 16174686353) (lf 16174686353)) (node (lf 53332555735073) (lf 108861181181966) (lf 53332555735073) (lf 53332555735073)) (lf 3440925)) (node (node (lf 83417800140907063963435012) (lf 1144050653250650140) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11953832472922519257092) (lf 1022438071759241238) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 62129454227529) (lf 7969822184643240591382) (lf 62129454227529) (lf 62129454227529)) (lf 3490145)) (node (node (lf 4228128783) (lf 123153624596532) (lf 4228128783) (lf 4228128783)) (node (lf 14966988943) (lf 1044959920871243838) (lf 14966988943) (lf 14966988943)) (node (lf 16040911023) (lf 7674701306558673305632) (lf 16040911023) (lf 16040911023)) (lf 136347495137287)) (node (node (lf 15637749927) (lf 1008923970718318650) (lf 15637749927) (lf 15637749927)) (node (lf 135804653068439) (lf 8117450174931155845132) (lf 135804653068439) (lf 135804653068439)) (node (lf 13872496543863466033208) (lf 114361960628286) (lf 13872496543863466033208) (lf 13872496543863466033208)) (lf 126450682773509)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080981567239487574) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879620749) (lf 1144050653250650170) (lf 11879620749) (lf 11879620749)) (node (lf 14564384921) (lf 5903633721598635327502) (lf 14564384921) (lf 14564384921)) (node (lf 1711436586065756252) (lf 127557845188696) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 81000833945388945089052676) (lf 139646432886812) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1515577) (lf 1022413881831981068) (lf 1515577) (lf 1515577)) (node (lf 1859683) (lf 87970862596116) (lf 1859683) (lf 1859683)) (lf 3211569)) (node (node (lf 3825410071) (lf 963865983540740142) (lf 3825410071) (lf 3825410071)) (node (lf 7047028807) (lf 1022424878290599968) (lf 7047028807) (lf 7047028807)) (node (lf 9150666052579047833768) (lf 8191075029336124031002) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3424627)) (node (node (lf 2214830097) (lf 8321974326) (lf 2214830097) (lf 2214830097)) (node (lf 15101206733) (lf 1022439175968505948) (lf 15101206733) (lf 15101206733)) (node (lf 958515) (lf 7010510435711887654948) (lf 958515) (lf 958515)) (lf 8925921332))) (node (node (node (lf 565253) (lf 1117018059967332359) (lf 565253) (lf 565253)) (node (lf 91277957943850287122169870) (lf 9371954913417183887446) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53332555702301) (lf 8559982882616152113166) (lf 53332555702301) (lf 53332555702301)) (lf 3227907)) (node (node (lf 3288473615) (lf 112158508154908) (lf 3288473615) (lf 3288473615)) (node (lf 4228341815) (lf 1022431474152505358) (lf 4228341815) (lf 4228341815)) (node (lf 9003074085041039229092) (lf 122055723565076) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3522875)) (node (node (lf 14563942553) (lf 9371972905825460846638) (lf 14563942553) (lf 14563942553)) (node (lf 15638143177) (lf 1022438072698765348) (lf 15638143177) (lf 15638143177)) (node (lf 1859755) (lf 7674701303260138422298) (lf 1859755) (lf 1859755)) (lf 3506557)) (node (node (lf 10773132748219717271556) (lf 1035951066443415606) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 16443449541) (lf 6051198665889813790732) (lf 16443449541) (lf 16443449541)) (node (lf 8121131061) (lf 101166210285606) (lf 8121131061) (lf 8121131061)) (lf 8926494772))) (node (node (node (lf 598023) (lf 95661001654300) (lf 598023) (lf 598023)) (node (lf 1369121227842846736) (lf 9150621011627589025888) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 17114603743) (lf 7674638246268285353998) (lf 17114603743) (lf 17114603743)) (lf 3260685)) (node (node (lf 14027071633) (lf 1080989262411497500) (lf 14027071633) (lf 14027071633)) (node (lf 12819243169) (lf 1022438071625023508) (lf 12819243169) (lf 12819243169)) (node (lf 9076870067985174806694) (lf 8191075027137100775446) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424599)) (node (node (lf 51129505521677) (lf 123151745237044) (lf 51129505521677) (lf 51129505521677)) (node (lf 121510062301325) (lf 1022438073504071728) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584211047) (lf 7010501426313609642016) (lf 7584211047) (lf 7584211047)) (lf 112159246352412)) (node (node (lf 3288670247) (lf 1144046255204073526) (lf 3288670247) (lf 3288670247)) (node (lf 52232775720983) (lf 7231862344203410636812) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986798647) (lf 120958090969136) (lf 7986798647) (lf 7986798647)) (lf 136347495350279))) (node (node (node (lf 1646737) (lf 123151745187868) (lf 1646737) (lf 1646737)) (node (lf 3691421747) (lf 1080990362728530022) (lf 3691421747) (lf 3691421747)) (node (lf 12986944728738600517664) (lf 122055320911886) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3359007)) (node (node (lf 10268876947) (lf 1008901980485484590) (lf 10268876947) (lf 10268876947)) (node (lf 15369609413) (lf 1022405086678351898) (lf 15369609413) (lf 15369609413)) (node (lf 66528037642281) (lf 8117423158830949711894) (lf 66528037642281) (lf 66528037642281)) (lf 3457381)) (node (node (lf 4228079639) (lf 1117018059967332404) (lf 4228079639) (lf 4228079639)) (node (lf 16040845455) (lf 1022431477910601798) (lf 16040845455) (lf 16040845455)) (node (lf 1974385) (lf 104464342564896) (lf 1974385) (lf 1974385)) (lf 8321728519)) (node (node (lf 15637815465) (lf 1026943867054456890) (lf 15637815465) (lf 15637815465)) (node (lf 1108007568621101206) (lf 7969930265536739541004) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 136905775325369) (lf 127556100358206) (lf 136905775325369) (lf 136905775325369)) (lf 8321974277)))) (node (node (node (node (lf 1138823) (lf 1026943867054456837) (lf 1138823) (lf 1138823)) (node (lf 1941669) (lf 963882478765523020) (lf 1941669) (lf 1941669)) (node (lf 16711885001) (lf 7969669057857863204878) (lf 16711885001) (lf 16711885001)) (lf 14093884496544902529118)) (node (node (lf 13758505101) (lf 125351036928028) (lf 13758505101) (lf 13758505101)) (node (lf 11511308765289750265880) (lf 1022435872064864268) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1892579) (lf 96766955749396) (lf 1892579) (lf 1892579)) (lf 3424565)) (node (node (lf 5972893717) (lf 1080959575597203502) (lf 5972893717) (lf 5972893717)) (node (lf 5973352521) (lf 1022438072430329888) (lf 5973352521) (lf 5973352521)) (node (lf 892971) (lf 6789149501329412243482) (lf 892971) (lf 892971)) (lf 3408249)) (node (node (lf 10625756950164750401552) (lf 1035940071326974006) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 16175079633) (lf 14898978910) (lf 16175079633) (lf 16175079633)) (node (lf 679987) (lf 96768029491236) (lf 679987) (lf 679987)) (lf 112159112134708))) (node (node (node (lf 1613957) (lf 1144039658738401380) (lf 1613957) (lf 1613957)) (node (lf 97318524477583) (lf 9150621006130030886998) (lf 97318524477583) (lf 97318524477583)) (node (lf 15101305037) (lf 6789122473134578204686) (lf 15101305037) (lf 15101305037)) (lf 3514795)) (node (node (lf 5435957261) (lf 1035945568885194780) (lf 5435957261) (lf 5435957261)) (node (lf 8523341883) (lf 15234875406) (lf 8523341883) (lf 8523341883)) (node (lf 1892455) (lf 7010456384819777716246) (lf 1892455) (lf 1892455)) (lf 3342661)) (node (node (lf 1946378251) (lf 9150666020136072118318) (lf 1946378251) (lf 1946378251)) (node (lf 42336231399437) (lf 1022418281623388198) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389533805) (lf 8560145018799807512602) (lf 8389533805) (lf 8389533805)) (lf 3408255)) (node (node (lf 1368103) (lf 1144037459110920246) (lf 1368103) (lf 1368103)) (node (lf 14832672917) (lf 5903633720499123699724) (lf 14832672917) (lf 14832672917)) (node (lf 16712114405) (lf 118758396592166) (lf 16712114405) (lf 16712114405)) (lf 112159112134710))) (node (node (node (lf 79791760605869320014184452) (lf 963865983540641820) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11879702673) (lf 1080987064193646688) (lf 11879702673) (lf 11879702673)) (node (lf 17114587351) (lf 7305739393590442262542) (lf 17114587351) (lf 17114587351)) (lf 3227925)) (node (node (lf 1812111379) (lf 1080990361923141660) (lf 1812111379) (lf 1812111379)) (node (lf 12416589985) (lf 1022401787874983958) (lf 12416589985) (lf 12416589985)) (node (lf 57731273498697) (lf 6789149499130388987926) (lf 57731273498697) (lf 57731273498697)) (lf 3227993)) (node (node (lf 10478164982626875768844) (lf 139646432919604) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 990906280989720716) (lf 1022425979412856888) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 7449927727) (lf 91270202834976) (lf 7449927727) (lf 7449927727)) (lf 123151744991239)) (node (node (lf 3825541157) (lf 963882476215304250) (lf 3825541157) (lf 3825541157)) (node (lf 103367511432038939215151126) (lf 96766418878476) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130775) (lf 104465953177656) (lf 16712130775) (lf 16712130775)) (lf 139646432886791))) (node (node (node (lf 7379454317793767374980) (lf 136347495333916) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12013813906) (lf 1144040757646032998) (lf 12013813906) (lf 12013813906)) (node (lf 123710025212065) (lf 7010438369321756573716) (lf 123710025212065) (lf 123710025212065)) (lf 3522847)) (node (node (lf 5838675991) (lf 1144009971319865390) (lf 5838675991) (lf 5838675991)) (node (lf 56630687883331) (lf 1022418280818081818) (lf 56630687883331) (lf 56630687883331)) (node (lf 136905372803303) (lf 108861718052886) (lf 136905372803303) (lf 136905372803303)) (lf 3457383)) (node (node (lf 6375858203) (lf 126452159529012) (lf 6375858203) (lf 6375858203)) (node (lf 130856783577230) (lf 1044959921408114758) (lf 130856783577230) (lf 130856783577230)) (node (lf 13577312605488510795824) (lf 8560172043696106668064) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 95666437537838)) (node (node (lf 3959808043) (lf 123153624596538) (lf 3959808043) (lf 3959808043)) (node (lf 53332287348809) (lf 122055186694156) (lf 53332287348809) (lf 53332287348809)) (node (lf 136904835801273) (lf 122058944790596) (lf 136904835801273) (lf 136904835801273)) (lf 139646432919559)))) (node (node (node (node (lf 1597579) (lf 1080987064931844192) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 1008918475039309900) (lf 1433647) (lf 1433647)) (node (lf 9150593986187843141784) (lf 6051225688587089690638) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 115457101795695841518534718)) (node (node (lf 3154239499) (lf 8321974300) (lf 3154239499) (lf 3154239499)) (node (lf 136351858360472) (lf 15234859020) (lf 136351858360472) (lf 136351858360472)) (node (lf 57731139018789) (lf 7674701299961603538964) (lf 57731139018789) (lf 57731139018789)) (lf 3522871)) (node (node (lf 10268893333) (lf 9371864819434403758126) (lf 10268893333) (lf 10268893333)) (node (lf 14027399367) (lf 1022408385884373028) (lf 14027399367) (lf 14027399367)) (node (lf 811051) (lf 8191147086930162090010) (lf 811051) (lf 811051)) (lf 3506553)) (node (node (lf 2617548835) (lf 1144026463994478646) (lf 2617548835) (lf 2617548835)) (node (lf 132505178579089) (lf 5460875833932270125068) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007219) (lf 120957285662756) (lf 2007219) (lf 2007219)) (lf 125353251864628))) (node (node (node (lf 319495) (lf 126452897906790) (lf 319495) (lf 319495)) (node (lf 7010555477762724118670) (lf 9372026971011221946454) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 69825498701911) (lf 8117288046444081840142) (lf 69825498701911) (lf 69825498701911)) (lf 3211529)) (node (node (lf 9731956877) (lf 1144031961552699420) (lf 9731956877) (lf 9731956877)) (node (lf 8523341871) (lf 1022407285298987028) (lf 8523341871) (lf 8523341871)) (node (lf 108203214782563297027211302) (lf 8559982887014198624278) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3260743)) (node (node (lf 18143888236565) (lf 9372062977818008420398) (lf 18143888236565) (lf 18143888236565)) (node (lf 51132458639373) (lf 1022431475763118118) (lf 51132458639373) (lf 51132458639373)) (node (lf 8389501005) (lf 8191291202118238208026) (lf 8389501005) (lf 8389501005)) (lf 3539327)) (node (node (lf 88859811084653856798556166) (lf 125352647884854) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120960776175764) (lf 7010456379322219577356) (lf 120960776175764) (lf 120960776175764)) (node (lf 8523817079) (lf 7010591507102250238000) (lf 8523817079) (lf 8523817079)) (lf 126450682740741))) (node (node (node (lf 1384583) (lf 1080959575597105180) (lf 1384583) (lf 1384583)) (node (lf 16174686383) (lf 1144037459111149664) (lf 16174686383) (lf 16174686383)) (node (lf 53332690018337) (lf 8117423154432903200782) (lf 53332690018337) (lf 53332690018337)) (lf 3162391)) (node (node (lf 10403111059) (lf 1117024657037197340) (lf 10403111059) (lf 10403111059)) (node (lf 5570601027) (lf 1022418280549646358) (lf 5570601027) (lf 5570601027)) (node (lf 62129454243881) (lf 7010555464011580047382) (lf 62129454243881) (lf 62129454243881)) (lf 3318163)) (node (node (lf 6375612443) (lf 1080981565829988404) (lf 6375612443) (lf 6375612443)) (node (lf 8707854109071898083468) (lf 1022439173552586808) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1974511) (lf 96767761055776) (lf 1974511) (lf 1974511)) (lf 125353386082332)) (node (node (lf 7046897705) (lf 1080976068271767610) (lf 7046897705) (lf 7046897705)) (node (lf 122610110881943) (lf 7969849200743446724620) (lf 122610110881943) (lf 122610110881943)) (node (lf 2039929) (lf 120958627840056) (lf 2039929) (lf 2039929)) (lf 123151745236997))) (node (node (node (lf 10403029131) (lf 112155286749212) (lf 10403029131) (lf 10403029131)) (node (lf 11363716796102272647188) (lf 1144050653250683000) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 123709890961617) (lf 7010456383720266088468) (lf 123709890961617) (lf 123709890961617)) (lf 3195173)) (node (node (lf 84023517546404981246148614) (lf 1008901980485500974) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12027736550504451858438) (lf 1022435873004388378) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 136904835899593) (lf 120956346138646) (lf 136904835899593) (lf 136904835899593)) (lf 3457387)) (node (node (lf 6375858191) (lf 1144050653250650164) (lf 6375858191) (lf 6375858191)) (node (lf 62127843418185) (lf 1022439175163199568) (lf 62127843418185) (lf 62127843418185)) (node (lf 1085498367919587536) (lf 8560226086891635212320) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 1008901982968873006)) (node (node (lf 1400995) (lf 1144039658134208570) (lf 1400995) (lf 1400995)) (node (lf 12691792317210438467608) (lf 5903624714399380570126) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 9187586568371679461560) (lf 122059079008326) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 1117004866700378188))))))
set_option maxRecDepth 524288 in
private def p25201 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x355601980371e6d0d7e3c782ab0c0a00dc79285b30f6a1ef43bb8d170a761a9439a87250e96184c219842b06be3552420c0371e4a20d413286e51cf2134474088409b1f16e41e24c459b1e089c622435f86be1eda79fc5b10a763cf6302860c88db125c2364f3b8ba61b9a79cc4d10492160279bc415077d0d7e018803707360d7a79ac14515dd387e2af85809aab1d2c21887ba8c1f18143074d1783ee387a236c4f70baa11b2648cd17192204fc6aa4f3386ba1dea798cc8f179a05146894f2f8abe0e5c2c24e7989ee156c2c046198c1a39e430c4e818a7612442d98605006200dc3fa8e810f1207dc13882a10d4a1cd437587250942184c215833506ba201231dc63b0d493a063fa878903ee09c415085571d013cb630481f7055a0a82795c73f1d290b2e165883d806200d412c81fd04390b2e3c387af059613dc41e855709a200dc7928833092200c401a8265043a07d43f8860904e21f442e781bd055a12f478682a09e5314b42c242cb859600d459982cb006e3c944198b6d093e2e72789c1cd1689200e02b8f1301251b9e2ae86268dcb00c401a85810a5a0872165c5b9059511b62ad84cc859711b442685d30aba17ec2c082cb0c4d11b62af857f06f60e5c411846d0b7a17542eb883d1026155421f86170e661cd43708033006e0f0c1e283f5085611aa236c0371e4a20cc2af85810afe0dec1cb83910bf23ca41fa88030a7a208c24880330a620f140fa842b0eda064423686e50dce1c2437486ff0e7a3cac28d8e450fa13cae30385230ab209643c34f29904610fc20688129e4f158412f85809e4b12542db84fd09593c8e20683ea8ddf1c243774f21882a0f0a78fc55509753c76389864100ad3c6e1c58ef19de2015a33fc0570cfe06ba376c6ed0e361caa781cf051e0617f232fc7210cbd3c0e0968f028e1b1ca438685989e333c5407486d58daa3c5e39186549e2b0c4c2034f139e1218fa733c67b032d192e733864a883b10741d180769dff263c77f89d48d3b1c6c34e470f8e361c3c2cc46958e521a5236bc7130dad194639086509e1f171c2aa83f11e1e0fba788c5c70aaa0ddc1ba8f0f887a0bcc30f8e8d09753c3676a86aa9e170ab44ea4f098e46192a783c0b11cd93c160978f03819a01da780c2b11dff0ad44844efd865617e277dc0cf00ed19fe33f863e9df3101c321c0570c861b6277bc057071a3bc677886409deb0c5c08d8469080e0e34779c6d71de31c4c3644eef85a21602340c7130d0120de41a883700ed3bb606280769dd704c403b4ee984d609a403b4ee7886206442384ee58bb2158c3134ee38c120ac474f4ec58ba23b12770c71b0d9d3b7e09881ed1dbb034403b4edb8d661aba76cc25504813b5e12a82449dab1c2437b4ed38856108a740c5231d021aaa73fc609056239fa768c60904e60abc15046198e661a9430386190b260a82767c13910ed3b3671f87249d9704cc2144ec98e521b8a763c5c70aaa185a762c0fd05193b0e177835508f20ef2760c143029a31fa75fc39106e93af619480769d7710e42134eb98c86015a351c6df0d453ade2a1857e9d6b154430b4eb38ac21612758c6ff0a453abe2ae86249d5b10d42114eab8a8a3a62754c5db0c4918d631a87268c7718ec392860c9d4f0bbc1aa4ea587ea0f0230ec6070c393a8e037807303393a862ae86289d3f172c30d46378c6e1b9a735c0571cd60a6274ec0df020d3a6e2ac86070b960aec30c4e998abe14c274bc6070c161a3474ac6070b8e155430c4e93892612fa748c1e703c212ba747c4970936070a37ec63b0dfa148a746ce830e713a2e24c849b004d1b1638486c48e0b1c9c39487049d13181c30c4e879ade329c0a58be49d0b026c1ba468d9cf21cca31cc6390d193a0e38d86f49d031c2437f4e7f84e60a8273ec1f704e60aa273dc1250201185e30386169cf31cd43924e738c0e187c73982309cef1c243454e758c0e07dc15a82330c3e39ce34587090e7539c60e08567038939be02381c10ace3932736c29700ae39ae35086438e02190a734c03503c206840da4e678e4619e2732c0dd0b4d398e23e85849cc30f742d34d7f86360c5c6bf4d79806604a403b4d77898e0c8c7284d719ae235e41848d769ae30c3c18a8d709cbf397c182836105c20d5272fc31d063e0d5272ec5650a6139460238e509a9b07740ec8d4c9cb7011c0f280769cb3036c0784e5781b604a40784e5583fa152c2984e5380de01b402d8e51838a00941824e4f9b1615cc6c042cd859a0b5c6e2467f8e4619fa726c1e1008e06840e24e4b808e078c0e346b98e421ae2724c5d31c8d19c615481890d4e1ca43384e478ad60b04313429b85360a7403b4e458c0e172c15e861e9c8710d4720c449084538fe39a86a49c7b181c13985cb0552389430c4e3b9c6a11aa71cc495095938de19385f89c6b14243704e3381fa060a718c451084538be22884289c5b125417784b49c5710ac2134e1b94e2386c5388a0114de389c46b4e298c0e38aa710c6071c4218ec3928e290d4e18d439b8e2b8c3618742c585130c1938a6151858f1c39389e2218607027210c4710863b0e4a183c2c5858f0c360a8c712c7371c471ca43534e218c0e1a9439982a30b26186a70fc2710541387615285170c19386e15e89c29c3306442374e1784e60a9a284c7350e65141e28380750a11) (q (ReplayFast.packedGroup 6 0x143c1bf8a6d139624dc51d80fd19b50dfe0828605038e143c2d5837f1386269c48285c11a0636f4113822518e23d6406083f51b16178c0ac87170e521c9c3538e1d131513761858f1a86ff071c287898e849b03f4490424b838e13b41bf806b021213bc48389c50f961f3c1258dd309ba137c0e38da71b9612e46e48305003e008c053810718a602c4306424b9266093412582270caa15cc26e8e6d1bb519567048de318e239b4053830b003e0c1470044ef80d613bc74e8121020e008c00d8305014e19546af8d2302b6314a32ac9331c9e3d842b98dfb18d212e4113893086ff13b40e3810500ee02a42778907138a1f2c3e7837f1ba6137426f860d9b861834671437f820a13bc3e787cb138a02a4499824b044e0dfc2b984dd1bb633e4306c10f1cd90dfe08289a90f9e1f2c0548e091bc6340c7ac8c71021e107c05f8e6d06fe266c2b8c43b06b513be27789ab1eb913be49989ab1bc60a1468144ed838e13b403584ef1ea204bc0928d5f19c605840ac8c53124a348a277c06b13a224cc2b884ef1d3a04844bb81068ae3136c2b98903170a089c6348085814e021429844ef80d614dc68184ef07ea04bc6c585711206089c0ac8c71124a352a2b8c5ab0c0a170430644ef89de089c1128a39059237ba277ce0f1a0623f47ac83f902c223fc0cc8e4e89db071c4e8810500ee02a42b88f511b4e374c5a98dc319c600fc27784ed09b6139408787bf134a26e402b80fb0b7618fc256872307620ea41778655192e373c4cb843301d115c608289d1126615c426d85731206376c67c8227044a17846348de71c06030420f8e4f02ca381c22582c28ae304142d585370c0a15c448189a5044e170c5208f588ae304142d585370c0a17042b8822718e2030451c8a4187ea18362f187170e521c9c3064a399b16340c7048f591c1e11a40ac81651342352c70a8421091915c62e08e090ae204146818b9b0b5623f451c83f5083e178c38e87150e121cd437b873309760f4c70a8eb5089e242a51cc8fd1a063d64707816107f2393c0cd88fe93a3263c4d58105024a3d442b98ddb0bc2380a4d5c9ab138f369c6e1828519c526ae49985731bb60a1467c498f9b7a378c1428d031d3a0414090810700d625de7b18d8a8d4b071c2878a4100d61a945378939139a3d5c0de8e9d0242041c00d80a71a36355c0ad8c4a8d4b1a9449e89d114e606f46d389339b7a15cc6da46a580d61a947a8812f024a3d7c4e384db19c235740ac81611a423144492c083014d1a9603589251212271c26d8dbd044e08943528e9d020e006c053898f111a04e461746a5938e136c35289aa924b01ac4928933147203f47aa8e9d0242047c083801b014e25dc50288db052604e464882271845249603584db124a3a7409081071c9e3d8e00d80a71ec331c40ad8d4a9ea706f426d8dbc9483071c28781051eae29047a98f5f138e136c6e94f5f9eba136c51c80fd19c53d766d28dc1050a33827abca6f127227347ad8a3c948304147ab893d148227445398f5b837a03f466e4f57820a3d5c48489c71356136c6de8227044a1a967ac83f5131e182426d85cd129616bc68b86a50e6a1c542f14f599a06383c63883cf07a238541b68e009eaf249451c80fd1eab33a41498976924b136c6de81bd124a03f46814f53927a29044e88a7319ab03f40de8cd499b706f466d4f519ba637342f08dc29e9f0c1424c85a69e9b2edc639814519653d2e2d380e5011314bc0444f19822e00bc78c408981123a2a7a4c55509793d1e2ce85a10bf13d16021804704853d0e2db84fd0bf13ce62ab85c70c3d3cde24d852f036a0872799c5b9083217f2133c2670e993cae63182271b6138de2db8e3709593c86691814117ad39e664e813f1a5138ae2eb85b9081a17f2301c5b91e411806300859b0c052f865f08ca3029635aa3f4c5b90b4d1e0e5e38c8902a235aa3bbc55f072216123a6c55f0732161202cc83d00b11abe35786b31e5518ee302863a8c3304cc715446d8a121baa1afc2b5055a1f52116c49304590b2e21583c4845b155c2e787e880b30b2c01b8f25045a3cec02c87750f3e1e4c3d8853b0b6207dc1af4059845a0164165435f856a3cda02ccf3b0c0a00dc79280590f021f9441a82650dca0ad42ac8e7909a2345c41386ab0926171c38486f7097a06f43de40598b663cec0188059002a00d4033853b06be0704236874d0ef21e243c18265043a0ac42aa81f50c311d363a682ad05761fd23a6c05900ce00540e0846d006200d43a6435f86be1dda764c47310833b24393435f9e760d7c3da82b50fa90d7e29d85b31e7600c401a88410ab2099410e81f50c321ed2116c2cb0c0a00dc7928059002a019c155835f038211b479987750f3e1e4c3d1849103ee09cc11682a09e670b2c799835e845b06f42e785570d561c2434586f70abe08b479c84bc9e6701640338015038211b41558605006e3c9479987810fca209c68b8265092606f42e785570d561b9438484d10dee12f2799c26f0b660aac3028031006a00dc29d8f430ef2099410e81f50e820a8435287350e4a184c21584331e653d0e02c8067002a070423682ab006200d47a0874d9082099410e81f50a5a16141cb85590a7616cc30c874c8fd306f425e474d8fd21f843a684311d2d3d062e984551d5d3cde2ac86198c0a1862740c1151cd9) (ReplayFast.packedGroup 6 0x11244d841f39386241430289cf0c821cec38486f70e661cd438a85cd0aae124c3e387c309763d240dc81f9139616ac2f183fb07a20fe40f941f98c0a270c2498905139e0afc29285cd0aae190439d87090dee3c4404d8f49037606e425d82f70d161f1c3e185df0462370c671822f01ee03ec0fc800f0c621a8c14b42318f861f1c4e185cd120a155c30289cf0c821cec38486f7092612ec17a82bf1e9206e42ef87cb0a4a3c4437f87330e6a1c9437585330442148c118806d0a92142a118c6050f8a01dc053850100fa26ec2d884a10c160b94215833506ae26620d9c9c3134e1734482855709262734082824b036615a44e782bf088a3a54399873b0e7a1cd438486e90dc21bdc33a84ad09a218041fa8231097e105426f8dd106d6372226fc9b1120a089c3534231820a270c4d381b30ad212b448289cf057e3a5439d87090d16177c2ab87c70f860c3c25c84ed1b86338c11881df01ee137a276c1051386269c0d98569095a12e418785df0f8e1f0c0ee84ed00da071c4818dae89db04144e189a7036615a425681dd09720bcc482852b0b9a155c3e2807709da026c0578373138612e418784d10c02177c4d387c70f8618642dc88f319ba33a47268e911cda334c4dd8115093e31ec1d88cf491e703dc0b08e6d033a359230cc47b071513b64e78445120a39d44c544ad920a273c15f8e950e761c2437b84450bbe17342ab84930f8e1f0c25d8f4905ea06e42568dc319c6374407b836f09c7314c26fc09d1cd912b63e187c70bbe24144e782bf09263a5439d87090dee17347a481b90aae12ec17a87cb088a1f1411382210f9e26ec2808077015223f41b78c5911e6306a1c5c2c305b10bae20a848c836714ac4e189a70b9a24142ab84930f8e1f0c08289cb0b5615a44e782bf1d2a1ccc39d87350e121c5437b81b30976178c2f28f49023a0f441fc81b903e733e43df8ce28367270c48289cf057e3a5439e86e90cea1ce438d86cf0e661cd437089a7088a04140f981b3038e0b0c6d841b39396270c26a89bb09a212b40d941f39396270c26a89bb09c6138426889a70b9a1f140db84b90716089c0d9807709da17841ec80f709be390c30c89b0836706cc0f9424b9386269c2e689050aae124c4e687c70f860414175824b0bbe1bd44e782bf1d2a1cec38486f71e9212ec0dc82f51242370c6e58ce316a603dc73680a9016202146294921820a1f0c3e389a70bbe24144e782bf0926173474a873b0e121bdc7a481b90aae12ec17a87cb0f8a08843e789bb0a0201dc05482c319e623cc6eb48fd9a0223cc6f047cf9d2a1cec38486ff0e661cd437584930c0a14ec2d884a11d2e148c172842b066a0d544cc47cb9c12378c6e988fd1a051bd62e9865588aa1892320c2bf088a3ce2125c2eb1386269c2e689050aae124c4e686050f8a04144e5824b0b5601b43e5850703ce12543e78641097a337437886f5010a1cd438d8c4b0e2a1ce40bc85e31d2a0fe44e7865513611f3e4e18493020a338c0428c5302f21f3c32a8f11139d1f3e4e589a7083e26c41fc8dcc8c83272c4e189a70b9a24142ab8493020a089411386410f9e273c2228f390e661cec39a87090e2a1bdc2f183d109751f3e4e589a70caa021420f89b107f231aa3e5c5cd0aae124c5ce8dd31a06021463882271b7a12f40e486f1004a1cd418287151c020f442f14655889e18941bb85a101090bae4e6865505d61f3c6d38b530f951f3e2ef89a70f8e1f0c08281dd0f9e01b405481c71b6a36bc66e831911e51f3e0ee85df09a2270c4d385cd120a155c24986050f8e1f0c08287cf0d4a273c15f84451e721cec38486f7097e0bcc1878903039200740538374920736d466e88fd817a23ce07b8e6c8f9f36bc5b187cb83920694298462d8c5a003a3dfc0bd09b90bae32a84d1134e270c3e287c70f8604144e5824b09aa138c4dd84950f7e0bac2dd87ca8f7f270c26a89bb092a1efc2f084ad1b6d1efe24a8daf095b16ec74842eb892a107c2dd8459095a3a443df82eb1b6a33740878305017a13746d947cb9d220e2a3dfc4950b7612b474882eb1b56335c18280bd01ee13746d4465589a2269c4e189cd0f8e1f0c08281d3097219542ef87290d4a273c2228dd11b86372c6718dc9021e0c641b68f0718a51ca6268860107ea270c25c89a7120a181411382250d4a273c2228f390e661cf439a86e90dc219d420a89b10d4f1a9c30cc18b030a186423746a78d4e1c9e0c888888d4f35ec621836d1b111a962e985b90bf519564e181b709a21f144e5824b09aa07cc0d989ba8c83306c576808489bf195405c80bd1b010936053801f0609092e28786a50496071c0828077049a190426f8dd28c8329b44e5893719aa28ea26fc105038e143c4e3838b938613544dd84951b4e12e426f8dc8849b04140e3824d14da272c49b8f5b147509361bf81dd015204140e3824d0f861f1c4e189a7120a13842778cdd1b6a36bc07b85e100ae36dc320841f0e261164364838a89df270c27089a703ba02a425c822709da17842778655023203dc66846558f8e1f0c306c0570c821c4c348825289df0304635841f08f60dda276cce918b237640608d6506da05946f0424d820a071c27684ef049a33a414988f289df06f451a80fd19d20a4c4b944ed99ba36bc14980fd12bd137e2dd830505c212b21bfc105038e))) (q (ReplayFast.packedGroup 6 0x8c44e58025120a273c15f89c30d821cec76a85ab04c208844dd844f13620bdc4cc862d8b76135e1778e38889f009448289cf057e111c1f6c2c31bd908862e3855709aa1f3c25e82211ba509864e585ab057e270c360873d0cea1ce4342873b1daa171c2ab84d10a0e143c25e84bb0bc607ac17983f504c226c42dd824b07ab0bbc4cc82f78a7e10b474b4261857e111c1f68dd1091603cc113818b030d08c67158024840b1c9c237409d8b6e142a012c025040a02744e64205934e1f2421e84450882273c4d8856906ee030c118409d804a027417a89cb0b5604144e189050aae098417b84d5137615244e189cb09aa26ec17a8e4b07aa135c17a89cb134e15a422789b1083e0fe46fe87070409135e4e582f3097236bc2f0844f083e1c2a1eace4b1386027c6dd859b097238e43838dfe85ef272c4d38e151a060bdc1e88e0f089e107a17bc9c3134e173425d8ed5089e1c744d882a987f2178a14bc1f7055109862d58e4b1386269c2e68105120a155c4e782bf0d821cec39c82f71daa1a1413183d509aa12e44dd826106d61c1c2a48205892a0a5c102853084c324144e782bf1bca33dc13082cf18ce05846bd43d58b9a12ec2f183d11a050bd60f7850e84c724144e782bf1bda340413082cf18de05846c4409d934e027421e8445139e06ee2e9809e813b03dc04e8533004a392c4e189a70b9a041448289cf057e1b0439d87390e6e3b5477086350376134430083f505ee12e41ea858d0a4610544d8822f886222220ddc9050a4a17342ab84bb05e609841ba409d813a03de2e98654813f15a4312409d8bbe009472582491386269c2e68105120a273c15f86c10e723b8413184d10c020fd417a82f7097206ec0dc83d507b20e9c07b862d0e0e13444e782bf0d821cec73b89a70aae1f0c3e385b90bf616841b585311c7207d44dd822f09ae027c04e86fe8c5b24144e782bf0f861f1c6fd8dd91bca0c6416782611af639b40568c6685ef0afc1248db10dd2337416781611aad0bd648289cf057e1f0c3e38de11bda381c68081df059e0c6407b82611b1239b40568c6e84c724144e782bf13861b0439d8ed5004a269c2e6855709261f243e284bd097606ec0dc82f305ea0bdc38982630c5a01dc0f78b9d010a1bda316c9cf0926030c37b4263934e041448287c30f8e0dbc1318d031c1231c407b80fb0162027c31642638f8a1f240f7826300ed1c4e1b982618f921f14061826100ed1c4672189b08e1736dc25c8dfc8e1337842f08e0c8e0f0b8418246558ad21952012c7c900491c0626a85e28dff03dc07d862d8c5a184237dc6071e1d1bde3038f108deb01043df44dd80821372378c029100519c63048670810b010c04246eb892a3cda20ec3a108391ba62ac8e728dbf125471b46dd81763bd2367c0491cbd1b2e1588e3c8d87124c7a446c18c0e3ce235fc6091a2d1af62498f1e8d6f0ab473e46b58c0e3a7a359c07f02790a9630482a48943124425040e78056039a25dc493097506c601681b0835f00b40d742e7805e0b9a048c02901210236014808c811f00a404740938052024a07fc03d01fd03ae01580ea814300ec05041bf807e06fa076c02b01d903a601580e88d63182470b42fb80820bea17ec04105f90be602082f885ff010417f461b8c0e186a25ec4930979187e39a861e8d4f1cd4378466f8e6a19ba341c7010d05193e380864e8d4b1c0437d469f8e021b2a34cc7010d7d182e389860a8cc31c4c33046578e26195a34bc7130d791a4e359869e8d171acc34c46778d6619da336c6b30cd919d637486748cd71ba433546898e123ac2343c7090e0d1a1638d87188c8f1c6c34b43318d620cc2322c6b10d6d190635886dc8c7f1ac4360463d8dbe1a4a319c6df0d0d18c636f86848c5f1c8c35a462d8e4218b22ccc7110b31187e385859886631b0c19841fb8d1207ea02bc64700ad186632280568c2718fc02b46118c7a015a007c633001d182e317800e8543182415042a98c120aa2151c60905450a9e30482a68a47181430944ef8c0a1842276c6070c3d128e24884a2894b124425242678a8a099a271c0451cf5137e2a18776899f115421144cd83c239ba265c0471ce112fe0228e9c896b00cc72b44b383ce35da258c0331cb1070602381c08387011c0e141c5808e07120e4c04703910c160248304838f011c0e3409980620262171c49905c503c601980f0895f125c2674103808a040a083c045020d04160228104814f010c0534101808a0402256c495095d0fee24a84b286ff125c2664335892e132a0dac03503690bc601b82f0852f1254258424b892a12d20fcc5411e4907ce2a2883c8367011c7474025939a06cc29281f303f21344352845513962414082837706e20c1400f8025014e0724060824b09de338c6e881651abd092e6dd8d5702ca33720fcc1f3049607e44e58525134e08c420f89b1049b11041fc84551c1907e603681f90a1e374a125c5250de908c62278377049a0dc20fcc06d06fd07ce4e189a70c0a241408289cf0c8207cc0fc8231139613542a489ba8463270c25c81d309a2269c4828605139e190439c871b0d9e11142e687c70f86177c30083f50e520f646e18dcb1ba2372407b831906da138a0fcc73b0e121bdc39987350e4a14cc29285cd0aae124c30284bf05e60dc42a4854b137626642d8860b085a) (q (ReplayFast.packedGroup 6 0x926d4c5650bba0c0c19a4d7b865e144235ac2bd0d6935de15f861a9abb0afc2ac861c9aaf17043874d218a2e13ba68bc5170a4533d60fe824499c306f47624cdb8a461a3430d4cd78a7e286a360c56b0d8133562d9852299a7047c0804c519d1a08b2617c2af14192e6e0ac815d19d9187e30f8724972f09cc7624a418b561c4a51cc273054528d6092810493a3031c1ac49c780da01c40ce49c3825a26ae0ce806d053d269e03782f0934b0f041df899b8b760bc24cbc101131f01ac1d248fd82720a8a399c12102011b06160862a876b152412543898ada14c2118c2b71c4d0816420846e82a70c640ef8ef10711025e29d85b10a4500960128097045e273c0a982050b3608c422289a70aca108c18183eb08fe0dc2102c025012e08bc4e782050463273404b8153086a06e43998e10840b111411889a682a7273404b8025045e273c4d882050b521b042118429085604cc47e89cb0b7e251c21c83b5133222246fb871303223b9c19d872f0cd6054a47ec5b9040b2734012809713621b0411889a7045e273c211842b11fa272c2df85ab128e0fe410242318bba08c247ec09713621b04211842b004a2e5c11789cf0c0e125c2ea8231134e17243f4843904da23f421489991112251c25f8713032211bc680872b07961c3a4c5c4f509ad08c624b830304620faa117c5d90ac6189204bc449139a26c404b85b9045e272a04bc4491362025c4e589cd045f11444d383f90b5608bc4c54097939a26c41178025092e17543f488fd1362262c1fa85f90bfa134427a84f9012e26ea4c5c455139e11444d385c9087a251c102497787f211ba4afc6970d91251e37186e10c6a142429185130c2d24ce2a38ec292630fd42f14925882a17e206ec68d1e79025e2d8853b012e0a7439686ef09420b941e180dd01e1248621c865f09ae0bbc197841f02560f12482cf3d1d9a0a8a481c15919e51efe0f381c0804b390c4d886c10f7e0094039806f111206740c88d88907b0b9c32280568f7f1efc4e647cb86420c8c2fc47bf889210f44e189b10f7e272c2e085ab08a2269c1fc8455139e3b1c39c87370d0a18d42f187130f951efe4d8843d004a270c2dc841708aa273c76387370c6a20f43df48fd8b66251a41ec2ed08720ef236fc4ff0dbd200e04180a68f9f036408046f78c6a1c5a012ce4300491ba606f81bb82460402012c83d004a26c436081bb13961f3c4e786f7134e1ba41fc81311c1906ee4d886c1107a00944e181bb139e3b1c39b8635100520f6224883c91e707c4285483d887a00944e189b108aa273c76387370c6a1f3c401c09713991f3e4e18ec70e6e18d439c86850b8e0a3c4e589cd0b561c4c3e585e48f9316b426a85e4812f251c3e287c9053616cc38989990f9e025c2a5842b06ba3cf4177853b13751f3e4a387c78b66183a101c245048e080c0e247c38c7a1862393c12901e11c2e13882a289af151c26b47099cca03c2012ce43004917366c58d850bc23592270c7091c29104621d848c804b00944d886c109c2269c20885cd13960fe4706812f0e4e36222e6c6c1138606ec4e78ec70e6e18d43e189cc8823270c27089a70b9a26c4360802500d601c43e389cb0a1e0fe422a89cf1d8e1ce439b86850c6a27344d885ab0822178c38583a48f971c2c4cc47c79362009422a89cf139a1b044e18ec70e6e18d43e1c0710b721064300850b0cbe1efe4cc842d0eef14fc277465f88720bbc1de44e193621b04012810900e2270c3e187c7078e02744e5850f08a2378470a870903be1384097812b024a36246578d01032a035407f865f0c2110462e085ab0e26266421c870b1c26178c2318e08813b175c03884110c0202742fe40259c860092399c99908662222390c38f0a8e10ec75347158a8e3a9a12ec0df0279096e12e825b00ed009601289c313621b0438a872113961ba439989cf1d8e1cdc31a89cd0b561c4c4cc87358872108a399c56b1d511ca616087238ad618a238ac0250ada1c844e58455139e27344d886c113863b1c39b86350b561c5438989988e4300944e6856d13621b044e18e49139e3b1c39b86350e2a266438985b113761c6e24a81fd0e331524298471593621b044e18ec70e6e18d421c87150a66151c4dd85b1045e148a38ac22f172607f42984713885a1c4629f85228e17134426a89bb0c5b151c31646ff8bb6391a012c0250d821c42227c1f7089d1b0621e84430882273c37b89a6804b390c012444f8a460fb676682a4804b113c01289050d821ba41f686f78ad23aa2374c9b11396269c20f83f91c191b061b384511362272c08289a7083e0fe46358cfd02c2361426ec0cf0339113e7218905089e06ec1f6c9cf057e0fb2227c9cd004a26c41bd8905138611544e782bf0d821cf431b8ee7111106e621b8422804b00940dc809f8bb6114c04f43d59886058c60d426383b639b2130c1ef0a1508c621485a707e6038c27141b9939e06e422187108443037c08041b9804a270c11882211c960bd44e689cb120a273c15f86c10e721a1439d8ed50b5606e413084d5137616ec2a48905139e0afc71c844707aa26c2130c2630e1236ec1f084b91bfd06e64e785c7120a0afc2ab87c31bc6382425e84bb1bde178c0dc82cf023a362c05d846909b9088611882210a92272c48289cf057e270c28389bb09aa0b0c6f74221939a) (ReplayFast.packedGroup 6 0x2bc657b8af104f22aea587c49f161d3e9e020803d15c13e9604c801b01e13e8e2d083f106c20fba7d0cb9d171a17845b148d7892a125c46b84d5119d3e7e7cf846908ce2e1a7cfcb7d08ca2dea7cec495093607ac0da4f9b80c601b406580d10dd53e6624b849907b60c127cbcb8d170a11a458e4347868e0c941784f95850a2b62321c0330c853e4e5988ad304f22d827c8c495092e236646888df09a623627c5c32501960d2c1d24efd8e6e388c1514ef5892a125c030805f0a151abe15a86af0d7d39f673e8a9902962b3a73ec14d029e2a0a728c8c309a62312352cb9102861a92635c0cb1de91f0e3e1824e98cf39a41204c658b4216741968efc8f9716842ce87ca989307a40da495f8226074c7a447ab961a2c1c13c8abc8f432dd45c483d115d11a965818b91029a053c5698a9d0c87036c03f8e8a8bdf125424b84f180e601c428543bb8aa216fc744404b807a012c60d43af8c860ffa0f2c95f070d013e29285290489013634c86d880972adc020803f18ce312c0f284c709920ebc02585f90bf60f842f7404b956e00fc625804118ce079426483af01c2012c73e8c6a80970eec24e803f18963d4462c8ab70082319c0f284c9075e03842638c71096e013c02685e109e21a9436c8f930096040a1ddc03f18963d4462c8ab70082319c0f284c9075e03842638c711cd231241dd8c6b0bc21eac7c5827901e2302a1ddc03f18962adc0208c6703ca13241d780e11cf90ebe0208c67007e312c0f284c718e2132455b859f0b7216ec7a88e6918b231241dd8c6b075e0ecc63287a1181531a673483e98a9238e20f2c03f189601046338ab703ca071401081a718d20fa4728810298d30104633803f189607940e280211cfa31ac7268c490b7216ec7a88c59077631c4191850c877716ec2dc8f910bc231943d583bb04f2302a0f2c03f18963934624804118ce01d403881e518d60f8418280230205079601f8c4b03ca31640f38c7100e20fd42f086010f5609e43e78c0a8097012c0278121024a310c6358c69080d3e4e0208c670096013c1e383e1080631aa7c8c5e1093e20ba3d0c279093e1e821f4c3e90b4d394603980711ca13e3e0f281c49f1b036408f810298d30104633846908be31a41b08c6e9f17047c0918c0b04f231623dfc4af0f7e0cd27c4c24b03d638e27c3c12b0961274606789d09f0b031c1ad4f838182200a7c0c58705ae18027bfc29b00ee14143004f7d8b963a227bdc3c306a60f027bcc0dd0c2d162677485878b1214942c34f778a461bde37b85e29eeb12ec2f182f307ea0faa7b9c0fd199d3dc609181048d4f1a9c39246298ad218a27b7c72d0d0e15d27b5c3030bba0faa733cf1d1ccd3da627285e29cbb125c72e4e3385ca1282716c5bb1c59023605a824f011a1a3e784868e92673a2428e82a091e3157475448ed86520bc242ac3f50bf91b0e3618862909f154429c83810ae91b0e2d9884e83733cfc0dc45019c86244226bc2bd1c6506e626b853709de3cf421584330b6606e20c1c675030506e647788f111da16ec49981b889af14dc4c584d708b214dc28085230e2610ac4308855109e1b0c27285bf084610f442886b505263d9672c87388d87216c2dd82ef0d8624841e2840f1ed114062d585b311e9135e7b584d70a6e13bc79e84310b523dbc7b244ff8a8e0d541ae8e390196140427f80769edf3cfc3614f6590aa262e21884ee8d87197c42d44d79eca103429b85511ed623ec7b7858d0b1616c426b82b109de10c442844d78b720fd44878913087e262c26b8617122a134439d87391daa3b8436183d7050e23e27b7c5371eca148c21882b710a523ee48682b111f53db62d98f3c9ed714dc21684ee9ed312c475d4f658a6e13bc29b8551086210b479e858b0b1e3a2439b8e231eca214a7b3c2ef07893d9615181331d7621527b1c42b1c61386e70d8a4c9ec308b40de828d8df21a4c1464f5f8a0a016403b4f5d874a03141bc4f5b8be217ac2d345f584f206ba2f7c1230bea17bc08180e181c2169a7acc07d017e02640538f578ada3952399c0210e6539f60928e7c9eab1a8c32d464586120b74074864505cd3d4609181e5053d3d260598029007a03543098f171e7115ee294835a8127052c0494579865a0e942bd85790a613ce60a580e89e6f035c09f80e89e4b15042864f1f8ac618aa78dc4691c193c462878f0f80e2107a783c06b083d3bd61a783a49dcf166c1e0465d8a4a0d6a322c6450cb93b0e097841e946f134c51b4ebd8ae63852271c0df09c53ac61878f1c86a30d442984ea7883e16e42ea85a6875f0ebc2d34e9f82f6331a74ec0e30b4d3a5e06a80e89d23068c0da41e183c20702747c4ab0a213a36004808c9cfb0f840814e7b8bee0a7a73bc07f013139d62ed86268b2b01e405045918b221654739ce891c4a0a82738c08101960262737c0371d79397e75c80570cc618fc07f800d05f1396634285e49caf1bb425045938b260a8271ec0af015a356a61ac0bb016230d271bc317170138d65b88b4109722e2a35ec5c71d2a3a3435e4707863a1c1a713c6850e71387630e8e3508e1385e34684ee9c1f04840824dff8ab213b26fec16d187137de0ec8eb89bcb16ac3074de38c9e19626deceb91b7937662df861a9b7b1b642014dbb81be040a6dbc26f051536d607e828a9b6716fc66d4dab8d6a)))) (q (q (ReplayFast.packedGroup 6 0x3b5e2b58ed6a12314dc29141ed83da35e2847c12d0339423601b803106b9422e0de86a90d3a0a22844c02102793dae2288f6b1c5d3ade1c88eb6a10f02fc10e4f0d8c123c341164203847e079c10150778a8241da842c4550e513dae2ee83031ed6138c1f95083837a12f2840c5bf1d6941fe13284dea0fb0acc35f507b892e141c5ce4ffb80fe3fea83cc27104fd3ace12f8eb28cd719ac0aa4e73856a15640fb8e72a037406c09e4efd82720adc77e8e888d3f1a7c1c3507789e6160283ac54504390fb61f6860e948b13945225073856640d273ac56b1ce908e622a8238a0e313cc6d4470f837a3a4a28cc6070a3116662b08e548a3f1aa428f45198a3216643878edb0a3f1ce449945198a3e1462818d0310d7d40e62b09038a0df406c828506d8ad63952835cd87195a052c5fa50698272344a754c4531d51419e2a1839106b5419662f8cef02c235aa831c39106b1286629f8a18a0c300dc01a824aa0bf030404245718736150c2b84d578926355a82ec60f0d171a2c398505b8cae1b2282cc31b200d415e2b68376a0ab167c2d185fe897b153c26d85c10979146e2ed83ea87070e0c05985770a360d0a829c06b1f51414674e813c86ff06dc1bf504f803e008c09e504d871e0d6a825cc951a3a05145e9504998e632340bd8bfe94cb29e453284d514dd29ce2728a72a08f020404c4be189ea17541bf478397c21e0c0a6814f176112b626881a9095941162b68240a087136c5314f8980fe0d6a71ccf890a1e38e2820c265207f15142c2503d89a206a429d85b1094540ee2a5835ca07307f42a28530a06f3cf434686b481bb037474450359eda3b3435f503384e223f2814c2930b8a1792002c11300093d7e2818f5e89ff16dc27f4ea7892e3a9a000c03d00011bee24986fa907b0c2441e469980821a627a7c0491e9d402618d90289ec316fc80444d7888a135a7a4c10d1e913c461978f108b23173c7b045198a321642490c5bb12410276039809c8dd7149c3754f7d8aa23df2812c31b2049407e08a901e9df7011477d40e7822a039a048c0b501213ce60898f388beb075c2fa4fe988861ad23e4c5c10f910ff609283fc9cbf07ac72f44ab83d612aa7eec12f1fd13a3e0f58e8e9cf707c473d4f9b86523f7271ec5271f3516560558594986b02c471e46b7817a30d232fc5bb0cbd182630486b6809700ec0254f1f8bb23c7a266c1a1099940c676d87310c1d3abe2e98eae9fff114c4784eeb8a26145c739440183da3baa1fec3e3020501561fe805508010fee2dd83fa9cbf0ca47ff46638ada200a026c04d07fd000672f86990002198c07f502f807a044478e502d8b6e12b2005c00b014140ae2b68374895712ac0da502983be047478e50278a8a160a812c11d0bc2101a811c0c3100540862968378a03f09e4076464b8c96065a80ec0cb069e39da80dc0870a61406606783a49ff3032c7fc41e18342078277dc1211df51b9e2ed86e6846b08d4783c0c30109187e66a826f0c3d091e0378f06847f091c296823e8dfb124c2a786fca02f13dc3005011888a404280ac1210441404e2298422a0231ad426b86750e79403e00f8023027a109a806c54303de15f47378354a01714dc7b650098b563de2365c1f70d953a5e0858e96a00f3ae436c84049c5b01e480345478a8e38b2803c0ab011d0826104853086a30d4404c4fab9f56386a802c0411ccd3fe61a580989f8f032c7e3407b80f63fe2801c27905314006097862a9fff12ac2864e7b826239ea1f4c3e903693ff61a980989ff7031c04c4ff9816e0cec0474ff780f6023a22bc5db08ae08e27fac30b05f13fce0f880769fe300dc19380769fdf13f42a085809cb704c472d4fed8cf2065a05fc07d017e02627f5c0d902053fa61958485083d3f9e0208eb09fcb004c00c80768347068c13b4f559eaa03b27f1c0e11fad399607885b91cc93f862eb85d5060920f602082dd10793cde0898f36810302042984fdf87be18ba002c02b032e19e433d8f171e3a00140744fdd89560bc251bc02b146d1aee0158117062e28da317c1251b7518ae01880c700ed0b9e18482dd05f20b9c31786ba847315a43154235846a08e429840e781ae09e40734fdb80e201cc263850e9d1f0ca47474fd988ee0672734c4a91cd13f5e09283df02051b5608b80e90daa0ffa7eac1f103d212b27e9c40d1fa316e41e146998d323ae400182f89f9f0f4457540938166024a7e6cb8b08be2e527e5c0831d15394672888c09f8b2bfc2348afc9e2702b4557496f8ae62c4a4b6c6b905f525ae24a849712d625bc26d896c96633f147898b309f93046c0898acc946f3ae432c80e89467125424b8a3b146e28ca4bcc97912e93f1e1a780989f8b07640e98b1e8cff067c33f4fad816602ec54a48a99f5a231a453c8a909aa229a7e1c01700b602627e0cb8108d22e2a59acb3516a2073c5a24b3583ba074c59a4f9986423e625c4cb8916f6117c5bf4b8988d211845c44fbf959a11a45654fbd962604fc57e4fbb8afa23ca7dccac907a22ae278cc13f01ae3c627dbc8d717393ed62b98b4e9f23053457348d7892a125c46b466b8cd61ab246bcf9111ae3ece26d84e5119925e626989789f6312c402e86429f5f047c3e74c49892a126c6244fad892a125c46184d5118129367d58a4509ca29327d5c4d509b6291a7d4c01b0131) (q (ReplayFast.packedGroup 6 0x3ab2493c2af172d231e0ad8c608e7f383c16c466b8ad20de2153c66b054d16361a28a5a863f0c7c18244ed8b9211142764345918e27d42c6873f143a10cc27787251c7e0d1239fc5130e7e249c83682c10b4208e239fc58d13ea41cc4b2458d8a7e14dc50e907f14a914762e78eb28a2b1c94277434591fa26ca152c1f705490d061a285150681146624b84950a19144e289853f143a14ec5248965092a3df452a85190b32249a28cc9f504e2144c29d8a490a7e28747be8a5514ba39cc2e390c7149d144e52e89f514023df452a8a5d13ea163428e85550a26293c4d982730b9639fc28c8edb0b621cc439f8a491c5241c4515458d94ba435c39285090b1a3a2286bcf6d12c93df652e89b30aa227d415885cb1d121cdc31a900b12c93dd61588f7c9ecb14dc79e49338b9624ca515c44514553b7e29b90349a2f07f468b4eaf83e20a7a752cbd90282358271dc4510e69389e219853f19a9345e2b58ed88b2f01fc013458d8b9626ca289c5970b1a1474289863b0541316662c8ce902c2359266dc03f0cfd113e09c8433089d0aa62e182a894d317047ba4977832225da503ca0b033e2732502c19f111909f62df90811c4e09f230ec68d0c390a9615982a494070ad430e4907885211dc21346a1920e0ac448c45938c3a186c28e85928d071a0c3504a01856226ca4fdc5510c3919c607e867093e3134c85e49e99c4618d468b82a493bb172c84d49979daa12ea4c4c59b0ad6189a48ac5c10a6e136c7bb46a78a6e12f43538522913316fc7b290808dbf136c2698a688d9f1054337c5b90bf911ce2db84728a37099427e858688e715742e986de88af42041c08e3a87af15a41b8425d810609721d3c551088a172430b430186e2064e19083048303390c4f8889903222814218819314020e9c4ee838107ae1c94397866f0c6e11c4239843d0882110c1fa842913d2281c28d81330bb6115c2b4830107de0aac07980df0302026c4cb837687af390c4f88a050326280429b898b11310e9e72189f1140a064c50088990862064421c8735074e10f439b873d0c6a18dc04b846f13f60fd432f4193940a064c21c89dd0a7e390c4f88899086206442af86cf13d211447178915140e110c1eb846f08e20fd41bd8377010604f406f83ef0b7a175c50189890b5625b615e8cda922b1b3c7ff89e88d9f157c0c9843913ba390c4f88899140a10c40c884410d9e281c22a8eaf140629041fc82048d9f390c4f884411c8627c45028899032210c40c9843913ba0f5c238837b2081064e72189f11132281421881910326277439a8ebb0a8610f4718906708aa0e442af89e90d9e01fc50385c906ea04f448a8f5901b611bc2ce8ea48327064c2678a068327390c4f88899140a10c40c884430326280c2dc83d708de11c41fa837b07820ef4718855f084e1c1c1ba87eb81b61f9e041813c87af390c4f88a050886226421886e30c6a1c442c589148327390c4f88a050886226421885ab0b7e251c0c943a79c8627c4718842313d211548688a0686fb0d9429841938b5616fc72189f108861fac3f3853f1482336c3958ee10d0a38c44f483f908de11ac2f185e7032606540b1837d03be0f641eb8611074e25b236fc54109fa3fbc7a186df0afe3b7c2fd50d581fa33fa7f9c32d1fe5434e63781611a01434621f85c91d69245637089470a1216ac2d88617140627ec2a685591fde097c48a4e1188663842867c40d07dd19fe0e6867ea19b041408085d701c1432e19380370086030c20050c5824e12c2730c39106a9148639a84950e42398432f43438a420d0a843c56103fa096484382428bd3150c86243cb879617a283dc0d5146d248624a907a8e431c84490461f8b66187a864c06d0a21431e279862ca11713545335077a0ee23f2101c2030e513ace139908b1e59080e2ae8e470582097c7938eb30bb20d9c10150c587361612806c5430afe40342c250c381fa33ca860c5d90ca942fe2ae9040870702e41c148fd84e60abc47e50bd8a9e15d285dc125217303840804f2d84e63cb285bc1f7054142d6376852285c30b8417850b38cae3a5a858c3810a7215da857c5510ae91a3e347824ea15b07f42a48495071138ce2c1835509a238ca498c5bb0c5a0bbc2688931077942ae05f8376a14f388c8195029861e399a209c3c1078a104c1784f699c86295a771c2f107891f260998eba8cb70994319c5451e5d18c622484288a3f16bc814427d8b5a3da20dfc2e50789067e0cf81bf0c621f220cfc2b104e617140df851f0d0a1a743238e73052616bc814827d04f60a2c14481d3033e196c74b863320651f26158827310f204e422190a7054506c62b68cf4833f067c0d846339db61cfc2218ee2837f06fc3188e4312cd18c62e285ab213506fe2d790aa836318cc31881bf0f9206c2855c5c5056209cc28c851f0d0a1a743238e73052640a413e827b0bce0a2c14481d301aa042c18d83cb033e0ffc36a86db0c6606fc2aa8efca15313cc46150a79db61cfc7714eb78abe3ada84ec5451e4d426e13982b11dd63cf484d909ca14b07f412150a380da01ac14f50a18736161a365c5590d95427e2ee83ee9b6f0a4c6db509d9dd6037284dc7250a3a38fc73f50998272241284bc455085142562a28580a1270a8483bcecd0a45158e2ad907686ff158c2ec837ea0c7150c01b803120c5) (ReplayFast.packedGroup 6 0x128c24a89c10b5a125c4e484d50fa61f5c2458b5316c62c745c680b90232275429d8f3f0e5a1bbc25083130c19128e24b800f1392170424a89c10b5a13541fa85e30e2e18d479f89d4891f003c198c48b066209940fd433184ca0b7e24b89c9092a270477689d2801f003c1638b6883f7168424a84970b3a3afc2fd41ab892e126c0f181c4826f29dc586400f801e04dc24a895712e221ec139853b0b62426209bc00f130104d656c816d154d003e31d852b0a5e003c1218fa911ee2e72007c63b0f5617a449a81330a5e123c24a8527092e23dc50881810fee1fcc4ff88a10c0a16cc2e7853b026e04d4213842b0a46187c39687250dde128c25081a903560b7c10e860b001e02fc0fd833309be0cc437e8a0c8f5714bc295863b1e8a122c24b849b0f563ebc5178243038a3ea403884b111ee2c0a517c9ed15f208f457449ed8066126c24c808301b6009a3d5c5e90a5e14ac31d8f450916125424d8a39145e01c403281b515e23acc3d589ec9473122c295852f092e090c7268fa911ee3e4a517c5e9091628bc0828a3913db27b407e8adf15b609e455c4a398b42169424a8497093616747268f9d036a01d47a7818113da03f45794a2f8bd218ec3d58f9d0c7623dc84347ab891614bc2938ac71142282471882c9017e10dc3d5819113f117a6297852b0c763d142458527093612642f48a6b1e4e0b248438f9d1f5228241218031017e01f404d802720fe24842f7908b0f56298c51c86ad0cea38ac5174a678a6e14ec5334a2f8e6a10f40c480fd117e06445174a638b4a04cc53180e4a1173ec475d5087891616842ce90c70bf62482793c52b0a5e09047d48b6694d723dc31d45e98c76122c53585e911ee24822f4c52b0a4e16042f48f9d1f52421a535c5a10d9d23de24585a10a4e16742688f270bf629aa31dc935092a24bc4a085b10a7623dc48e88650c7640ca7d4c49709363e560f381c495e72b7457584b915c12ba65798ad7050a2bda53bcf951611298e7178104926b298c24b849b043e072449a8b4694c72ba41398497092a42dc3558edb1daa1cc41168a631e7e29da777c1c9168d2ba62d0859d091613442fd8ae914d524d60c081bd1239122e2458b9d1db23ea416282d109163bbc49a8fbb968e43cc5b44935892a125c49a893b09a624ba7d4c52b0a5e0b44162824095d3149c29582650b012b4658c8ad115363d245744ef5967e2dba538cef5162129ae5358495092e18248458a709c6f38dc18d831916f538de71b8b8a9e330c3c1868b8a868f125424c8346967f2e0425c8b3e9deb2c2425c8b1a94a7294c5ce4ed9892e126c7c74e6f892e1264228830496d70f448034b3996d6127c5944a53968e12e45bc478b973a2db424f8b3289170b4424b81f121de17dc24a8a5311e60cb43c582d3091a01a477a8a750bde39bc375848b0e4e10ec7d4448b8916123422c85df08422e345b68b1d15aa3c645824a539672294c8724e3d80920dd259cc78b0a4e3cba3c5c2c50a561e2c2978497093607c40e28ed894a7125424b832d1f751e2e87785f7092e126c0f881c5092a0b1414e8a531c7a0cb44798b390f1643d45b4478b8f121e2a87ac495092e0cb4479857d21e708945a94b39892e126c0f881c5168d294e24b8a53125626dc0de8b39055a27e2878c1f10b42125424b859d11e63c0c8704e3da1de17dc1698f968f171e2c71e8f7ea1df125c24a850703e239fc876c52b208143ae19790e69e6b3cd4874c14b02822aea873c1ef0a312c9e5958a8b06762c9a872c52b0a4e0b442c24eef8a56149c77750df892a125c0f890dea1c73dec17850e18a56149c2c250df8652143286ec227030d436e56b8aa502c22bba86cc1e703853cd679a8abca1af0cbc28c4b2580de01b428c4b2183ae076c5904ac7964a2d5413c8ac6a18f14ac2938580a16b16842ce85fca11b0d2c1784b3b892e12641f08304963f2c7c24f8b3aa0e310ec1784b0f961e2c1a836d0b50941410e138827a9f6b3ed45c8502d96662d8c13c8ad49f97079c0d94a75892a125c037806d0a1529ae24b8a6b09ca134c53a4a6b892a125c8218a6a9efb15cc5a9496f963625bc585400980123ce2776c4d512413afe2fe832f04c13ace06f8fca9d27168424a84970b3a141c0f385fd1d130cbc2854e7f865a146272cc8e711aa135446e4e119c22344c0a48bcc9c23050c0a78bc294f729ec647814f176929ee0a68a7a97c30cac7764b979cb21caa53dc151179929e66c38e0b08d23812536c52506ed297654f8ad502962c7252dc46708ca380a52ac40d0bf1293e29f85ab09b63dbc38845038a06141403b4a498b56245251dc55f0092010c75f4a2b97e235040a28ca88e0317043804a2386420cac1b84a1d8f8e1a2c13f49cb808a01241f9496592ca283472189ca9413095410e49cb888627ca27acbe10a9213d40f0902c92cb390c4f98441013e27aa49bc0990a8a020246fc52921191826504860914f6259453c823111bd19c613986708c13182449b84550e46182416089368c13027c30486a90d3a28ec32a85d9139629b40de89268c13272c3048133212d25964b2858c8017015c78e863f0ca6002c17d4a01897e33c2146c28d1d25259621a896493eb0adc4f4c1391c4125962248a79089629ec4b288df0e6a384451149b38e6e163c4f44965888a38c451d444b8896))) (q (q (ReplayFast.packedGroup 6 0x2b6e1e883fe958f0c5c1c38ef307fd1b7624a84970a32142c2ef856f0db92afe3218426934f2a0454284a1134d29ae05c80b3151d293678c8b7106362dda4eac11b021a2b924d3c159150d25e6020803f167925ce08d811916b525ae01680291515255e05d8f128faf00ac0168abe88272e2c7e78b7685bf2cdc16f8b548727125c4b58979039213944b942ed86a602fa050c0a1163a2db41768ac70fae0e4c20947d796da0bb456384130a562db423b8495093210ec178831d06e1121e24a8499065241c2209c4950932104c7518a4d14d60bc2209c957156e121c4ea852b0086030420980bf0fae01f480680a704aa3d1c4d38abd0c120b4c7d04abd9efa2e72209c5270b3a125424c835b157a104a563cb6d05da255c2ce8347078224d455b8abd89422e4c54f8149160929ae29380cf1f090bb65b682ed12af255c4e4c4850fed255e1d483b112de14ac293849706b6255c23d84090e0e0dc24abc0c70fe50bb65b689c9093212542ce8957068e0ca417880cf0b42125c17685fd0722141a176c49509320ca417881f105d9255e24a849906520bc401b85a1092e16744ab85fd11e628ec87849c994d627224bcc49712f225aa2f4c5e90b1929de18e907094d72adc1b38b6d064a125424c873505e127262958527139127b62bf8fb68bdf27b446b4393892a1264751843905e102c623e860a814302c45b680a107262c44535849509320c7417884970e0e012404d852b0b3a0ddc7cc83e515b229dc7bd86430bde2bba53bc3330a4e2a241ad8e2d076e19348598abc94d72c4418e859d068e0d8458c817b15b22cec7d783c087272db424a852709320e4c1928347019e24d453582f08727026c5b680370a56125424b8a7706520e4c024870706ee11344e3850d21e238aa53bc09b0a560dd4295852706ee3e644e4c57f1e8e3eda050c0b116da27240508b85092a126419282f1126a033c1a3852714d741345264a63821641ea526c9d5033927fe28388f30bf91926295837484c3125424b82608143125424b849916260c941a3893505e22a24199802900f202ac047864d0c921944050821f13fe3f2c5848227161609862be826093ff195c34b803b16360c3c4ff8b1507622af474b8ad9149a2c3408a81df1e39293676c8b1b061e0bcc53882ff078e3dc24ffc30f007616741fa900907822c346248b0703b240bc7d78ad893930bcc04d852b06f60dd24b7c4950932167417883270781047e2b7850a81632db408f89c913fe02c421345ef813614ac24b870706ee0f9409a40b1926a2c4c058803b07520edc58a85ef157a35fc08b8b1b005608541088b0b1a9a25bc30649ff95de2a2479a8149076e2c5a4e4c11f16da272421383b713fd28e67d0860914672e747be8b8493ff2db404d80370b42169424a84990b3a28cc7a5806113fd28ce04d84271c1e28bc1d485a1092a12641f584771d4627fa517c347006e14ac2d2849700921c1c0448377076e0f9407249ff9d760bc24f6c52b0a4e15fa4eac495093201cc038806b025e0bb417849c9823e10a45b684950932109c23b83531d460bc23ebc0c7006e168429584950a4e125c19485ef0fae049c0ce8e6311e61b3c28342ed8b3a0bb41e081271fca03c24d3c935170925c62fe89578a56125429384970a0e439c2c24935892a1264192908c823f047c211809b16da14ac1a383768f5716c429d906c8f431e843d583cd079e2b823d5cb7107a62b921a5c495093201fc1a989a71ff9078e02280df03c5047e08f8b6d092a12642ce87ab064a0d1c17883c10696229c47bcabd162e054454448a788f21fde06787f3825e06723d5c11f16da2c7424a84990b3a1eac17887f308420f023f9c527075211ec097835b0fb3031c0ce47d7819a16842ce81ef21ce3c0c02e819d05ae1b3a3d5c59d00de01cc1938fd9078117be24a84990b3a0ca4871411f81362db401b852b092a149c24c80db076e1eac08f85ef1d163e24178831d06e917be04d852b1c790e4e2958e84823f125424c832505e20ec41c7839307221f5c1b087d90fa616842ce8b15162212d458684b1023e17bc56c8b1b0bfe0f442f08a328fb3036c2d08cd307e11f5e58c87d3824e06723d5cb6d076e2e4c37ec43d1da50c861908b3a8d071684022804907e118ee095861f8656107a305c12709b917a624a84971499165e24a8497114d128e233814f1149128602189ec891f125c24c831e846f03040ce41e38936126401885968367078c11b81b2891719e478b901e866307747f3429583e217dc73f4241807e074c30941af852a1a0c0d741fb8b42167474985fa839313542698608826b04d40ac815b1545003e2458b630392003c140849709363bbc00782ab091623dc5ce852b0a5e125424b8fa90482097c0fd850685bf0a1c56f41c98662003c155849709360b7c0e48fbb12150b7e245800f05561684295852f0a4e16741208fa90bf6160416f400f801e123c25089d5094616842ce848b0bf61f642938f330e9a3d7a251c495001e123c25085a10b3a122c2fd85fd065e177c24b87d30fae273c28581cb094617a430586cf136d182e5a98b63163a2e1405c8119070a39b22f4c4971392153c24a89c10a7613441bd8f6f1e7d128e1648b688943125c00789c9092a27044e984d512422da4164800f13a6123c29585270ade431c2c28e7f0396) (ReplayFast.packedGroup 6 0xbfc0d98b3e85db0ffc36c8ac70d322dba0f6cb6d00f20d1c0508495092e126418e870705e20f1c1db833306a610ec0f68fad05d907b603c8b6d092a126418e82f106a60edc1a380a1171211a47df81ed15290bb608d83ff158e190454a8acb0052052c3ab80568393028408d8b6d00f20d1c24a849709322e047e080bb03920c7438382f1078e0ccc56341c98142046c5b68079068e3f040e48a9d170202ec71b8b77008200a43098f1701220edc1d78ad3078e104c79c812301a6040a0e4cb77008202845b68079068e2e0405d8fc1023638dc1db8ad300560bb2048cb6d00f20d1c71b80a1092a12644b98307012207245c58b81153a3f0405d83b706a62b4c178802b063a2ddc02082ed875e184c2098f1703c63cdc58141c996da01e41838091014225cc1a38e37092a12641db81c916b62d645488ac508d202ec1a9802b05e20c745ab8041075e184c1e88f1715be3cdc0f18af683932db403c8347076e0bb418380910b4216742ff80a112e638dc0e4807916da0edc1a380a1073a2dec5668a9701760d2c1cf86131f8a3c5c79b439d80f22db41db83470142062c2f0839d08d23efc54a8353069602fc7de8fc512ae128e06b8a36873b01e45b683b7068e02841cf858d0176255c21d80bf15290bb62d0859d0bfe14ac24a8527092e00ac3eb8acd041a17842c1839c83932db403c8307012216842ce85ff068e14ac24a8527092e00ec17685e1105e20ec2bf81c885db2a5c1768ab0873f01e40508b6d0c26015c78b8641204a2b3454b8f3706962bfa183c30703ba077c0ec8b49041a2c8a183c1cb092e126c5b081d1038a2d12048c091014202cc5b68079068e38dc183839f076e0014569439f81422db40a583b715a50c1e03c80a116da0e7c183814b076e2b12183cb6d00f20d1c1cf8091014202cc01485a10b3a17fc4b98e37060e40145ab439f812202842d0859d0bfe25cc5b68079068e38dc1cf84a3076e2b32251c0a1016600a45b68495093217842c68a77076e3be40208ac8873f024405080b3005216842ce85ff12e62db403c83471c6e052c183839f0bc21d9c733439f873e2dc2183c49509320c74178843b11510246050897316da01e41a38e37092e2e247e080911f7e0c1c5ad81df073e2dc438383e51e922b921cfc1df0142052c059802900823f9c309864d1e2e3a3479c430781422db403c83471f8202447df8b8912e638dc2348b5903be022e210808a83db02845b684970e0e0f947a48ae2811702840a58b6d00f20d1c5c480b301163f140f68b6f06da28ba0f6c0d7008228da048cb6d076e01e60f680a1032207b42ce83c101420e7c01480b3029e05045c38b010236128425a8ab316ba00ec03c8b91063617840ef8ef880f302840f6814f0b3a2db418383250782050458084a1156601e425a8b5d0166125424c82f1066609847d48f9d169e2d0c59082270d1e02421cfcae1153d0e7641c81c9105507b61838b6d064a07b424a85a1092e16744ff8b6d064a125424c839105e107b6251849509322db4183832505e22b840508497093607b403680d1018a0e740e2839f10b507b605084a30236125424c8b6d060e0c9417883330b3a2b842d08497093607b453584d9038a3b640e585ff0eca1f3c7d18707149a3e9c37847cf8b3a136424b849b038a01c43e783c089b307b4251859d16da0c1c19283c1092a12641788ae101420e7c547885b01363ebc4d3439f966a02845708a6b0946046c24a849916da0c1c19282f1066616741e08497073d07b62518ae1092a125c0d581ed008a012434187630ebe1d44579841307a213644b58a9283db06ac251859d16da0c1c19283c1092a12641788ae10142168442e896b0eca07b42ff496b83560284251811b092a12645b68307064a0bc4199859d0782125c059839f9f5e3e8c3838a4d12f21bc21cec495092e03441cf839d16a22d3c2328e5090bb125424d81cb036a2cc23b2ca9d1532119446b839b11511d8624a8527092e0e448268e508ebb125424c832505e2125c01d875d0ec22ad426983910ec9216e297852b0492090c24a8497153a2a645408a8d08ca089c42d885d10b2134c1cd885e894716741e080a112d62ac40b084a292d716741e080a109422bfc0ac84a39f5e2b92183cae10142062c293835b15e20c1c5c38a97067a1234251430781422bc405d8b6d092a12642938ae106b60bc418e830700e625bc7cf811b12d60ffc36c86d70cf62c3459b8b3d029e050c2588a86967b2a645b98029028201045808eb9096a077c5ae4b378176065a586c0a101762db424a84990a4e0d6c178832900c200dc352819692d702845788b6d092a12642938ae106b60bc418e8329060e01d4039896f078e25ac7c6841292d7149c1ad85a10b3a25ac0ef81d915f22c342ff8b5d029e0cf42cb88ac961b125c24d8c49038a2cc257cca8b18922a424b5c3c7161a125424d8af9036a25aa586cfeb1f4d2be608d80bb0a4e0d6c7cf8eb90db2101c57c83d11f5e2bb257ccb731526053c19e859695e32db424a84990a4e2b841ad82f1063a0ca4183896f01423e7c5bd8a9517022dbc08d80290166010457c8af1075d2be60ef81d916b231245954af1878e0f447c68ae295c3167457083c0959f2bc4580813f159d2bc60a1814d15752ba65be814d15952b865b689350a56109c2508e3d0c85)) (q (ReplayFast.packedGroup 6 0x2db400183a9006e05343528b4f16e6077437a40eb80062db407585f721bd03ae0488b6d00060ea405081ed022600ac1938495092e03fc283850b081a07ec0e581eb0e0e25e410780eb029a2d745978b4316e609e4185867e81d702840f68113032e001433c830b1e2e03aa107c1ed16da000c1d483b101422ba45ac8b2b0916034207fc08921c103ae0f68b6d00060ea40508b7316522d5c0a6901e81a3024405081ed02262db400183a907622ba40cb40918112028405d80b91695022e32b852716da000c1d483b112de0d6c05081ed02260c9c01b852b092e1c1c7cc8b3b078e10241bb858d00fa3a2c06980e91f2202840f68113011605945af408b8cae1984075829301fd02265b6800307520ec44b78327006e149c108835b01a209841078ad301162b2404481df03a62b1472d8ac0811708445b680030762083c29383a912de0d6c050836301220902044c0a1041e2db400183b105f62b1408c8211150602cc01483270a4e0ea44b7835b04c22b4c044808b008240a217dc0a104222db400183b1041e2a0c0598029064e149c1d4896f06b6098456980d101160ccc01b90cb08022a840228039009238b455c8ac90c9a0434758420f81122db400183270a4e0ea41d8896f04220d6c13080a1092e083c05980ad153a2a041b181b321962a4c546820d152212e4545827912c60e6c20a8392841f022c10780a102260224325424181122db400183270a4e0ea41d8896f04220d6c13084970e0e2cec1c8838f081a17a4575420f8112149c5b6800307520ec44b7821106b6022c3b08b6d00060c9c29383a9076225bc108835b04c2022c19980a1006e2a741838e2d16062ad402183671d6607265ca816515d502261088b6d00060ea41d8896f066602840f68089153202cc1208b730392083c580424196da000c1d482110a4e0ec44b7835b064e0d8c7cc8b3b15662e3c0bd8ae6839302845b68003075208440448a9901660c9c29383b112de0d6c1308b9103da044c015808b06660c3c0e48ab31c5a19347848fe70482077c5a18ed916b907265b6800307520c9c29383b112de08441ad826101122e4454c81ed014200dc02181b31d662d0c4af8ae681132db400183270a4e0ea41d8896f04220d6c13080a1031600dc22d808900860d8c0d9820d166207241b38eb3172a2dd41878ad083932db400183270a4e0ea41d8896f04220d6c130808903660834598836312f207b4050811316da000c193852707520ec44b7821106b609845ce8a9f160a2de405981c8811302840f6821116da000c1d483b112de0ccc17f8f9905f602245408aa5060f02cc107cf371bc60c1a044cb6d0a4e000c1d483b112de08441ad808b064e0984050875d03da044c0688333006e02b41078045024a022403b80d3039603a451b86590c9e38b454e830f15250bfe050845b17310bee0f68b6d00060c9c29383a9076225bc108835b04c2034405080371f323f7c1078a81156a2ab4551830f1e92077c0e98aab1cb62aa2107c1ed16da000c193852707520ec44b7821106b609840458333014202b41078e2d0c9a195c74b8aec841f3e9c54e8a93150a0c3c53181d303562a320f6cb6d00060ec456a41c9861e0e72048c1611541022e5b6800307520ec405082111cf901e65b6800307520ec456780a0800702845b68495093201e41a3800306520bc41db833306a6022c0f781c901221b74566814b152d07265b68079068e000c24a80a103163e5c24384d108560722045cb6d00060ca403c8347092a125c04590e111e5072646087ab1191022e5b68079068e000c194808a81232a540a58aca811716842ce897080af2cd41078b308007000c0488c491db22cc2001cb6d00f20edc0018acd01423f24048805705da2db403c834716f602ec71b839d15fe022c1a58a968117000c0508b6d00f20d1c71b8fc9159a2dec05d809100ae0bb401586131e2e3d2479c8ae501a606ea02bc05701422db403c834700062dec05d8091051e38dc24a8499063a0bc41db843b06660d4c7e48acd070e2a5c17d814b0d921d5c78e405796da01e41a380a103163e5a001cb6d00f20d1c05082ff0142000c234809116da01e41a38e3703da0bb408d849509320724015861300ae3c5c31f864101160bc4037839f073a100c7e285df07fe39dc54a43ff96de3ce47a4800d15c60bf47a88ef481172db403c8347014211a45c4811b06a6022c54a41c98142000c5b68079068e0edc7df400381222db403c83471c6e07b417681c90142046c14784950932000c19982f1076e0ffc20382fb075e0f1c2518f711f71128e176811b051e0bec77c83af00e60e741e38b050946052c54983d11b762a12251c5df0bdd101e03c8b6d068e38dc04881ed093212540018333076e0ffc178807300de0bb4050811b069602fc04c801b080e00ac1ce83af15f60f1c1e8810315ad101e55d815b15410ffe5b683470142255c05f8fac800701e45b683471c6e02440e481ed00050c1e0a08ff685f700b40148af885db3b644bc40038142046c5b68347092a0bb4183839f070e1b2436b840716f21a5c7f3800305f6135440b843b0ff10e7e1e380a102362db41a38b6f00820f4457181231b762bf41ce83b715950e7609f84a2860f2db41a380a105ff02a44ab8fad00fa3ff2176c11b07fe1b4c35c82ed017602e44ab8b6f1696) (ReplayFast.packedGroup 6 0x16ec2a0824a83db0194019803700d2078e1df8e31083d040e08181c9886a3552081c137104a004c032803700663f4c08188150b72018c01883c50ee606740c881c908423d3407e87d4839304dc01b80331fa62054412801300ca040c07687d4835714cc29d853720c220a209bc2c11c9204dc22c8065006600dc0348e75083e26241e14137835604dc72483450b561d540328063033a00c40098011006a019c03487e1027a04e43cd827103fa07cc504881d0a66152437f89051032144408184e5197e058c68841ab8356208c09bc033006e391c394859b026e11d41e141ab80ca018c0348459033a39243b6884903221bfc20f881307f2110422a8d82826f00cc01b859b078903fe6848dfd198d03b62208f7281a3046464d40a1863a0b82049c4cb19ea0702028ce43112a03444508443113e014406888a10b72014e44e85bf00a6186a028c0511136157c72188950b521cec39b86ef0c6a1c4c44885bb0a8a09941c888970a76025c2158e3280a3034445085b9113a21a42d480a10302136c02885b9113a02840c084db01a222842a88e43112a024c44985a91c6210ac44f8537122a148c22e8f6e814303444508e43112a110c04988931b52134406888a10b72227443485a900a3014444c40939c86225405083f90125028606888a11c86225421f80ed113616e444e827d014103b604985bb112e03b444f8e43112a0344450843f01fd03b606888a10b9221a42d480ed0e5503fe29d855f01a2228472188950b52167404b8713085622442a282651eae0e444298e3308da3572076c68500a2179a075c4550e6903462cd8654814316ec44b40938b722272029c2bd10f90146149887c809b0144026805308fa120c211405380a202a43f9804d0b3a014400182e50c160f0a026c04d00a602a400182e50a4e0d5473b842680a7014c02880a900060b942ce83c3012304bc045c4810339014e028804d0a4e000c17280a900a6006c04c8355024e10ec0ce4053824e03c2026ca9f009a022c02980b5000a2c2c05487d30113000c172859d0785014e029808b1f46123c002800305ca125424b8079011206ac16b8ad9162a2c6c5388b1107a228c46248b0e8113014c0458005012206ac2d080790b3a17fc7d1848f041a3e8424a8497137a27144d48089082502460d5813701222bb41428b46812306ac16782de80a7014c54f408b809a02a43f98051800a2c72026ca9f016a02ac05b800500060b942938497009a01440298485091e11fc23c8ad9154e2c2c5888b17163201e40d983d3067e29c41ae8a1480a702dc5c24051970a16842428479154e0d8c1f9404d8b42013422683ee809b2a7c05a80ab000a000c172859d011602440288053009a024c56c40538006125c58a8ab1169a11f4241807903661e845c38e35067e2852028c00305ca149c1ae84831639013622c80b5015600140288053000602845538b0b162201e40d982dd07a229c402682fc8143000c172859d0127120c1de409181162a7c05b80050a562c4c047847706e1023e00182e50b3a0ef2045ca9f015602dc00182e50b3a123c5718aaf06da2dfc0b88afd09420f0a002c0b3015a022c7d68a81000a2a141b3816515350016059808b000a3eb403c8a9d015a2a040d98a8d06c62a4c25c809100863acc04740918006125424b8035104e127c545408f8166022c0568a811f5a2a1c1b3815f1535022e10880048113000c1728b3909722c7a03cc32d04c1002616e82f8800b02e45a9400380120284002845b16da000c1d883a900f239f44b781ed06662a7c18380890c9a195c74b8b9915da3f7c582408981422db400183a9076225bc19981ed01262a7a03ccb6d00060ea45c98b6d126a00140508467170900265b6800307522e4a002c0a103da044c015808916da000c1d483b112de0ccc002893514d639f403c808b011e19e433d8009151e0cc4549408f81422db400183b10752001449a8e7d011229ac0f68113032d022e03c800516da000c1d483b112de125c3838391071e10342f4407981422db400183b10752001449a8e7d011229ac0f6811300f2022c7f680a116da000c1d883a91cfa022453581ed022625bc1998f17001203b454882791f3a2a2a045c0a116da000c1d883a9000a24d473e808914d607b4089896f06662a740048fec80f3000c0028295173900267848f170012023a002c08916da000c1d483b112de149c1ad809101d603fc0028b8116a207240ed8b60800b03fc0448079000a077c0ee8b4880f303fc5b68003092e0c6418780d116de19ec0248707081a022a002c079012207b400280a080f303ac048852716da000c1d483b112de0d6c05081ed022600ac044833300f22ba40a681e306322d3c7da8ae703ba0e3401e8ef081ff14ac293808901d6160c0488b6d00060ea41d8896f06b602840f6811300560ccc24b80ff03f60bec0e483190bd2083c204814d0e0e3ed41768ef6839307b45b68003075202845c881c9029a0104185824085f7022424b849b0396071459a4241814207b4089839d14c62c0c0f18aea841f03fc2958527011203ac2c188d683932db4001832701422ddc7cc8b3b039107ee07f80030a56149c04480eb0b062db41d483b101422ba446b8b8081ff2e1424b8b6d000610343838527082a14ac04480eb0b062af440f88c5014207b4089802b0112))))) (q (q (q (ReplayFast.packedGroup 6 0x3ab21f7c02d19b50f4e2dd8520877716cc82143b5824206721cfc5ab0d4d0e3e156851c80130c24004438d88aa19aa1bfc2c11a2d0cde160833686bf04a40958600869716cc8184345805e20f219bc1fd1dad07be008832f03de3c12198c3311ade36240bf8c4286630cc46f6816718dd0cc60b5816918c50c9e31a8e2304e23db428b82a0854b04e4152431d88621d8a183ccff18da05846c342ff881a019a17dc52506e9085e08d81190bcd048e103821706de14c2080c3df146903860918101020a0f9c07042ed85da2fbc1868bea85db0c2c18b8bec85c30dbc783429b80220a6a165c0111fe50a26751841e844714d429b89be83f700a405b861883e70c4401780bb0232184a055c029015618420f6cff91f8e0efa0f1c0df0d6502562eb8f2280d301bc036850e80cf16e41e04065805600a45d640638d0a1a742e282930a3e0a24268837e80b3016452f842f11d101662168433119500de2eb85b914a900ce2a58201012a0872018c02d1bed00560088077080207bc2fd40118066019400887890fea213400a8031108e004e29b90728023004c008813d212d00d61569034802b005401986550f61005601887a700ca1dd401987b1002a019c03485d90ba6070c3d187a90a1e3d4c3c74031806e00d4018805903f61ef202cc06503f620cc3c087e520c63cb43ad87fb1db61cc47134035893a00cc032801500ce01a402c87890aba00d202cc0310066016442687f50a760d7c81a40598aba1274032801500ce01a401ac54520820994372850d0bb21efc1b0822e8063019401880350f5e1dd43c7803703e6151413287930e8e08747968edb03c61cc429d8523085610cc46f8796806f151402c403380c607b401980370fe21ebc11182cb109217247e98812859709c473942238b7e07b40318e7304e21eba0f6c0650f0e018e032806304461c9428481ed0ef63a6c3db41ed887207b2111c1ed08560b2c29b84ee80c70bb417080630e5a07cc389406380c601a472182cb0ade0ccc1d2803105da0e041708bf1006e37cc19b80351b3a2e0c2a881ed08560bec29b860700ca1a1c34485750aee134424f83fb105a1e0411183ba85c30bb416581ed08560bec8688065006600dc7e982e085f714dc70b42ed9c861854019803705da144c7e9875505f61cdc31a8e270f350bee72188070b920b2c2228eb485db390c032877f03da10ac16585ab21221c942848e9b0f7507b601980371b1e390c0f642e18efa3a6c3dc42cb85c21e9c2d982cb1c86207438987250a1201943c28e9b0f890b8617d82ed0ab20b84165853f01ba16fc2e485cb0f721f3401980371fa50bee2d885b303c50bb617082cb00ca1dd42d985450a7e00c401a82650ef2087413881f50e8210cc84942e1856e01943bc82bb0f690b7e2e4843f1ef10b2e03282cb20c61dec3cb82df056a1f7216fc1fb0ff614ec032877b206a1f72165c033006a00dc3fe87a70a8e20a429d82df059616fc2e486091fa6203a16fc0650f0a0aec3e242cb8b6601943c281f98ab203720f9c5ab0b661ea20f1c1fb0f3d072675a81ab8d1a4242081ce3f0a12110c15b859280cb072416580650b7200dc0198fd3020600d43de87d10f720fec2a381f909a21edc3e281ab0aa207cc39d868703c615d41c087ba859700dc03285b9039200d416583b510650b2e08185cb03920b2c3f2879f0b66426a165c0650b7200dc01a83b4841f00f453141c98392083a14ac5d5049713dc2fc420f841e019401980370b720f14125842b012e1f42125c24b052a10ac04b8822852b00dc03280331b1d092e08180650b72110c125873d0c6e0a5416542cf828204fc5da42cb80ca16e40198037078a0f0c21583f51c321db214ac033006e0b2c04b424b806e01940198fd3049509862d8871283930724032420f80ca16e40f1820f00ca00dc0198fd30e4a1424125c10304961114221880684971ad4081420f80ca16e401b80331fa61cbc31b87250a12040c3dc81f30f8a083c2aa87c10baa13dc12587bb087e0f141e1842b07ea11bc0c8874a849716e4492420f8b92185c21f8e430f7507ce86887bb03c710d413040659c8601940f1824b02061edc0cf87dc83c70b3c107824b052a0b7c52087250a1207cc27281030c2a078c21f8daa84f70a4c137827a85bf083c12582cf09ca07cc42242cf841e1274032806300ce01a40f98511074a00c401b8bf91bf20cec7044295841e092c2d6882303da10ac388872b0d0a0a543cd851f0f750a56107824b09ca07cc40e424b80ca1ffc081858d041e212421680970e4a142422186b50f99083e01a8037041e092c416420f806a00dc107824b1031083e01a8037041e092e2dd83b484830e047b7420f80ca1fec4198a410e4a1424081844302061ad43de41e389a2139426a880f1b52386a032c06900ca00cc01b843903c504de21e8734820700cc01a806700d204dc081884b03e6211c120820f100a151c41a85110b5a092c42687b11962368413c8b971e7d098601980370789092e09b81030496212a107c137041e1ec2125c5c50fa909060328063006a00dc033806909a213941fd8836841f04dc0f988470206212c42685ab006a00dc10790910e561a1412083fb09a2147c3ea42419096211c199806300ce01a441a851109ca390c41283a507023822107c42d1c8620920fdc035006e) (q (ReplayFast.packedGroup 6 0x316a03bc4fb00ed1e6664b813f1a451e5e7278d5e87af15a43b280a7003e288c0c983d68f2b33340bc8c3e8edb359c664816f1a1519763c987948ad715ac60346518a4e0d521aec52706b90ba61d4865c82af0ba40ab443b8b4a10ea0ecc6510eda36440ec8dc08f2b04c414f479380ea3c3a3c8c6df0e8214dc76484ee8f1f3cd4544878da1d22a0c09f8a868f13152471c43d78ad23d741eb47879f3219223c2c1191cd51e062dd849502551d662b787808e8f1d1c3ac47819f6623623bcc1910e8104ae095870887df09e41f7435b8a960d6a2b5c14b029a2e9a10cc56b0485082610c820887d30fa42dd81b48dbf1b7c5398a60873b044c1ce476787d23a443b340b381661de23acc75918e6043c643477f8efe05740ac8cde8eff34740b18cb48efb0c141eb46518eda19423bdc03f007a330a059c0b901651de605980bd016a2f22350c02b005a00a45d741bf8b3a06fa07fc6a101fd10ee072843a8ec300f43b047658ad20dda35bc03d0ec91a6605c86b681ff03fc34c8c1d02f232ca3bac7070d6d1dce0ac816302ca34d23a3c1130e8d1c1e05e87068edb07740ea81db0d923662328c6c90ca11d9e24d85a68d9331a4364465183ae077c6ca40ab815619442ca4765808200fc66c4761807e00ec608475d9abe314c0b08ce28c0f357c0ac8ce287ab0f546318d6f02c233ca2bec57d0c0d034608b80d08eb732ec0b18d308e831d042c64759822a044c0858cc48eab2d4c2d3475383a2354a350c6990d42059c0b18c0c86330abc485430f863238241878dfa86330c641858e0081671d4c05980bb17a91d4e5e280b71ab51d2e6898c4302da33423a3c119021a31d235bcc350d6e313a3a0c4db14891c662338dca8e2b3cfc2d88e568533076c14c470f9a8236040ac8cf8853304547aa82988e0f02bc61d46ff82d2058463c46f582c22eea344c0c50d111bc61128229180107ce78b81f28ddf31ac7c5832b07851bae2a18e608dcb049420f46dd87a22032364c6c90dba07740e78dac8dbb1b246d181d31b811b260e881df03b63692363cdaf039e370a353c1d720051a9615f88fa8d4332dc684816118491a6634c817302ba05bc607469981fe056c0ac8c128d1f1a3c34c8bf506722fa234cc33b067a37d2347cdf317e20cfc702468d83ae076c6cb468b833e238a174c2e9004d1a2619283a48cff10e438a4679855e223a338c2b3055e2142336cd87028e323a281c4db14d1107628183a10746107414d826905b10f262a784db079119ae24a87188cd338fc2848273056224ca333cc511d35004602180108ccb077c01581151fcd045e08b811b023a321a276d0331c4a13b2330cc7f1a12052c5df46599ad6328c09f8d328c3b007430e44178832105c2588ee28caf01d41d2464f88d23502326cd2b1a5e0cec5df464b855a0ad44cf4641828a0504644463f9aca37742348dda8c5b030406182d886eb15941ba461d803609da30bce2513f5182e02381e700ed02867e980a10129181e78d8e068b130adc2c445ff8bae433a2f7cd231a8215cc6a545898b1226da2dac17702fa33022c4c2af13f115f6230845f1c0514f6017802d00522f3a15dc2bb13f226dc156892a857714f448882bb130914f615a82b111fd148615982bf1321147648e82bd11f1146e7b58180891f35846a782791911122e4c1826f129908ee11d8530890b16cc4ee447d888627ea20dc19b033211f4247841b090a122a23ec19b033211f424783a11f01140e1d183a1053618042be82d88977383c67943c98b863a0c3428d5709760f242f144ff8aae1c3a272c9cf133e0e044db44d980e6263a17dc2fb0b09095e29c83812179028e0518257214906ae0d590d088131034204858c86a302041a844a582220c3456d41538176179c2f1821702a5128e24a85b70b4d0b8e2d183d30c5a17ac32f42a79c62114480e90aa84ff0ad46ff415785c6009a0aace43005a00ac0ab82a702aa1e442d984a319aa1cac323851d04fd128e29b907f0fd905560ab82a702aa1d142d9905d0a0505560ab82a70f9200a401581550cce199433686471c7e1cc42818d210d621e32153c02900561dac3f787ad04e21f240aa82a70cd2145c37784a5106210e427242a7805200ac15343418a6e385c8684157805200bc26c852109461dac0ab834109fe0dec421855f2081055e014802b02ad128e29f84ef005200bc396872b0dde1b1432384a3068213fc29e837b0a361fb43d285038b66140a290c8210f321f7c29087528a7b1d642c487e28947128c29e84a50f591626418879d0a4316cc713868b0a051366016802b10021e5426c87da8a3b09bc3d944ff805200bc27f44a3805a00bc29d84a28a2716e420a850b8ba617f2281c02d005641e20abc6c70cda06440ab44ff87020d02252c02d005e16d425244e5805200bc1778547042a2f9a26cc5b304e22872251c5b1094900460088be0893f0044759449d802243c2247c0110a0511ce0088472891700442c4448780223bea23ec0111efd11e600886a488eb004427f425b8022096a236c0110dd511360088f4a883b004420e444780223ba221dc0111d15009e008802680ef004403b44078d420aec15a898c837f06fc00144038c3a3d92200c01106563b721eac3d502f2059c66843ff855e19c21c1c53907050fee15c8ce0851304bc14443f3888e) (ReplayFast.packedGroup 6 0x1dcc65e816b196d240e29b8cd691f717cc2f685a691bf362422e8d8091b305c40bb8cc69133344c62181731add222668381731ac1058e0b1815d02b233aa0b1cd2f02c632e242ec15d02b233c23adcb9b0eb5216e42d8d3102b6317242dc15d02ce30aa426cded02c63402425c55f04be09ac40183768f2b1bfc60446f597961bd45d4478d8f1a1e5483245898a7628621bec58913f20af44c2434986920df2424c4031441211e07e8572908b0164510484382220474662484182320434673483b9a1e05bc6674839856a0a5a419c2bd056e21f2417c67110a60afc41746a58d4a20ca41bc0cb1ced20d603790c8906730bc01246a5857a0092290c3810d49102e15c85208643102c190431986321472418c10f1995195e26c90a30cae0a7a417c2b9111d20b615b82bf10a5204e44f881311c920a67808828905716ac6d94829857e246a121c5290485209e49789011226067c4964823904629e20ffc5b90779009e0ff8026904b036c80d482394b636142318d80904331040bc8cce903f17a4490481d92823c2c50848199a6a32940a28be282af00cc0ab468b8d16182240bccaf17ee052c6c4468b91361a2c44448159a922fdc0a28cae8ad715ac61f4813940a23a2407ca5913e6067c4d84801900232345e581451a1d201e441819f1129102e15b840a8fdb201c3f6822504522e8a3f6c7ed1749201e3788145044f089c11282291841089e61282271a311bc63788c93044e300a325c91f0c962792400c801190205045d94801829604fc5e047c993ee1c544f7479194be1c545254583865e0cac2c1478d8f1a058c0b08c5e8f1b33bc0b38c18862b157c1bc430980060c541848b768ecb0acc1a54011818600442c2475988621f1a357c43108de21043e345dd8d461a9a13fce2504fd127e3578928881f0074844440b857e245a190ca0d056624ea061c0430185096e19082d105aa0b1c205840f04b61144198425b808618b412d88031c5d0f8e0ae8dec875305d461c43219c620f8c2d083a9157a125424b859d08560fd42ee8321173a127c3c887c91639127e576816508422e62190c52b07be0c8424f83788bbb15bc1f183a914660cac7188c6b157a125424b842b07ea10341d685dd0f1a1e4449045dd892a125c2b7875912410ea62b78e3107c60ea42ce8527092e10343b243e3881a17741f1856f0fe63dac03447fd9e5608941148c4a840b08142774789994e2f940a28d388ef334bc5ee8145193d1c3e387877902de05cc60d4779986205e4660470f98c633cc0b68d388bbb38c41f1832f081a15bc1d5840f075217743c485068bbb38c471784210bba414404190b908fd0bf635c82fc87c70f8c20784dd1c6210341f1856f06f60fd471d87a7018a1de46d4842b0e1e11446c58c7102d238523bcc3a9075636a419587888e1f1de43ac43e39c621c3c1f183ab21751c3e71885730ffa1f9421085ef0e1e05b40b787f301820b2463147fd90021fcc06082c90ff920160a285ee900305943cb47c985a617ea357ca5f13ee259c3578a5088ff11fc3e447ff9f5e0f5a3fec17b02fa318a23fc47f21a51e1e6f58cff02f231b2387c7970bde1c3c0af83df0fc91de63bc87908807154420140d18226034238ac53b0e291a9e08a86a6854f0a9c7174237824208da364c7870d911c1e05c87068fb3049c3ec449f8086127a3fdc1fd141106be0eb81ae8a9f153c5274617856e185a3fcc2bf056e14723bac7751bcd1fd60a181411531185e30b82a28d9314ac1bb41d98d9207623f8cbb702a231ca3f7cba102a22ffa3f6c22717a11f967038ebd1ba11f8e5eb8151192d1f862dd8f66880f101c3f08a0f055a274a3f0c407127d0c0624c84970a560c023efc02b1d011f3e3e78d1319a205c46c447dd818a200a3e7c7cf02b2057c68047d79c22361c5fa81411a8d1d961978e390a0d11fe0b481651835007e075801e87af29ec835401f81ee15bc00f847f099d007e22a822f01ee1ca400f856f0912091c1eb401f8ad23f743b280c1014e007c1804489886a12223e4ccd11b1205ec621423b847602123d7c0b5016e372a23fc32b08fe1eba3dec7c90f2d0b3e79882cf0f7a320a3eac02305e10fbe6ef8d9f195a36e408a83ee8fa32ef40a58c7a8f9f33040b28d488f9b362c2338e088f931ed40a587ac8f8b084416c466d9b022fc40a58ca8887719b421d8cad0286320a3cfc54b041614c23cdc7970bde1e6c09f879e889b16742d2844c826b04d486d47c197262c740a18b048cdb10ec09f814d1a8d10ee3368d1280fb010c7ac807d08751ef60a58bc28f77043408c8ce88ae7340c671857319f11dd62b98dee8d331a643ba42e98a4a033c06382e88f730a1c1428dd6850333cc66e828119d10ba617489d089f713ec65c8c2902f234ba27dc7b909f630523dcc17302da33aa00ac0c900291c3e3cb85ef02b21c3c30385731a051ede3d98d1319a205bc6b7412b876604aa3dacbd717f215cc5f847b38f6634e40b18cc08f67057448147b180c2017420f47ad8f5a325a3d7c4d9083d1eb6658857319511ea60ad8c628f4b026410d80808f4738146e785731c251d2e3a587a30f491e9e19583a48f4b30c40b08cc08f47056c0ac8c1a8187030c00a479f992e15cc65846078c0e348a3cecd81195204fc6a047998f32357a3cdc5ef0f2e04fc65444fb82de))) (q (q (ReplayFast.packedGroup 6 0x1c04080c70fe60ed47fd8421003a3a8c4e380330592085410583931eb2210c1b2840f0cfe144404990450f0e021c3ba837d086220a440e40878c121a94407891f1bd102060038033003a0204164842106b6413c75189a5127e3a8c0878ec28103108400e80071d46271c0199019090e0d9c453836106ca2224207854b2076406c17280e3111239544e382c901261e1c1e98ee70f7e1f8c3fe80810c1e10c43a0401d803a021c0038033018e0ed403e82c90e1d048e2a2820b01123a62043c01d000e271c01982c908da109c0918087085615140c5843d043a26c41bd82bb0f11048e1038eaa803b001c00e80330d66038c06387f31ff63a8c4e383d3036a048c81f41b580fe07b2091c5870ab6143200ec0070066007421085451d46271c81f89b10b0e156c10e8e5f0a1a12a41e2401d800e229c2108033003902063fe88270e2a183a00ed04f20ce0c92003c01d000e108401983d6803b00cc003801d0842114421e82150416086c72e82d9072605341558f5910860e241b583650e0e1acc010904f0266020473b806f048e2692040c3550cfe0b94283830f0102208c3c981c307de10c436f87cc81031d0424f87911c421f2200ec01d0abe210a00ec42100060b943758e77106e02fc0378e6f0c91001e01982cf000e00cc16c82150416086c1c983890585001e22880330ade157c0918391072a0d9c1cc83611ce2026449b85450cd6007400d859d0006109c5048347010200bc3c9841f1fae39fc0da8109009a076418480068247157c81f410f84b61a92043c5450ac21c6c3fd400784a618343488681008200ec003899d0bea3012019c43d1f5e288c019810f218a3e1c258904f0842036c039808f027a020c04382d905563aac26c8823024616341788549215a19ac72e854d093e240c7b08845060d048e1de868f0b52286c4248a1e821f3ebc0878ea3024e1f4c26e80c1084e048c228812701e2008c2b6902b1cde0c144c484c92149048e161870e821f0b645118faf071627443eb83ad076e11d40ed82c3043e1d2c11e836706da02cc35b824f0c7a043c3dd81fb0bde134449081230a7a1f0c176893d12d507ee3048191101d043e08b8d810ef62f34668810f03f50e2e5118545071642740fe87fb1f3a3aaa272c4e5108220c46b140339d763e1c25880db0cbe01c409e801d036a00ca51bcfaf0e95288e51187d914633ebc51880bf0e9528c65118eba945f01b40388fa49447036c3594a1d84b6007a50cc0cd0fa528564e182ce86433e3c1bf80a701fd0ab6156832089bf031c847426784ce137c04c4a0995862c2c09f8af48a431c9c00d8a08855b0df429082ac941f006c39380809413428c04c49ff994a052c6b649d392423e5c2f44287850e36ba4e8cd651a5205045ed49cf9cf235921c9c921205a0e4a08acd4517e60514655404f809e04520a6cc971abe05346e7422b8ffa37146d3822b18a5271621083d6936314a479449a98abe29b42c249a7992a36fc13c8d9292833ebc167493d861a0c4c6f844c7898e4362484c14f029a2e7a307c90912810d460658350880f3ebc2ff42bb857611c4370860f080e14242d5893c81030224040499f83aa076c0e78d8c8dc704a4757464b83b6192a307c6e30dc218d4284860f127b3bfc49e881d1d36246a421c20b043614c208ac1fd022a08720a3cd09028e3222016c02b005a3212305c60b098e01a2325c1cf1921045e08b8d7d062635ca08bc317062235d208accf5099a08fa068c0d1022e0452272c11b10850ab632582bb09ca0e0450682ad127504566b181150232322a2fac5f5188d263e18b83871de6263a27cc1dd20b101de27c8076933b010401d8c5693230c5c1d7498f862e10124c4c3b91311263664e8d29028a2f6a4c4c1270e1125ce0938e6492e302040f6442f886210bc4ce496f9c1638346558bf3084205146a2496b828235124afc5bf0b560722484c9091235255e0e68ef892970f5c7c387d68287050c6f5493f97ca37ac0a88ca68dbf1b7c532493d9e02207249ac5ab0bc524ce4a5819f12f92426484819f1279018e13780629073153c0c045478b4617f20d4c1a90a8d1f162b0825f1fdd1ed60db837e8cc316ac37b8de4828735bc0a1814d029e34e46538be5096a1f12223c2670abe151433084471ebe425215ac56104b240fa13fc2b504fe1afa23acf211abd0bbe17784748f2f389441c4447888e198651d8fc28c8319843208bc7027e2ec22f7c5ef0f2e05043da492f8e6a39dc21440ab807602aa402cebb20311d062c687411f551dd63ba8dc48f4b1e7c3d247ad8f5a20143da485d8866286a3f6c7ed209520ee41d885d1ad924b646c8d0902fa32ca495c1d103b6369a494c26521291db64948c888c170c8c7ed860a82c7058c3b6492997fe05cc63e475b8eb634346b4816f1995237e49488df19da05b462e48df82de05cc60b488980060b941ae457d8afa2222327c64f1a251c6e38d81fd18cd15f62be88de911315f46c2485b911230da27bc85b125635a21f1c3e31b110c5618a84f71e9d24ae42d8d0d02e630f2494cc2b1a6205e465d483b90ba20ea492cc611a6a05b46784325877e0c944d2466386e2198c1b9491f9bce118c6f543298652182a485c0b5015e2e92112c225039e1f0a463c90b02ba231a485cd3502ce30b242ec85d1215245612f90229217) (ReplayFast.packedGroup 6 0x149c4f640158a5e149c00a8c4904390056002852b092a149c24b85850a0e28e2002c321000a052400a80430d920c8200ac015000a272485a8005002a033c03d832b053501ee002812d002a033c1658f46802b01f400285a10b3a0054073807d018600542d0852b0a4e16742fd858514ea01ea061c07d000a16842ce80150186039e0f785fa818701f40028481002a04bc2d0852b0a4e16742fd858514ea067200ac00505ae17dc29585270afe005400182e5092a28cc4678c490f1501f62ce85a10bfa023c03e85a10b3a17e4002849d00de423a03ec00508ee00142d0859d0bf212743e5852b06e101ee002812f033a0014008c47b0845001600182e500220014061821106b9001600885a10b3a01f403d840d0bee030c19984970932064c7ce830116f22c74001802f000a20f408c8b628187004403d84950932167420b842680fb17ec0df84b5084d004603d83ad0b4216740d680c300fa16842ce81ad0bf601ec06180e70a0a1034195852b0b4a149c087841900220c52087c1ad0b4216742fd807b0186039c282840d065614ac29384210832004451a813481cf16842ce85fb00f6125424b8e8903d60a62061c1ad0b4216742fd807b065e043c07381f300f616842ce84210832030c15d41f380f606b414c810f8a5612542938497041a07ac2c28e8881cf00540d6807b053e125c24c840d0326043c0018b1d170a2ccc56a8b0516c6075c0f980e685772c745cc8169156d0a7e0d68299802a177c2d085a50b3a1d5456a8b63205a0a620e6c52f0a4e08720d9c52b0b3a1bbc1089094835b125c24c807b081a064c2fb82bb002a000c17284951db2294c3c588cc80f701ec85a410f853e06cc4bc407b811204a42588427011201ec0878c490b4214bc293859d0bf201e410e410f9f8e006c393407b811212d47cb800305ca149c1878359021e022462481cd002a12547d7886f114a23043ab804d05c22c9c0d6807a8577000c17285a1092a16740f48766839b42d40e685a1092a149c24b859d0bf2319403c8f2f11e507362ce85a1039a17f203dc003005e184c7338f0916262bbc03d8a88839b0bb408784591892177c001802f092e126c7d7804d05c23e3c15d81cd162a2c1c4ab8b08839b00542ef8003005e065c733867b0dae3c5459681cd16810c061828b2103aa2c8a170c9d505c10a7e020803b1559043e001831106262dea00ac10f002a0c840a4c3070fed043e00a82d50a56149c2c2801506420c1c2d08495092e16744e382d31d1217ea00ac321002a3e1c00a8321075a1f0203ec0790bf500560df807d021e1e3c00a852b092e1264190840d03260cac1bc80430fba03142d085270b3a0a6c3fd8f9d0bf5043e14f807d86420c1c00a832b18d61064223401586420524190840d002a0c0419040158642103408785a10b3a00542fd832100fa10840df407d8d923dc403e4015864200542068300802b0c8400a8149864a0eb40a484a10d910c961908fb100e900560878321037e106421c8321065e168429585270b3a3f0c05f80150b0a29d473b809900363f5c09a43218b4216742fe8089096a42d4624852f0a4e0c3c168821c861f109c04485a10b3a17e42958527141e04a419090e514ea0c3a190c34f01963f0c165430f9d760262183c415086a023a182cb2116910bb600182e50c050b8658a811115b10aee01f803d15b9043e087829f88421e3a0a4c29f15122c5c0a48aee8247076c3a940618a56149c091405f80c2017c28c42ad963a2b540a58211153d0a7e3fa8b01029e2a1a0dac42103690a1e69c8d6f02822f92141c55f06ce08d42c242819bce11a46f4426785020a0c143425385720acc4c241fb8a5a14a4412412387be048a0f8c01b020d07b649586c683b3031c1da870e838722640b3815d186106d654f8b1d02822c120a1cea51a49048e2c186e4821f39f447b409381261e0c0b381790fe21e32049c56b12121fba040c64f1a8901fe6d887b919e501d61d68426800f001c132807505aa084412a82130102024c03f89d305c101fe003807505aa01fc7d782c701fd024e003807505aa01fc1638faf06ce03fa040c3ad129501fe00380750fd60b541638faf07a901d600382d5000e084400ec9c5059d001e003808109be007425a8ebb0a41007622a800700ea01fc04082c50416086c091843b021e024c352879b03e214647ac801c8247020410d80070286048a03ac07300ea0a7a0a1ce7b1c3d043e6b78ca7027e34e2049c0cb069e1e9c1b2808912e1021e113813f0de101fe22a84210102001c03f82c502860df435280871046096c32e408788423e2c228865d077d01fe040807f04cd02060038087025226ac0408007010e12d4393801b00423ebc1628ee521460c82043c007142a001c4e189c48103001c4e180870102001c16782c501261b8c2f786a503f635ba049c081000e021c75d8656810f001c4e180070a8a021c3718e1e810f0b3c040c00705a6001c25a89c4800f115400340338b0e3c942c2401d8a1e14441ba84c10cd5001e019800701020b2400e80c7076a01f4387401d81023aec00389c701020b24019801d0f1226340438a2b01263a8c21e810f085625bc0da85110a9216ec1e18e8f0ff60ab20dac7ad0c1217845fc8d4b028a32c2087cea3201e2692049cea31d861fcc1ef80c10e1d021e75188048103)) (q (ReplayFast.packedGroup 6 0x1cd4476433b81fa0c1a0f2ce2b0ba6007c337400986160cec0f28008869f06ec82a4349886a12321a3ce43068d08e62e98238868f275c4ac88a31426285c3ac87251c7e23f44c9410388860adc08183270e4a1cdc71443459dd619a428a433f9d8e386a19cc5d702910cbe842832284673b5438e86f90d261bcc2d78293060e0f2c386416d8df2164431c816d04650c9626889288647093443288530d86218c4ee8850863b197c3c087e0849b027c429867110a20c7442c8857088203f41268a35218634043108654849b0c7442c885701ee093443043218b72142a18ec44b10a61d0c43288510586067c430831d10be106c01782eb886a0baa18ec85310ca0fcc42b8445056e218c361840286331ce435a40278402009a18ac5ab1eed0c461f18d4883270ddc1b9856503250c3e6f08d6502ca33a2152ce3f05490c266f68d6f02ca33ca03cc40b0631005641d807900290c1e2e28db685eb0bd42e64283a09e10a204ec0df044206ec04e410f8d0e043a001c00305050c1600183508603000c82f41fb800607ea17ec00310850bb6001897285cb000c38442e180061e9216ec00311f50b2e00183488577000c75542ad8006406a095c00302550a9e001879e853f000c823423b800608ea104c00304110a66001906e81c3000c0704235800608d2134c0032199097e0018e9883e7000c2cc41ef80063d5a0f5c0030711074e0019038839b000c73241c380063f8a0dfc0031d3906d60018f588367000c72a41ad800615e20abc0031eb5021600180848293000c3f44135800614c2096c0030b4d043e29b90ae81cf108468940e58aa20012065c5510aaa29ba024c0bf009101ee30d8d5d1bb201ea064c4bf07a9012602480fe813326640cf89de811f000c094870881171e5482440898c2a1fe203ec1dd0f85005641d8015125a1dcc65b407b8b92248a03cc16b12590186030807902ee05ac0bf8c1c80f301844638d0f02e63102030c06100f20ea4684407982be05a46124061918e35b202fc9ff17c5015e33c88a0809b167c2a34049820a414c0834047800617cc07040398556070a017c41b083900560af88d8801700ec0054005856e13b2001c015000a000c097807b09b90016876802f00f201ec0028495092e2e7446b85e908621b7a017c07b002a000c08787f2801f201c2c64003801e001424b807b00fa011c024805f00062c5c538881b063a20fa001c07d000a125424b8003005e1d7c3b484d50ec500be03e800500f6001c030400380fa0114026800500be0124023800f00060b945758b77021a00bc199835d00ae0d12017c07d000a01ec007808f0f620f1c0178061087a017c02d80170006026454e80cb067e1d3a017c00500be01241848045009a011c01c800f000600bc5738b4316e62e4408681d305ba12e417e861080fb003c00182e500fa0d74045800f037d01f6007807b00f201f40df80050006022c0648a89067e030c04440c9801e01ec03c807d037e022c00180c908b6032c044833f153d032e002814f000e2a6a064c07b001e001409680c3800e108a045c00f157d01f60028015001e06fc03d807d1c6218ea03ec01500f201ec0458b1b00fa0052045c00f000601f423c8b810672119c452407d811607ac00290eb039a001424b849500fa141a045c00521ad02262cb8005115901f6007842700060b94328852b1cee0324087902680f7003c7204079801e2e4a00ac08f001f003c02e801500b6022c03c4015801e10d400a806080f3003c341800500be01240238045092e2e345768a530dba2de2030c00500be012402380450b42125424b89cb0f621e8440888091016203426a8fcd14e10056030800f002e00547e381b480c3003c2158005092a125c3b887690ebe1d8c03085ab012e170426a83f50ded0186341800500be01240228495092e1d443b4875f0ec613542094015886a0014007805f000e01f2007c01505aa00541688079001e018421a80051f42032c2c64079802a0184002852b00f2439c1918370801f0eb40074015801e10d4044812709ba003c03d83ad0029022609a800f00c210d4002852b0a4e160458e83ad17322e745c6845f0bd101ee00780610c8610a2007c07b05aa018421a8089000a168429585270c4a16040078b99173a110c2f4408980f610d400280c3138e39fa03dc0e5086a018403d80890b4214ac31282c701ce097c52e814881972e6458e845f171901ee21a806101ca032c132807a8113001487580888293003c4178b6516ce110c096c0051151032e065812c821f001459240e5826a10d4030810f036629740724135800a10d4030810f1cfe07ac03681cd025b0184497410f8a56149c2c2807b800a207c5cc8b8508c22c72030c06105aa018421a8005000e043c03d82d1075a0834002800305ca12547d0878b11a101ee210810f00f6018410885a101ce09a40448401024a0d9c226407b886a0014003807b021f125c24a8061000a09942834061886a01840878005000e14ac29380e50b0a3e7473f852f0a4e08741a78a2e821f00140038495092e141c072406180c210d4002800701cb001429585270b023eda030c00501120cbc28c81eb0b4a10d43c98497092a141c0308f9908420394295852f0a4e126c10e8157054d039e00282ad1f6d030e002852b092a149c24b85850a0d01f6002807b8a56) (ReplayFast.packedGroup 6 0x232400780131189080e4ee8882806f17540a4400f83a60c8c00788cb006e43044614037912a003c46588830aba00dc75488b2806f09cc157855d01fa0c942c8400f912a003c2ef82b7119200dc45984450b92186c39b832710dd00de2c685d70b7210247158037052a0a7426888c304d21bea0d4c3eb01c20fc200bc55d0c0a01742a28929035216ac00b888304e60abc11988c10a76133c2159093040607dc19142338532170c26884f310de230c0e98233045a0c8a14cc491092642a446040178b56170c2ae892909a20fe433085e3085a1c5c71186351e7a3cfc28b8ed110fe005c44241a9849a06a42c6424d8b6604920d4c24d1e7e1c4c0d488d0849b222c3928e3f1e5a074c12641a9802e22b202ec893023622fc45e82ef11720bfc02e88b3117622042ae892909a221b428f82930e2e18d434a8a411e7e0eec1a381a911690176449811b117e392419181f7117a0bbc45c805d116a14ec2d88f3b0556174c17f88b3110209cc2ae9093085a0d1c2a18ebb0b720a6217fc11b089622fa177c8bd05de22ec08d88bf05fe09341608455099e3c7c21588b70f6a0e7a17fc11b117e115417f822f116d0bfe08d88bf08aa0bbc45d889309b622047658f0c85df22f429b811b11260bbc191886d006a2202177ce49117d046e4368893117a121444040b9885a257c1c085390aa21b84381846b08e215dc2ba831b023602e40ee8dbc84b309640fe9074837304cc0c5815b0f6605746318a3506ce03e2011cf8d146a041c08283c1077e008c039899a829b053448781b91c8624441fc88eb064611040c886af1235053648d814d1c7624320a6ce43122206e40a68917085a0e042a7851a829b14040a68fff123905360dc85bf0b560bbc39c87370d0a18d4520890d087224c40a642ef9ed606042218ec68373390c48c891b01ee247448882ff122e0bbc23e87370c6a06e217fc9191222157c48d80f7123a110c47c86b50e6e18d417d891304c241fc48642fb84ca3fba177c0f70a390536489814d012d06e60dc8322821b09c4086423d8f2e08f20a3c6591d82051a051c56d01450b3615b847c8477031411d42a5864e1a6a14dc69d0ce50a362ea85fa85032924443423d8ab2280a107c42b126102ee2dc8e2b011e0bfa00bc0170175009e00b802680ef005c03b41cb802e0bba017c017005d04f600b900080bb005c239405b802e18aa022c0171af1010e00b829a803333f4668846919f1005e02e805b0396067400c80170086011409e41ed86ca0c1209ec13d0e95072e2248e43039507a60b28c3883c310fc30a90d1067d077e29a89f08397017402d8043008a067423f41bb8b9e13fa0d1c5d709450686071813c82bf35bc69c815f1bd905462ab8150832f152c09a41518b9e06f4146414d88620c8a092c97d1c8621dc09288f50b1a254c0038729046225fa092c1250c1214dc2c6895310ee262c1528724824b04944bf858d12a608c443b412592a61574754894912c2053447a8ecf02490536394800710ed04964a982af04e60a5c354869d0caa0fec2ec897480db1aac39d85928067030406683990abe01b4037803306060bea089cd350592343a086c1390c2d01e6044807881f70dbc18040f9850235ba07acd6f0f5234e206bc0c10fa503566ac8c4d02b6347205dc4730e4102c639381e900420fa200dc59b0779003618b811d0c31000600d8d5f01ae338c0008d2302de044a000c01b1abe035c67180011ba205f408940018036357c06b8ce3029a372400084211b9e00346298043018206d41b38bd71b961ebc862830b067a325c08581510176191410784631b8e072c6e6812f1fe1003600d8d5f01ae04946714001829a372400d8d5f01ae338c721800d01ea035407c80fb192e1f643e980b117ae02a40608dcb18a60c2c7fa817900021a5c16681ed0ca6370c2ca810d0d19053600d8d5f01ae338c1b68c53024b05e4089c2c91b89043610f81e081d3103451a40d78242390c0ce82c91b8a405469180c102e6314a069c86f088621ea05dc33d02a20e1c82d80e880830ff4096401b8316006c67186070eba05946e880bb036a2f5c0a780408177062c00d875d19c605946e883671b9602ec092810d01ae373c38c80d3032e2f5c33e833d0d3d035e00d8ce30316181c0b284211ba1034e00d818b036a1d7205dc30b06da372200dc01b1ba205a40af8c5304ba348a00dc18b00363ebc0a684210f31006e0898dcd01ae348c00d8465008310846e7401b8226373406983c707ca37247d78c97005602ec1868041021a006c1d740bb817602b46e5836718a5006e06983e7003606846e181ed03be1a346e98e69034604b20d0c01b0375035e08980d307ca37241f383c70036056c0ae8c531b8a06ec0d083551b9a0c3402080d7032a0e7206bcdcd061a035c36a41a19b86072c0f681df0d1a06840e2823d1ba6130c3df40d3820e006e0898dcd0316006c06980d901be1e64691815b02ba314c6e2812506ce0db46e58dc908d201041ae8f71020a325c6e6806b014e08f40f686ba86bb373418b80d9192e034c1e386d482270404089412581760d9c6e54113824a37440af82211a450436086811319c60d567d78c9685af0b5c1cd83550bd610441acc41b002e006409e890686ab10542b885b90d9e023c7bd42d7a1420e6c21b84150c020b5c2464351894e)))) (q (q (ReplayFast.packedGroup 6 0x24040948986827b043c22a89c0825326fc11190731289043e09489ad128a26fc22185510a6e16cc7bc82df0b8e043c4d14129928a04a439b8635201626fa094c3a707e6268a092ce431359044621f83f908ad043e7b589b880af20cc02b40f5847e08ac1914039807203d2085c2d50001041e2928242820b13843f2860881c3200c3ee806f0ef9022e82486ff17f60594045404585aa0cc2021c26505b100a60148ce4805f0d641a483a30742010a00dc359005e105421582d7091a0e8c1d0801b0b7215047a18fd5008a3b9a00dc5b9078204a40e687270faa006a017c1d301c2144c161802e81c30d6417540d3974a2ee40b08bc6817b02f405a8bf081730b8c18e40b788ce4042055c2b104e6172c1a24023804621e42d58e43001e02dc43a80b91c6221b405587390e6e1a1431a82a91482134475b886a815702ac43d8e43001e02e4718886d087e038205cc0ab10f6390c0078879017221b421f87490e8a008c2df80b707f210ac2d5894708d611bc06980e18d6a219a069c5ab0e721cdc34286351482054a05ccf6b10e6390c0078879004602ac43d843910d62904392850901a502de721800f004621e42d580ab10f616fc05b8e311ed610ac43981c92122292426d872d08ba043a05bce43001e008c43c85ab0bbe02ac43d886d07f210fc0d5827d085a21c4390886a804721e4055887b01c238c443685c9088a008c43a83a70e761ce439b873d0a121b14343869d0c6a18dc721800f016e21ac1c0842d0e2611ac2c783f7017102de070802310ea390c00780ab10f638c443685370aa202dc16f40239c8641fc00780e11c6221b4435842d10ce008c86a40e1824a02ac43d842b10f203842af8435001e10e4435853f01fe21b42e4843f04ca3fbc43388710b6225b207fc5b908a2175c7178339081a101c2ff80a1037e13f41a740e19c8621e443a80ab10f610ac007843910d60e04070873b0e721cdc39e85090d8a1a1c34e86350c6e213c389858b0b1e110c05c831b08d502e6055887b109e154485881dd07021d143a48443017211c41c1878510ce0af46da40e1801e02ac43d90d110da3dac43980d381a63b1a06ac61d034102ae43390c1065e21cc06a887501ee0ae409284db015621a206ac09f10da3d04433812501fa390c00783f908aa425c2208d010c5e383205bc5b10b5621c409280b18396106432f40858abe0212055c27303ee155c0de822d02da3c32004c0b7001102a61b78234810f16bc13d407f8b5a1c0203ac55d125100fe01f822480e3099c03f406186d208ea02ac1a5098d012624184dc8063329463b817b180500a66ea817b18a9005609f8015009200a42eb82ec805304fc00a8049010e00c403a87d30182033c27d88df062e32dc0888c250fb22efc50c8d1d0152177c0148d2d05da17547298d19044e073c055402986162efc014803d022212941e886d3200e13e44c786b903aa34dc199864d05f2345416d8f9a8093021c0188cb7002a3a8c4e3813f0bbe31fc02481b509be04f40708d2511be01540308d2d094a0f4436d89a10d460a143538d191a2a13341044061818e06d4070836b05c101260438031196e31fc085802b007a005409f85df177e0b4c16a8d251a3a076c05a804901821fcc698860100c234b40388d19050a39b418b83631a5d01c6259836d0bfd0186085802b007a0c345b540498e1e00c609f8145002b021c09f85df001e34240c7818d002a3ebc63f8641028e00ac0da8c2500c200ec02a810100923dc4082810709ee0d4c038806b004234ac17082110626132c68e864b1df100560078d09031a063c2ef801501fe32dc0da8bbf0c8200a40a78d330062050c06a80b106ce0eb40b183170eb503560ed81d70efe083468a40b1807a39b407e9007075a1d6a018ccb7007a177c1dc8129075a0edc0ad875b05ba34ac0588d3706263c5468a80310db1021e06a800f010e19047d78d6f02b205045dc415b8b460b9206ac087027e03540a2c1210b7209a206ac5df001e1c3c06087d3033a423c3f9815b021220641b3877901aa00f40a28bb117b22f7c015831705aa2f4c0ed80bd02ba1f7a0a2c03d0052051405b8ca119320b5418b8c9504c6076c0aec0fd200d035663b81451771021e0078139010e06d40ec4087836a0574007806101fe01547b88105020e012403880210422085415380d5099608fc0a6894f010e123a0aecfaf0fb203fa09fc00f000e003c09f815d02ce01844e38ea30242016c40c8d3902ea300c0a28ba482cf04fc00781b5046e19020aec0e1036a1e220adc17118ee05140da8bb8827f3ebc00a87d30182038649280e102ea05c460940e1984a05ec65b4055878e003c10180ff07be0f9427b8233000e177c09f805502ba06340b38bfd184e0c3420286db0d4616e40708215052a1a9c60f40558eda177c07f83df09ee0f941f383c70b72015436d86a303520a5435382151a0a05cc619413f840635bc0078299027e056c6014299801e06340c78203000e177c11980ff07be13dc1f283c718fe3094696802b00760c3480385b901c2085469281d71a290a5642d815d02ce308a119c203059e003a101c2030b721c3c09082688407001c007c895001e08cc191400f90de232400788c50406402c3968ed5058239241bf858d036e12f477288c28407232443785b3112a080c465423390de) (q (ReplayFast.packedGroup 6 0x1b2c0998ebb003e01ec446802300fe0c8c365805311c23dd439e86750e761a1c39c8551115e1a744468e4302660c8c00f8273002e0f1c007842921620b0c0dc80dc80ff01ec446801f00a623847ba873d0cea1ce434e873b0d0e154415882730ede1dac2e4821f04aa07f42b6844501fa249c14581b7036607ac1488107115e152404d80bf11a6061c0c4818b026610a43188367001e02cc42790b109ce01f2029c07b00fe1514132863300a6025e0fe81ea810f007c13f802280ff005c409807b9066007c2228075821e008a01ac12511c9005e00f8017006a01d4724832300460acc76f888c80eb01d4225800e80eb00d44468035002e01d4160888b07f211542678f1f08560a0203ac017003e0c8c0098022806b0384160844b001e110407e801f055e0f1c22a8a01212d005e00b88e103a6038200bc0350646074c0128035064639241e3801f055e03f400b86090252008a00bc44b1c92005c00f4035843e0382017c02f006a074c029cf4111d222342e583230046003c00f844304fd00d67a0801f006a01740e98323105e008c1a5842b017500d67a0807500f6235429d888f003e00d4191853b00463db43768052806b00d4011407b9e82223c132801f0b6e1f1427e8563064617ec46e828f071d01d67a0802f001e007c21f807b010e1cdc711863500fe01d43e28323105e1afc01140878b920adc30d407f8a763db4011407b890a008a017c415005e1b3a029c097207a4272028c3c701fa12ea00fc13b00a6228400f889b00a23d0444e405180a62284093805108820fe42e1801f1136014c450889f0a7e2904216872f062a18dc2688455085211ac1bd884b0b0d0146029811b1141007e02988a100a2115400f805d0bb638bc0968143081e09da00fc0531142115403d889d078e007a03dc05301ee2282029c07b113a227c043889114821c94284844300a601ee043807b00fe03fc02e407f80f6157c08887250a1201fc30a843f00ae186a088c89f010e224403d826105f6225a043d07f00f501fe03d80510b7a17242e3805d03021034125407b913601ec03f889c80f7021c03d801a810f227c0888381085a20e203fc07f112e154444f853700a202c4448808700ba10342eb85f910d213442d9812a810f227c216834080ff227c2d8807f03023dac2b285d500ba021c0d5842d112101fe44f807f09a6006c0f783230cce21f203dc5bf113e16ac03d87390e6e1a1431a8f3f1bca083c44b407b80f6226c09b908080f7177c0f984390e6a38c421e882d00f504ee721800e82570904389411b813e0172088c1111ed6046a088ce43001e10b4088412781d6006a092ca05113d043e19387370b263b34714408d8e4a38fc39686c502763b44046834281bb0ae407e844121ba3b1206ac14f04222f92066c2c7000103262218e1c816f032401c40ad886a0f5a00fc01f07f2110470640978ac215140fe82b5060a0962043cebb0292065c10081a080ff134c12b870504c1006e4c1800b93c603344f2808713b616c40058e4313b2154429d801b03023dac16f83468037278c06689e50b96021c4ed85b10016390c4ec85510ade12dc269801b068e07840d5873b08561a1c21381df026602da00dc3c71c6210ac04b87ab0e5a0b9c4cb400b8036278406a821f0016390c4ec400b819a279415e89e3010e276c29d85b10b961f6c7f484430e721cf44158ee10d0a19d42158e31084e0d1c09983f9055203f426b807f09d213ac0c483d9015a085c00540d5819a279415e89e3010e276c29d85b10b9607e40a6401b93be03344f2801b1fd21ad44ec843d072e0d64244401b810e276c4f187370c6a025c00d812713b1021e04389e101aa277c2af82fa81ab0374721808713c2043c1a381a301aa38ba087c9d9030203344f2856f0916078439c869d215a0fec0a640dd810e27842b290ad09e9021e06689e513c616ac2e5808713be14dc2a880dd019a04944f24087810e196c4ec40878a9225342dd80870e7203347f489e4819f16ec04340cd819e0332076c22f021d033e07b89e1019e0d1c1fc844108b211544c180fd0852224425f819119f60a24076412788622242067c0cf01ee2782067cfff13be404c21584530bb6278c2d590910e5a3b544c186c1029a420c28d40cd88962762037c1b5128101060b6806f024e01040cd841e808304ac0b685eb0b460ecc0208415075a0ec406680cf0ba6031c0c584270266161c1ab868f068e05c40bd87a319fe03f4012417b82f626548088a2082f710c42179011144d05c62c388ab108e21fa0b6c7d300231204008416782f607a20b1cfaf0f19057e0af831102d605dc689416187ba04aa05cc439017105760ae8a5f0882290a0aec443088a28b20adce9f187105664b4844512b9038632a84550bb203820a9c6ad01fa110409c81910305051e2f881c2816310e4058414584e20adc15140878d0a191c28f84ad010d050e0df84288283281c53e407180e2009209fc13f109a362209fc17d02d6334209ed085029904a6193869b060d036621a81ac808303640204125857a0adc4c1410f8e52038604f8569212e0a0c0708377063e0e3203ac9bf024a01d44e088850462261a03ac13d137e049408789bb1e8226f42e183f9217e01d41bd84d1126a1c7c31b89bf025211aa09ec441024904a62188884821f043c4e0813d0e52) (ReplayFast.packedGroup 6 0x1a62b78068819341fc00240c784be001205fc1d3000902ee8208004816f405c00240ab8ade3c42054c8f10009028e3a68004813b15bc287409b8ac2001204cc55f0009025e2ae8004812b1514002408f8a820012046c56f074902262b78510810f161c002407b8b560932028c5eb028d002e2f9800a808305f40b34025813a12fa005c5ed011d0016020800b1c86001403d86090b56023401289f304e60abc84c80168083021c21c84cf004a02340438ebb097e01ec05c87350872390c30480970d4a0fe407e805119fe33f416182c70f2635ec020821f0002340c66881dd032a119c1288cf90d220d9c30f863b06c204c463d8cf70cca3162043ce43011a005c0448005001601ec30485ab010e148c39786370e4a38fc01288fd12ca25dc4f540879c86023400b80890016001403d86090b56009483b89f28017001404c853f011a0d1c7218087004a02540054099800a02e429d807b0c1200940758a67033e27f204bc07b0c12023401289eb033e28fa04ac2af012901ee07b8e4300f5014607e844100a233cc6f68d6f097e06e469c407b811a0094002807b12ca28344f986b50e6e18d400b875912a101ee01286a5011a01ec51f8a59012b005c0a988fc80f71a94046800500f628a422289e9002d01ee012808d000a01ec00b408d804a114404f8e43000a1cd47b58e1b0d4a0234304868b0b56203c04b8a0d04e6025204bc0050b560bdc04c4095800a2894506853f2131023604f86a51c863dac70d8e2f0e6a175c2dc8149081a17fc04a85f904d209b4079825d05e6134426c815120ae1af449d4089800a10c442e4087800a14ec48180b9148d01b615b810e800b3da403680050886027c53e406d800a1144043893900da29f40028f6b019638c42158e2f026623840128e43057a391452b873d032219d40c2809b20ae0dec0644087800a38bc099806d14fa3dac53785c71aee238439e86750e763b5415f80cb1c6210ac0128e430376295c1798191030a026c1b9837b1c3901b604f8005939a28f40028a7d1c86295c2208e4314ae282c07b80870c11001651e897b00da032c505800511c101b651e897b00da24e447084450ba235dc39b8e23057a40cc505406d80da175451e897b0b7209bc15e844501fa17442b3808d095e0bcc044828b051e025c770885507b1025e222831881131114044408d92f609bc15e8445036e3b14044c69d063101b615e8a3d088a18244bd833b0d3a1ce40364087804a28f41fc8141010e04e4470408784e603f42e8808707b20bcc044893903ee0ffc04d838c81130abc07e833706fe026c0db81890536249a043c441055e03f436686d11c4619dc34982970d620624493893903ea026c0db8255043101d64c0893312a901be7b8873e80b3010c7d787ce808b0d3403040439c86035a01cc5870c020412019c2d5058e0b44021804500b200cc01c806f11c623a429b802304aa41cc191406f858e0b54037842b084e084453d87ff0fd60f52037c2d5058e00cc02c8045007204e4168804300de064452f8a590a6e13bc3928e3f00e323f44db406f81ce361a01cca1113f2228421881911b0e10843db806f0071011601982c705aa011400f8255042608440448d6f1d0e0a1c05480d50842058a036c9fb1bb21822022c033008a177c00385bf087a01c2022c03300ea011415b82d1058e375c16a8d6f023201d40198043010e0644470806d04e209d413981af041a366a036c43d056e01b43438249059a154430b87370266388c3db82a10a2e15dc1bd80e901f1021e16a82c705a2010c03a82b7006610f452b89fb0e6e003c853896680eb00cc21e82b71c4204e403a407184aa021c191405984aa0b1c02c86e704d60b5405b8915014e07c43db4059858e00cc02c80070ad2189c2ed801680b30b1c772803305a20c8450e81011c9601c2022c00711c900ce01982c705aa057c25f805c806700cc16382d500b900ce214804500661cd416a8265009f088427184d90af901161688e2a80670b44163873500663ebc2c682d5017e003c132815f102e3a1c11084e302d63dac03982f480670b1c022401180820044097840d033a00cc0088041025e067406084dd009e01641f0837280b3013c00882d300820b244e3812f033a030412d84dd20ae3dac0e38070809f004416a80410592271c097819d0182103406384dd04b60fd40c5843d07be0f741ed8007001e238407a870f00b21084455816105d21f842bd8835048a0cd40e34041802e00440468455025e0674027804101460b0a020c12f00220674060804f011a115451a80c700820b5411f870f084201e449f404f8022023422a82890b7204bc0ce89c71d4613741698097009e07040e381a71d4d025e06082c32056394c259828c811b0044097819d01821374214904f0325016e7c19020809f095416c87f3025e3a8c4e3805b0c5a013a03fc5d50cdd01ee21880aa80bb04fc18440598a7e10b41024017802e0172029c0cf111d005e00b8053111e390c029801700f6238c0298017001e23a429b80fd003e0abc2e88273004616cc193900b00261a6c19189051d8a0a2c12a81331d76074400088b100b20e04046407b803e0abc07e807f00f6005c2a28043012e0b0a03fc5d1003e09cc00b805311d20a3c14582a5004501ee00f82af05920142029c02300f6223400f807f0646))) (q (q (ReplayFast.packedGroup 6 0x40048003000e002c00983d7058a09743a38065019a33445e680b5007a005c3ee8363008a039c00a821f1ae201f46c54017801a004c0018017019a00040028009000e002c3f383d71c9e006412d824701560eac33184c50285006600280070012004c33680cd0002097400682c5061e076c668803d179a02d46c480650e8e36142be83cf1321005e0028009000e00341eb8817001a004c162800104ba17fc3f380e3001600cc00380030012001400b8157002a15f400781e502b900561968014802f1ef4300832b002b0314022808c80270034198800d0002097402e400d800e0014004801c8017001c00480ad0009001e721800100161084258806b00e607ec7c38003000a001c0ff800d05960232006c001001600140038f87084207fc01984b100e607ec004904f06b60bc42a4821d1f360d7a005c00101b61f9c7d7847e8007000c07f8001012a037c15686e905b2025c04d82c2800703fc04a80090002001400584b5058a02fc00680930842022c009814b01a6000c37a40138026000c410401382b6017a006c0830146029a005c0ff05b2002c23f800900020254002842107ae07ec063400b812a018404c80ba801300040f181b50416086c004847f026a188c0f582c2801300040da81e307a9000e020816b02fe303a000c429001206d40028001086a000c51b843a800300240018a310012082c10d81ed0012086c10580c7087a001400385df0012084410a80030f3606d417e86990e96011c02882d901a2188c00089cf00961e7400581db070a0644647802d1aa2177430c400b800a004c0078967021a297a004c00500060b3c7d780030e96000c7d78009087a1f3a004c003000a002402c88008013000c00287d70006001400589410011002e21a8033000a001c00181910026003c4b38367001a0054167800b03ca38ac52f80e51459005608080fd06fa0b0c00a400d8bde021a004c435000a000c0049069002500260018005059e10d40198005000e10ac00183ad06ce02040598019007a05bc07c82c509ca18fc3008009001a008407785b9039a0edc28585d5022e0b0c0aa8f95043e048c3e18000801b1804078806b0cde029c2ea80fd215a032a004c5b90a160294161400380060024164800d186205dc631400d82ea05fc69c40038012005c00182d30316007c6938c2d00760b5400881131a3e350c0bc822903b602bc65e824f1f5e048431e8c81009200ac0068d3e803f002400182c91bda05cc63740098012006e0608095017e0212004c00505a6005c0608091001206d430080030592042c02188150f12263408a817702fa04746418bc3198200ac05a8121009201dc5158317007e346c0f38733038900260da82c90182000c0028009033a035c09088150b6a1e22004c10b05aa0b2400b80c10122000c00282d308b2120c0cc8043017a20543c4898d145604543d68177023a0c5c6418bc3005600fc68d80e9065234f469d83cd0011005e21280038c62005c0028007138e0b5416982c9002208e400d8095016e01e40e380990192028c00180c701760a7c0ce87d3076a081c1b0904b0fda242c08488df0ec21a844cf814d0f8604e41868d2c803700141698007002e1144008860105923a8c4e382d50036047c2a4806f01f61c3a00dc01100fd005e00280071d46271c16980110c02013405f90ad006e047a009c9f7001f003c07b8005000e1cd42c6807b000a001c009800f013e181400b8f1f01d63d9439587251c7e23f44a189a1135e09c41e4401785560b0400b895b11de14fc2274017827209c438590990d5214cc29f8589019e2652009c00f013e00144a789e70b66004c0038735003610cc38890850e561a7400b401381ee003e002800f002616cc00f827100da0df484c853b0a7e292c05c8a20803f27e42d98023000e1cd400f801a804716cc00f801b00461cdc31a8f3f016227ba011c6b51309007e29f90371309004e4a789f512d1003e002800f013e004c4a7896902723d8c15b8f6b12c6171c2aa8e9513663bf2009c00f013e00147b187c700261c944fc85091ed606041be8e94802704e404f87c70e4a38fc47e8145136d003e00286fd002605643e387251c7e007c00789e6803f1f1c3928e3f088a01c44fc4013887a1bf40028013129e250c47e8edb0e621cd43bb895a80271bf400287c70e561a7400989e7002e087c09e4017829a03dc4c2825306761632009c7c70e4a38fc21e876511fa40cc155872311fd003e47e89a0800b004c00b804f002e114400980050046007c02980171c86003c08188e70b66015c44783270b8a0a4c09487350e2e17942f380f311620fd484f87131cb200d43954053802e014c05480051025014e002801708a6204a01ac023011e014a009ce43002e008c00f8013006a23a422985db01ee1b0447283230b5e0acc2a9907d0d561aa476a86850a06236c031888c806b003c00f802304e2005c22184511c5e00d40998407047a0c8c0f790ad0141004e011801f002614dc2d9801704e238bc09980571209004e011801f00260cba002c0170bae0012027c0971d5100be2b7804e800b00bc0024085810a0012080cf41000900962b7802481ff099400240fd856a0012001c003000903d64d4800481d73a8400240e98ade182a073c56f0d110386494800481bb0aec00240d58ade4062065c56f09e1) (ReplayFast.packedGroup 3 0x1e40148031000e01d43078279188a269a003c0050856000c16a8001026601ec11583ed029900160018011000243140028e43000d00263ba8086800f019c061400380160054009800d0006000423f8007001e03b401781ef0585001e00c8013058a0054006847f1b12002c0018001002e006400680131b12000c00582c5002a11fc0028009000e359400e84430002413c06f802707ae03b40ae8a7f04b63dac39a85cd0afa01a406c401d8002259c00b858d052626d200bc0171c56057200cc015001a001c0048005102e05a45d5814b1815005e1178024802b003400380090002001412e8015102e05943e84015800a)) (q (ReplayFast.packedGroup 2 0x1e0008003000a10e4210801105aa0b4c00380090c52002a004cea3138e02fc0d890ad04ba02242b9803902fa0022005c005000210e400380031d46271c21082d51f0601e400480f506ee159404e400780063a8c4e38001000a108416a90c505a6121c06a862901ba026400d80bf01c207d4103902100aa) (ReplayFast.packedGroup 1 0x182c9000a10d40018ea300020014210801105aa4314169904f081e10e47fd80070c0219bc7e88fe106a212ac3fd805b0439))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25201 : (runProg 6 (evenMask 217) (s25201,get4 s25201 0) p25201).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z601 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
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
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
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
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h64 h78 h79 h86 h91 h94 h96 h103 h106 h109 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u86 Z1528 86) 94) 96)
  have u90 := (R u96 (R u94 (R u86 Z1537 86) 94) 96)
  have u126 := (R u96 (R u94 (R u86 Z1541 86) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u101 := (R u117 (R u109 (R u103 Z1911 103) 109) 117)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s25201 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4505 u126 126),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z5577 u93 93),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R Z2265 u42 42),Z6888,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R Z3103 u128 128),(R (R Z7832 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4804 u78 78) u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1346,Z5954,Z1346,Z1346⟩,⟨Z2493,Z7065,Z2493,Z2493⟩,Z3491⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z5216 u91 91),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u103 Z1796 103),Z6278,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2707,(R (R Z7291 u64 64) u128 128),Z2707,Z2707⟩,Z3823⟩,⟨⟨(R u15 Z726 15),(R (R Z5417 u90 90) u126 126),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2044,Z6666,Z2044,Z2044⟩,⟨(R Z2907 u128 128),(R (R Z7478 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩,Z4230⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4665 u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1130,Z5692,Z1130,Z1130⟩,⟨(R u109 Z2325 109),Z6919,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3256⟩,⟨⟨(R Z304 u39 39),(R (R Z4825 u78 78) u93 93),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R Z1469 u30 30),Z6030,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2581,Z7140,Z2581,Z2581⟩,Z3585⟩,⟨⟨(R u68 Z577 68),Z5281,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u68 Z1853 68),Z6354,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2735 53),Z7341,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3866⟩,⟨⟨(R u65 Z840 65),(R Z5474 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2073,Z6716,Z2073,Z2073⟩,⟨(R u121 Z2936 121),(R (R Z7566 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4706,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1177,(R Z5814 u126 126),Z1177,Z1177⟩,⟨(R u15 Z2408 15),Z6943,(R u15 Z2408 15),(R u15 Z2408 15)⟩,Z3353⟩,⟨⟨(R u68 Z365 68),(R Z4883 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1588 96),Z6118,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2645,(R (R Z7187 u64 64) u128 128),Z2645,Z2645⟩,Z3651⟩,⟨⟨Z654,(R Z5312 u126 126),Z654,Z654⟩,⟨Z1946,Z6430,Z1946,Z1946⟩,⟨(R u117 Z2780 117),(R (R Z7387 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,(R Z3982 u78 78)⟩,⟨⟨(R Z964 u91 91),(R Z5498 u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u106 (R Z2185 u105 105) 106),Z6776,(R u106 (R Z2185 u105 105) 106),(R u106 (R Z2185 u105 105) 106)⟩,⟨(R u57 Z3001 57),Z7641,(R u57 Z3001 57),(R u57 Z3001 57)⟩,(R Z4350 u91 91)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4781 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u96 (R u86 Z1219 86) 96),(R Z5855 u126 126),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨Z2463,Z7006,Z2463,Z2463⟩,Z3425⟩,⟨⟨(R u65 Z427 65),(R (R Z4899 u78 78) u126 126),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1689 65),Z6206,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2674,Z7236,Z2674,Z2674⟩,Z3758⟩,⟨⟨(R u15 Z710 15),(R Z5387 u90 90),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u103 Z2008 103),Z6526,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2836 117),Z7435,(R u117 Z2836 117),(R u117 Z2836 117)⟩,(R Z4031 u78 78)⟩,⟨⟨(R u68 Z999 68),(R Z5529 u93 93),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2224,Z6852,Z2224,Z2224⟩,⟨Z3072,(R (R Z7731 u64 64) u128 128),Z3072,Z3072⟩,(R Z4394 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4596,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u86 Z1108 86),(R Z5581 u93 93),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u106 Z2269 106),Z6898,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7842 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z225 u101 101),(R (R Z4809 u78 78) u91 91),(R Z225 u101 101),(R Z225 u101 101)⟩,⟨Z1363,Z5970,Z1363,Z1363⟩,⟨(R Z2504 u128 128),Z7073,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3521⟩,⟨⟨Z546,(R (R Z5220 u91 91) u126 126),Z546,Z546⟩,⟨(R u4 Z1822 4),Z6298,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2714,Z7298,Z2714,Z2714⟩,Z3830⟩,⟨⟨(R u15 Z731 15),(R (R Z5426 u91 91) u93 93),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2053 u39 39),Z6678,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R Z2911 u128 128),(R (R Z7487 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩,Z4250⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4678,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1137,Z5798,Z1137,Z1137⟩,⟨(R (R u109 (R (R Z2347 u101 101) u105 105) 109) u125 125),Z6926,(R (R u109 (R (R Z2347 u101 101) u105 105) 109) u125 125),(R (R u109 (R (R Z2347 u101 101) u105 105) 109) u125 125)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z334,(R Z4844 u78 78),Z334,Z334⟩,⟨Z1473,Z6050,Z1473,Z1473⟩,⟨Z2601,(R (R Z7162 u64 64) u128 128),Z2601,Z2601⟩,Z3593⟩,⟨⟨(R u68 Z586 68),(R Z5296 u126 126),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u68 Z1860 68),Z6374,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2741 117),(R (R Z7352 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3875⟩,⟨⟨Z864,(R Z5478 u91 91),Z864,Z864⟩,⟨(R u106 Z2173 106),Z6728,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z2946,Z7581,Z2946,Z2946⟩,(R Z4302 u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4722 u126 126),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1182,Z5840,Z1182,Z1182⟩,⟨(R u109 (R u103 Z2429 103) 109),(R (R Z6958 u64 64) u128 128),(R u109 (R u103 Z2429 103) 109),(R u109 (R u103 Z2429 103) 109)⟩,Z3372⟩,⟨⟨(R u68 Z372 68),(R (R Z4887 u78 78) u126 126),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 (R u94 Z1635 94) 96),Z6142,(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2659,Z7196,Z2659,Z2659⟩,Z3691⟩,⟨⟨Z661,(R (R Z5324 u90 90) u91 91),Z661,Z661⟩,⟨Z1962,Z6450,Z1962,Z1962⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R Z7396 u64 64) u128 128),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,(R (R Z3987 u78 78) u90 90)⟩,⟨⟨(R Z969 u91 91),(R Z5502 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2191,Z6787,Z2191,Z2191⟩,⟨(R u57 Z3011 57),(R (R Z7672 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R Z4356 u91 91)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4785 u78 78) u90 90) u93 93),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u96 Z1226 96),(R Z5860 u126 126),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2472,(R (R Z7026 u64 64) u128 128),Z2472,Z2472⟩,Z3455⟩,⟨⟨(R Z462 u42 42),(R (R Z4903 u78 78) u126 126),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u106 Z1743 106),Z6222,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2680,(R (R Z7247 u64 64) u128 128),Z2680,Z2680⟩,Z3763⟩,⟨⟨(R u15 Z714 15),(R Z5402 u90 90),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u103 Z2013 103),(R (R Z6598 u64 64) u128 128),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7456,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩,(R Z4040 u78 78)⟩,⟨⟨(R u68 Z1010 68),(R Z5554 u93 93),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2235,(R (R Z6862 u64 64) u128 128),Z2235,Z2235⟩,⟨Z3076,(R (R Z7790 u64 64) u128 128),Z3076,Z3076⟩,(R Z4402 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4612,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u94 (R u86 Z1116 86) 94),(R (R Z5586 u93 93) u126 126),(R u94 (R u86 Z1116 86) 94),(R u94 (R u86 Z1116 86) 94)⟩,⟨Z2278,Z6904,Z2278,Z2278⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7850 u64 64) u128 128),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R Z251 u22 22),(R (R Z4814 u78 78) u93 93),(R Z251 u22 22),(R Z251 u22 22)⟩,⟨Z1397,Z5986,Z1397,Z1397⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7096,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3547⟩,⟨⟨(R u4 Z555 4),(R Z5228 u93 93),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u4 Z1831 4),Z6322,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2718,Z7305,Z2718,Z2718⟩,Z3841⟩,⟨⟨(R u15 Z762 15),(R (R Z5430 u91 91) u93 93),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u103 Z2059 103),Z6694,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u57 Z2920 57),Z7501,(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R (R Z4257 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4685 u126 126),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1154,Z5802,Z1154,Z1154⟩,⟨Z2364,(R (R Z6931 u64 64) u128 128),Z2364,Z2364⟩,Z3325⟩,⟨⟨(R u4 Z341 4),(R Z4848 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1566,Z6082,Z1566,Z1566⟩,⟨Z2609,(R (R Z7172 u64 64) u128 128),Z2609,Z2609⟩,Z3613⟩,⟨⟨(R u68 Z592 68),Z5304,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1893 u39 39) u45 45),Z6394,(R (R Z1893 u39 39) u45 45),(R (R Z1893 u39 39) u45 45)⟩,⟨(R (R u117 (R Z2752 u101 101) 117) u125 125),Z7365,(R (R u117 (R Z2752 u101 101) 117) u125 125),(R (R u117 (R Z2752 u101 101) 117) u125 125)⟩,Z3879⟩,⟨⟨(R Z887 u22 22),(R Z5490 u91 91),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u106 Z2177 106),Z6739,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2951 57),(R (R Z7604 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4310 u90 90)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4769 u78 78) u91 91),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1207 u32 32),(R Z5845 u126 126),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u109 (R u103 Z2438 103) 109),Z6980,(R u109 (R u103 Z2438 103) 109),(R u109 (R u103 Z2438 103) 109)⟩,Z3382⟩,⟨⟨(R u68 Z379 68),(R Z4891 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 (R u94 Z1643 94) 96),Z6158,(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨Z2666,(R (R Z7201 u64 64) u128 128),Z2666,Z2666⟩,Z3724⟩,⟨⟨Z670,(R (R Z5336 u90 90) u93 93),Z670,Z670⟩,⟨Z1966,Z6486,Z1966,Z1966⟩,⟨(R u53 Z2808 53),(R (R Z7410 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R Z4016 u78 78)⟩,⟨⟨(R u4 Z978 4),(R (R Z5506 u91 91) u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2198,Z6809,Z2198,Z2198⟩,⟨(R u57 Z3015 57),(R (R Z7686 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩,(R (R Z4362 u91 91) u126 126)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4793 u78 78) u90 90),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u57 Z1242 57),Z5865,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2478 u64 64),(R (R Z7036 u64 64) u128 128),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3462⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z5202 u90 90),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1761,Z6238,Z1761,Z1761⟩,⟨Z2690,Z7262,Z2690,Z2690⟩,Z3784⟩,⟨⟨(R u15 Z718 15),(R Z5407 u90 90),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u103 (R Z2024 u101 101) 103),Z6634,(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨Z2869,Z7461,Z2869,Z2869⟩,(R (R Z4044 u78 78) u126 126)⟩,⟨⟨(R u68 Z1016 68),(R Z5567 u93 93),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2239 u105 105),(R (R Z6873 u64 64) u128 128),(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨Z3092,(R (R Z7802 u64 64) u128 128),Z3092,Z3092⟩,(R (R Z4414 u93 93) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4650,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1121 86),Z5687,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u106 Z2284 106),Z6913,(R u106 Z2284 106),(R u106 Z2284 106)⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z276 u78 78),(R (R Z4821 u78 78) u93 93),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1420 u32 32),Z6014,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7119,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3570⟩,⟨⟨(R u4 Z563 4),(R Z5232 u93 93),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u4 Z1837 4),Z6338,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2726 53),Z7323,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3860⟩,⟨⟨(R u96 Z803 96),(R Z5450 u91 91),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u103 Z2066 103),(R (R Z6706 u64 64) u128 128),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u57 Z2929 57),Z7520,(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4285 u90 90)⟩⟩,⟨⟨⟨Z88,Z4697,Z88,Z88⟩,⟨Z1165,(R Z5809 u126 126),Z1165,Z1165⟩,⟨(R u109 (R u106 Z2379 106) 109),Z6937,(R u109 (R u106 Z2379 106) 109),(R u109 (R u106 Z2379 106) 109)⟩,Z3339⟩,⟨⟨(R u4 Z351 4),(R Z4872 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u15 Z1570 15),Z6102,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2623,Z7182,Z2623,Z2623⟩,Z3642⟩,⟨⟨(R u15 Z602 15),(R Z5308 u126 126),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨Z1935,Z6414,Z1935,Z1935⟩,⟨(R u53 Z2756 53),(R (R Z7369 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3883⟩,⟨⟨Z924,(R Z5494 u91 91),Z924,Z924⟩,⟨(R u106 Z2181 106),Z6755,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R Z7629 u64 64) u128 128),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩,(R Z4334 u91 91)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4777 u78 78),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u86 Z1212 86),Z5849,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2454,(R (R Z6991 u64 64) u128 128),Z2454,Z2454⟩,Z3417⟩,⟨⟨(R u65 Z415 65),(R Z4895 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u96 Z1657 96) u128 128),Z6174,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2670,Z7220,Z2670,Z2670⟩,Z3729⟩,⟨⟨(R u15 Z706 15),(R Z5354 u90 90),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1973 u101 101),Z6510,(R Z1973 u101 101),(R Z1973 u101 101)⟩,⟨(R u53 Z2821 53),Z7425,(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z4025 u78 78)⟩,⟨⟨(R u4 Z986 4),(R Z5525 u93 93),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2214,Z6830,Z2214,Z2214⟩,⟨(R u121 Z3036 121),(R (R Z7717 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩,(R Z4368 u91 91)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z4797 u78 78) u90 90) u126 126),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1302,(R Z5869 u126 126),Z1302,Z1302⟩,⟨Z2485,Z7050,Z2485,Z2485⟩,Z3470⟩,⟨⟨(R u15 Z505 15),(R (R Z5208 u91 91) u93 93),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨(R Z1787 u39 39),Z6258,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2700,(R (R Z7282 u64 64) u128 128),Z2700,Z2700⟩,Z3792⟩,⟨⟨(R u15 Z722 15),(R Z5412 u90 90),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u103 (R Z2029 u101 101) 103),(R (R Z6650 u64 64) u128 128),(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨Z2891,Z7472,Z2891,Z2891⟩,(R Z4198 u93 93)⟩,⟨⟨(R u53 Z1039 53),(R Z5571 u93 93),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2248,(R (R Z6883 u64 64) u128 128),Z2248,Z2248⟩,⟨(R Z3099 u128 128),(R (R Z7817 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩,Z4489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4506 u126 126),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u117 Z1062 117),(R Z5578 u93 93),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2266 u42 42),Z6892,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3104 u128 128),(R (R Z7836 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4806 u78 78) u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1347,Z5958,Z1347,Z1347⟩,⟨Z2495,(R (R Z7067 u64 64) u128 128),Z2495,Z2495⟩,Z3493⟩,⟨⟨(R Z543 u91 91),(R Z5217 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u103 Z1808 103),Z6286,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2709,(R (R Z7292 u64 64) u128 128),Z2709,Z2709⟩,Z3826⟩,⟨⟨(R u15 Z728 15),(R (R Z5419 u91 91) u93 93),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2046,(R (R Z6669 u64 64) u128 128),Z2046,Z2046⟩,⟨Z2908,Z7480,Z2908,Z2908⟩,Z4234⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4666 u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1131,Z5702,Z1131,Z1131⟩,⟨(R (R u109 (R (R Z2342 u101 101) u105 105) 109) u125 125),Z6921,(R (R u109 (R (R Z2342 u101 101) u105 105) 109) u125 125),(R (R u109 (R (R Z2342 u101 101) u105 105) 109) u125 125)⟩,Z3257⟩,⟨⟨(R u103 Z317 103),(R Z4840 u78 78),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R Z1470 u30 30),Z6034,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2582,Z7141,Z2582,Z2582⟩,Z3586⟩,⟨⟨(R u68 Z580 68),Z5282,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u68 Z1854 68),Z6358,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2736 53),(R (R Z7342 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3868⟩,⟨⟨(R u65 Z845 65),(R Z5475 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2076,Z6718,Z2076,Z2076⟩,⟨(R u121 Z2938 121),Z7567,(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4294 u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4713 u126 126),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1178,(R Z5816 u126 126),Z1178,Z1178⟩,⟨(R u15 Z2411 15),(R (R Z6945 u64 64) u128 128),(R u15 Z2411 15),(R u15 Z2411 15)⟩,Z3355⟩,⟨⟨(R u68 Z366 68),(R Z4884 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R (R Z1605 u79 79) u91 91) u93 93),Z6122,(R (R (R Z1605 u79 79) u91 91) u93 93),(R (R (R Z1605 u79 79) u91 91) u93 93)⟩,⟨Z2646,Z7189,Z2646,Z2646⟩,Z3670⟩,⟨⟨Z656,(R (R Z5320 u90 90) u91 91),Z656,Z656⟩,⟨Z1948,Z6434,Z1948,Z1948⟩,⟨(R u117 Z2782 117),Z7389,(R u117 Z2782 117),(R u117 Z2782 117)⟩,(R Z3984 u78 78)⟩,⟨⟨Z966,(R Z5499 u91 91),Z966,Z966⟩,⟨(R u106 (R Z2186 u105 105) 106),(R (R Z6778 u64 64) u128 128),(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨(R u57 Z3002 57),(R (R Z7642 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩,(R Z4353 u91 91)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4782 u78 78) u126 126),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u96 (R u86 Z1222 86) 96),Z5856,(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2465,(R (R Z7008 u64 64) u128 128),Z2465,Z2465⟩,Z3427⟩,⟨⟨(R u65 Z430 65),(R Z4900 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1706 u101 101) u105 105),Z6210,(R (R Z1706 u101 101) u105 105),(R (R Z1706 u101 101) u105 105)⟩,⟨Z2675,(R (R Z7237 u64 64) u128 128),Z2675,Z2675⟩,Z3759⟩,⟨⟨(R u15 Z711 15),(R Z5398 u90 90),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u103 Z2010 103),(R (R Z6530 u64 64) u128 128),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2843 117),Z7439,(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z4032 u78 78)⟩,⟨⟨(R u68 Z1002 68),(R (R Z5530 u93 93) u126 126),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2225,Z6853,Z2225,Z2225⟩,⟨(R Z3073 u64 64),(R (R Z7732 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩,(R Z4397 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4600,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u94 (R u86 Z1110 86) 94),(R (R Z5582 u93 93) u126 126),(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨(R u106 Z2270 106),(R (R Z6900 u64 64) u128 128),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3179 u64 64),(R (R Z7845 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z228,(R (R Z4810 u78 78) u91 91),Z228,Z228⟩,⟨Z1364,Z5974,Z1364,Z1364⟩,⟨(R Z2505 u128 128),Z7077,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3540⟩,⟨⟨(R u4 Z548 4),(R Z5221 u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u4 Z1825 4),Z6302,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2715,Z7301,Z2715,Z2715⟩,Z3833⟩,⟨⟨Z758,(R (R Z5427 u91 91) u93 93),Z758,Z758⟩,⟨(R Z2055 u39 39),Z6682,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u57 Z2914 57),(R (R Z7488 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z4252⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4681,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1146,Z5799,Z1146,Z1146⟩,⟨Z2348,Z6927,Z2348,Z2348⟩,(R Z3263 u125 125)⟩,⟨⟨(R u4 Z335 4),(R Z4845 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1553,Z6058,Z1553,Z1553⟩,⟨Z2602,(R (R Z7166 u64 64) u128 128),Z2602,Z2602⟩,Z3594⟩,⟨⟨(R u68 Z587 68),Z5297,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u68 Z1862 68),Z6378,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2742 117),Z7362,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3876⟩,⟨⟨Z873,(R (R Z5479 u91 91) u126 126),Z873,Z873⟩,⟨(R u106 Z2174 106),(R (R Z6730 u64 64) u128 128),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z2947 57),Z7582,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4303 u90 90)⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4726,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1189,Z5842,Z1189,Z1189⟩,⟨(R u109 Z2430 109),(R (R Z6970 u64 64) u128 128),(R u109 Z2430 109),(R u109 Z2430 109)⟩,Z3373⟩,⟨⟨(R u68 Z373 68),(R Z4888 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1637 96),Z6146,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2660,Z7197,Z2660,Z2660⟩,Z3692⟩,⟨⟨Z663,(R (R (R Z5325 u90 90) u91 91) u126 126),Z663,Z663⟩,⟨Z1963,Z6470,Z1963,Z1963⟩,⟨(R u117 (R u86 Z2789 86) 117),(R (R Z7397 u64 64) u128 128),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,(R (R Z3990 u78 78) u91 91)⟩,⟨⟨Z970,(R Z5503 u91 91),Z970,Z970⟩,⟨Z2193,Z6790,Z2193,Z2193⟩,⟨(R u57 Z3012 57),(R (R Z7677 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩,(R Z4357 u91 91)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4787 u78 78) u90 90),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u96 Z1228 96),Z5861,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2475 u64 64),(R (R Z7030 u64 64) u128 128),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3456⟩,⟨⟨(R Z464 u42 42),(R (R Z5194 u90 90) u93 93),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u106 Z1746 106),Z6226,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2681,Z7259,Z2681,Z2681⟩,Z3775⟩,⟨⟨(R u15 Z715 15),(R Z5403 u90 90),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u103 Z2020 103),Z6602,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u117 Z2847 117),Z7457,(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R (R Z4041 u78 78) u126 126)⟩,⟨⟨(R u68 Z1012 68),(R Z5555 u93 93),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2236 u105 105),Z6863,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3086,(R (R Z7793 u64 64) u128 128),Z3086,Z3086⟩,(R Z4403 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4614 u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u94 (R u86 Z1117 86) 94),Z5673,(R u94 (R u86 Z1117 86) 94),(R u94 (R u86 Z1117 86) 94)⟩,⟨(R u106 Z2279 106),Z6908,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z3183 u30 30),(R (R Z7851 u64 64) u128 128),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R Z254 u22 22),(R (R Z4817 u78 78) u93 93),(R Z254 u22 22),(R Z254 u22 22)⟩,⟨Z1398,Z6002,Z1398,Z1398⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7098,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3550⟩,⟨⟨(R u4 Z557 4),(R Z5229 u93 93),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u4 Z1833 4),Z6326,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2721 53),(R (R Z7306 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3854⟩,⟨⟨(R u15 Z765 15),(R Z5445 u91 91),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u103 Z2060 103),(R (R Z6698 u64 64) u128 128),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u57 Z2922 57),Z7503,(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R (R Z4258 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4686 u126 126),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1155,Z5804,Z1155,Z1155⟩,⟨Z2368,Z6932,Z2368,Z2368⟩,Z3327⟩,⟨⟨(R u4 Z345 4),(R Z4869 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u15 Z1567 15),Z6086,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2610,Z7173,Z2610,Z2610⟩,Z3620⟩,⟨⟨Z599,(R Z5305 u126 126),Z599,Z599⟩,⟨Z1924,(R (R Z6398 u64 64) u128 128),Z1924,Z1924⟩,⟨Z2753,Z7366,Z2753,Z2753⟩,Z3880⟩,⟨⟨(R u86 Z903 86),(R Z5491 u91 91),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u106 Z2178 106),Z6745,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2953 57),(R (R Z7617 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R (R Z4313 u91 91) u93 93)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4770 u78 78) u93 93),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R (R Z1208 u22 22) u32 32),Z5846,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R u109 Z2439 109),(R (R Z6981 u64 64) u128 128),(R u109 Z2439 109),(R u109 Z2439 109)⟩,Z3385⟩,⟨⟨Z387,(R (R Z4892 u78 78) u126 126),Z387,Z387⟩,⟨(R u96 (R u94 Z1644 94) 96),Z6162,(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨Z2667,(R (R Z7214 u64 64) u128 128),Z2667,Z2667⟩,Z3725⟩,⟨⟨(R Z676 u30 30),(R (R Z5337 u90 90) u93 93),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1968,(R (R Z6490 u64 64) u128 128),Z1968,Z1968⟩,⟨(R u53 Z2810 53),Z7411,(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R Z4021 u78 78)⟩,⟨⟨(R u4 Z980 4),(R Z5507 u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2207,Z6820,Z2207,Z2207⟩,⟨(R u121 Z3026 121),(R (R Z7687 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩,(R Z4365 u91 91)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4794 u78 78) u90 90),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u57 Z1248 57),(R Z5866 u126 126),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2480 u64 64),Z7038,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3463⟩,⟨⟨Z493,(R Z5204 u90 90),Z493,Z493⟩,⟨Z1765,Z6242,Z1765,Z1765⟩,⟨Z2693,(R (R Z7264 u64 64) u128 128),Z2693,Z2693⟩,Z3786⟩,⟨⟨(R u15 Z719 15),(R Z5408 u90 90),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u103 (R Z2025 u101 101) 103),Z6638,(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨Z2878,Z7462,Z2878,Z2878⟩,(R Z4046 u78 78)⟩,⟨⟨Z1018,(R Z5568 u93 93),Z1018,Z1018⟩,⟨(R Z2241 u105 105),(R (R Z6877 u64 64) u128 128),(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨Z3093,(R (R Z7807 u64 64) u128 128),Z3093,Z3093⟩,(R Z4417 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4656,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u94 (R u86 Z1122 86) 94),Z5689,(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,⟨Z2285,(R (R Z6916 u64 64) u128 128),Z2285,Z2285⟩,(R Z3234 u64 64)⟩,⟨⟨Z281,(R (R Z4822 u78 78) u93 93),Z281,Z281⟩,⟨(R u96 Z1438 96),Z6018,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7123,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3574⟩,⟨⟨(R u4 Z564 4),(R (R Z5233 u93 93) u126 126),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u4 Z1838 4),Z6342,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2728 53),(R (R Z7331 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3861⟩,⟨⟨(R u96 Z804 96),(R Z5451 u91 91),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z2070,(R (R Z6709 u64 64) u128 128),Z2070,Z2070⟩,⟨(R u121 Z2930 121),(R (R Z7538 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4286 u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4699,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1169,Z5811,Z1169,Z1169⟩,⟨(R u106 Z2385 106),Z6940,(R u106 Z2385 106),(R u106 Z2385 106)⟩,Z3341⟩,⟨⟨(R u4 Z352 4),(R Z4873 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1571,Z6106,Z1571,Z1571⟩,⟨Z2634,Z7183,Z2634,Z2634⟩,Z3644⟩,⟨⟨(R u15 Z613 15),Z5309,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1937,Z6418,Z1937,Z1937⟩,⟨(R u53 Z2758 53),(R (R Z7376 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3884⟩,⟨⟨Z930,(R Z5495 u91 91),Z930,Z930⟩,⟨(R u106 Z2182 106),Z6761,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z7631 u64 64) u128 128),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩,(R Z4342 u91 91)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4778 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u96 Z1213 96),(R Z5850 u126 126),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2458,Z7003,Z2458,Z2458⟩,Z3418⟩,⟨⟨(R u65 Z418 65),(R (R Z4896 u78 78) u126 126),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1659,Z6178,Z1659,Z1659⟩,⟨Z2671,Z7225,Z2671,Z2671⟩,Z3730⟩,⟨⟨(R u15 Z707 15),(R Z5356 u90 90),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z1974 u101 101),Z6514,(R Z1974 u101 101),(R Z1974 u101 101)⟩,⟨(R u117 Z2833 117),Z7428,(R u117 Z2833 117),(R u117 Z2833 117)⟩,(R Z4026 u78 78)⟩,⟨⟨(R u4 Z987 4),(R Z5526 u93 93),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2220,(R (R Z6838 u64 64) u128 128),Z2220,Z2220⟩,⟨(R u121 Z3037 121),(R (R Z7722 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩,(R Z4373 u93 93)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4798 u78 78) u90 90),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1310 u30 30),Z5870,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2487,(R (R Z7052 u64 64) u128 128),Z2487,Z2487⟩,Z3471⟩,⟨⟨(R u15 Z506 15),(R Z5210 u91 91),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R Z1788 u39 39),Z6266,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2701,Z7284,Z2701,Z2701⟩,Z3797⟩,⟨⟨(R u15 Z723 15),(R (R Z5413 u90 90) u126 126),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z2030,Z6654,Z2030,Z2030⟩,⟨Z2897,(R (R Z7473 u64 64) u128 128),Z2897,Z2897⟩,Z4206⟩,⟨⟨(R Z1044 u22 22),(R Z5572 u93 93),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2252,Z6884,Z2252,Z2252⟩,⟨(R Z3100 u128 128),(R (R Z7822 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩,Z4490⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4510,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u86 Z1103 86),(R (R Z5579 u93 93) u126 126),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2267,Z6894,Z2267,Z2267⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7839 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4807 u78 78) u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1349,Z5962,Z1349,Z1349⟩,⟨Z2498,Z7068,Z2498,Z2498⟩,Z3495⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z5218 u91 91),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1815,(R (R Z6290 u64 64) u128 128),Z1815,Z1815⟩,⟨Z2710,Z7293,Z2710,Z2710⟩,Z3827⟩,⟨⟨(R u15 Z729 15),(R (R Z5424 u91 91) u93 93),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z2047,(R (R Z6670 u64 64) u128 128),Z2047,Z2047⟩,⟨(R Z2909 u128 128),(R (R Z7482 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩,Z4238⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4670,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1134,Z5704,Z1134,Z1134⟩,⟨(R (R u109 (R Z2344 u105 105) 109) u125 125),Z6923,(R (R u109 (R Z2344 u105 105) 109) u125 125),(R (R u109 (R Z2344 u105 105) 109) u125 125)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u103 Z323 103),(R Z4842 u78 78),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R Z1471 u30 30),Z6038,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2585,Z7142,Z2585,Z2585⟩,Z3589⟩,⟨⟨(R u68 Z581 68),(R Z5283 u126 126),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u68 Z1857 68),Z6366,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2737 117),Z7344,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3873⟩,⟨⟨(R u65 Z849 65),(R Z5476 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2082,Z6722,Z2082,Z2082⟩,⟨(R u121 Z2943 121),Z7576,(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4297 u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4714 u126 126),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1179,Z5838,Z1179,Z1179⟩,⟨(R u15 Z2420 15),Z6950,(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3357⟩,⟨⟨(R u68 Z367 68),(R Z4885 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 (R u94 Z1633 94) 96),Z6126,(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨Z2647,Z7191,Z2647,Z2647⟩,Z3675⟩,⟨⟨Z657,(R (R Z5321 u90 90) u91 91),Z657,Z657⟩,⟨Z1950,Z6442,Z1950,Z1950⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R Z7391 u64 64) u128 128),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,(R (R Z3985 u78 78) u90 90)⟩,⟨⟨(R Z967 u91 91),(R Z5500 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u106 (R Z2187 u105 105) 106),Z6781,(R u106 (R Z2187 u105 105) 106),(R u106 (R Z2187 u105 105) 106)⟩,⟨(R u57 Z3003 57),(R (R Z7659 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩,(R Z4354 u91 91)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4783 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u96 (R u86 Z1223 86) 96),(R Z5858 u126 126),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2467,(R (R Z7015 u64 64) u128 128),Z2467,Z2467⟩,Z3451⟩,⟨⟨(R Z436 u105 105),(R (R Z4901 u78 78) u126 126),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨Z1712,Z6214,Z1712,Z1712⟩,⟨Z2677,Z7239,Z2677,Z2677⟩,Z3761⟩,⟨⟨(R u15 Z712 15),(R Z5400 u90 90),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u103 Z2011 103),Z6590,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R Z7443 u64 64) u128 128),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,(R Z4035 u78 78)⟩,⟨⟨(R u68 Z1004 68),(R Z5531 u93 93),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2233,(R (R Z6855 u64 64) u128 128),Z2233,Z2233⟩,⟨(R Z3074 u64 64),(R (R Z7781 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩,(R Z4398 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4604,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u94 (R u86 Z1113 86) 94),(R Z5583 u93 93),(R u94 (R u86 Z1113 86) 94),(R u94 (R u86 Z1113 86) 94)⟩,⟨(R u106 Z2271 106),Z6901,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7847 u64 64) u128 128),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R Z249 u22 22),(R (R (R Z4811 u78 78) u91 91) u126 126),(R Z249 u22 22),(R Z249 u22 22)⟩,⟨Z1367,Z5978,Z1367,Z1367⟩,⟨(R Z2506 u128 128),Z7079,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3543⟩,⟨⟨(R u4 Z551 4),(R Z5223 u93 93),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u4 Z1827 4),Z6306,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2716,Z7302,Z2716,Z2716⟩,Z3835⟩,⟨⟨(R u15 Z759 15),(R (R Z5428 u91 91) u93 93),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2056,(R (R Z6686 u64 64) u128 128),Z2056,Z2056⟩,⟨(R u57 Z2917 57),Z7490,(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R (R Z4253 u90 90) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4682,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1151,(R Z5800 u126 126),Z1151,Z1151⟩,⟨Z2362,Z6929,Z2362,Z2362⟩,Z3317⟩,⟨⟨(R u4 Z339 4),(R Z4846 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1564,Z6074,Z1564,Z1564⟩,⟨Z2607,(R (R Z7169 u64 64) u128 128),Z2607,Z2607⟩,Z3595⟩,⟨⟨(R u68 Z589 68),Z5300,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u68 Z1863 68),Z6382,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2745 117),Z7363,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3877⟩,⟨⟨Z879,(R Z5488 u91 91),Z879,Z879⟩,⟨(R u106 Z2175 106),Z6733,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2948 57),Z7586,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4305 u90 90) u126 126)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4730 u126 126),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1192,Z5843,Z1192,Z1192⟩,⟨(R u103 Z2432 103),Z6973,(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3375⟩,⟨⟨(R u68 Z377 68),(R Z4889 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 Z1638 96),Z6150,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2661,Z7198,Z2661,Z2661⟩,Z3718⟩,⟨⟨Z665,(R (R Z5328 u90 90) u93 93),Z665,Z665⟩,⟨Z1964,Z6474,Z1964,Z1964⟩,⟨Z2806,Z7399,Z2806,Z2806⟩,(R (R Z3994 u78 78) u93 93)⟩,⟨⟨(R u4 Z973 4),(R (R Z5504 u91 91) u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2194,(R (R Z6792 u64 64) u128 128),Z2194,Z2194⟩,⟨(R u57 Z3013 57),(R (R Z7681 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩,(R Z4358 u91 91)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4790 u78 78) u90 90),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1235,Z5863,Z1235,Z1235⟩,⟨Z2476,(R (R Z7033 u64 64) u128 128),Z2476,Z2476⟩,Z3458⟩,⟨⟨(R Z466 u42 42),(R Z5196 u90 90),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u106 Z1749 106),(R (R Z6230 u64 64) u128 128),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2683,Z7260,Z2683,Z2683⟩,Z3778⟩,⟨⟨(R u15 Z716 15),(R Z5404 u90 90),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u103 Z2021 103),(R (R Z6626 u64 64) u128 128),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7458,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩,(R (R Z4042 u78 78) u126 126)⟩,⟨⟨(R u68 Z1013 68),(R Z5558 u93 93),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2237 u105 105),Z6864,(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z3087,(R (R Z7795 u64 64) u128 128),Z3087,Z3087⟩,(R Z4405 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4618,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u94 (R u86 Z1119 86) 94),Z5675,(R u94 (R u86 Z1119 86) 94),(R u94 (R u86 Z1119 86) 94)⟩,⟨(R u106 Z2280 106),Z6911,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3211,(R (R Z7852 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u86 Z264 86),(R (R Z4819 u78 78) u93 93),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1418,Z6006,Z1418,Z1418⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7109,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3564⟩,⟨⟨(R u4 Z560 4),(R Z5230 u93 93),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u4 Z1834 4),Z6330,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2724 53),Z7311,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3858⟩,⟨⟨(R u15 Z767 15),(R Z5447 u91 91),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u103 Z2062 103),Z6702,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u57 Z2927 57),Z7510,(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z4265 u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4690,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1158,Z5807,Z1158,Z1158⟩,⟨(R u109 (R u106 Z2375 106) 109),Z6934,(R u109 (R u106 Z2375 106) 109),(R u109 (R u106 Z2375 106) 109)⟩,Z3331⟩,⟨⟨(R u4 Z346 4),(R Z4870 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1568,Z6094,Z1568,Z1568⟩,⟨Z2611,Z7176,Z2611,Z2611⟩,Z3633⟩,⟨⟨(R u15 Z600 15),Z5306,(R u15 Z600 15),(R u15 Z600 15)⟩,⟨Z1929,Z6402,Z1929,Z1929⟩,⟨(R u53 Z2754 53),Z7367,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3881⟩,⟨⟨(R Z914 u90 90),(R (R Z5492 u91 91) u126 126),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u106 Z2179 106),(R (R Z6747 u64 64) u128 128),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u57 Z2955 57),(R (R Z7622 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R (R Z4314 u91 91) u93 93)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4772 u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u96 (R u86 Z1210 86) 96),Z5847,(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨(R u109 (R u103 Z2441 103) 109),Z6983,(R u109 (R u103 Z2441 103) 109),(R u109 (R u103 Z2441 103) 109)⟩,Z3413⟩,⟨⟨(R u1 Z389 1),(R Z4893 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R (R Z6166 u64 64) u128 128),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2668,Z7215,Z2668,Z2668⟩,Z3726⟩,⟨⟨(R Z677 u30 30),(R (R (R Z5338 u90 90) u93 93) u126 126),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1971 u101 101),Z6498,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨(R u53 Z2817 53),Z7412,(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z4022 u78 78)⟩,⟨⟨(R u4 Z982 4),(R (R Z5508 u91 91) u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2210,Z6823,Z2210,Z2210⟩,⟨(R u121 Z3027 121),Z7702,(R u121 Z3027 121),(R u121 Z3027 121)⟩,(R Z4366 u91 91)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4795 u78 78) u90 90),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u57 Z1253 57),Z5867,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2481,Z7042,Z2481,Z2481⟩,Z3465⟩,⟨⟨(R u15 Z494 15),(R Z5205 u90 90),(R u15 Z494 15),(R u15 Z494 15)⟩,⟨Z1773,Z6246,Z1773,Z1773⟩,⟨Z2694,(R (R Z7271 u64 64) u128 128),Z2694,Z2694⟩,Z3787⟩,⟨⟨(R u15 Z720 15),(R Z5409 u90 90),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u103 (R Z2026 u101 101) 103),Z6642,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨(R Z2880 u64 64),Z7463,(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R Z4190 u90 90)⟩,⟨⟨Z1023,(R Z5569 u93 93),Z1023,Z1023⟩,⟨Z2242,(R (R Z6880 u64 64) u128 128),Z2242,Z2242⟩,⟨Z3094,(R (R Z7814 u64 64) u128 128),Z3094,Z3094⟩,(R Z4418 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4658,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z1125 86),Z5690,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2287,Z6917,Z2287,Z2287⟩,(R Z3235 u64 64)⟩,⟨⟨(R u15 Z289 15),(R (R Z4823 u78 78) u93 93),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u96 Z1439 96),Z6022,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2560,(R (R Z7127 u64 64) u128 128),Z2560,Z2560⟩,Z3575⟩,⟨⟨(R u4 Z566 4),(R Z5234 u93 93),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u68 Z1848 68),(R (R Z6346 u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2729 53),Z7334,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3862⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z5452 u91 91) u126 126),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z2071,(R (R Z6710 u64 64) u128 128),Z2071,Z2071⟩,⟨(R u121 Z2932 121),(R (R Z7556 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4289 u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4702 u126 126),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1172,(R Z5812 u126 126),Z1172,Z1172⟩,⟨Z2401,Z6941,Z2401,Z2401⟩,Z3351⟩,⟨⟨(R u4 Z353 4),(R (R Z4874 u78 78) u126 126),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u15 Z1572 15),Z6110,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2635,Z7185,Z2635,Z2635⟩,Z3645⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),(R Z5310 u126 126),(R (R (R Z646 u78 78) u79 79) u93 93),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨Z1939,Z6422,Z1939,Z1939⟩,⟨(R u53 Z2759 53),(R (R Z7382 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3885⟩,⟨⟨Z935,(R Z5496 u91 91),Z935,Z935⟩,⟨(R u106 (R Z2183 u105 105) 106),(R (R Z6763 u64 64) u128 128),(R u106 (R Z2183 u105 105) 106),(R u106 (R Z2183 u105 105) 106)⟩,⟨Z2999,(R (R Z7632 u64 64) u128 128),Z2999,Z2999⟩,(R Z4346 u91 91)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4779 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u96 Z1216 96),Z5851,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2459,Z7004,Z2459,Z2459⟩,Z3420⟩,⟨⟨(R u65 Z421 65),(R Z4897 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u1 Z1663 1),Z6182,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2672,(R (R Z7226 u64 64) u128 128),Z2672,Z2672⟩,Z3732⟩,⟨⟨(R u15 Z708 15),(R Z5383 u90 90),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R Z1975 u101 101),Z6518,(R Z1975 u101 101),(R Z1975 u101 101)⟩,⟨(R u117 Z2834 117),Z7432,(R u117 Z2834 117),(R u117 Z2834 117)⟩,(R Z4027 u78 78)⟩,⟨⟨(R u4 Z989 4),(R Z5527 u93 93),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2221,Z6850,Z2221,Z2221⟩,⟨(R u121 Z3039 121),(R (R Z7726 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩,(R Z4374 u93 93)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R Z4799 u78 78) u91 91) u93 93),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1311 u30 30),(R Z5871 u126 126),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2489,Z7053,Z2489,Z2489⟩,Z3472⟩,⟨⟨(R u15 Z512 15),(R Z5213 u91 91),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1789,Z6270,Z1789,Z1789⟩,⟨Z2703,(R (R Z7286 u64 64) u128 128),Z2703,Z2703⟩,Z3801⟩,⟨⟨(R u15 Z724 15),(R (R Z5415 u90 90) u126 126),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z2041,Z6658,Z2041,Z2041⟩,⟨Z2904,Z7474,Z2904,Z2904⟩,Z4218⟩,⟨⟨(R u117 (R u86 Z1053 86) 117),(R Z5573 u93 93),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R Z2263 u42 42),Z6885,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R Z3101 u128 128),(R (R Z7826 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩,Z4498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4594,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u94 (R u86 Z1107 86) 94),(R Z5580 u93 93),(R u94 (R u86 Z1107 86) 94),(R u94 (R u86 Z1107 86) 94)⟩,⟨(R Z2268 u42 42),Z6897,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7841 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4808 u78 78) u91 91),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1358,Z5966,Z1358,Z1358⟩,⟨(R Z2501 u128 128),Z7071,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3505⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z5219 u91 91),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1818,Z6294,Z1818,Z1818⟩,⟨Z2713,Z7296,Z2713,Z2713⟩,Z3829⟩,⟨⟨(R u15 Z730 15),(R (R Z5425 u91 91) u93 93),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z2052 u39 39),Z6674,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R Z2910 u128 128),(R (R Z7485 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩,(R Z4246 u126 126)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4674,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1135,(R Z5707 u126 126),Z1135,Z1135⟩,⟨(R (R u109 (R (R Z2346 u101 101) u105 105) 109) u125 125),Z6925,(R (R u109 (R (R Z2346 u101 101) u105 105) 109) u125 125),(R (R u109 (R (R Z2346 u101 101) u105 105) 109) u125 125)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R Z328 u79 79),(R Z4843 u78 78),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R Z1472 u30 30),Z6042,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2598,(R (R Z7144 u64 64) u128 128),Z2598,Z2598⟩,Z3591⟩,⟨⟨(R u68 Z583 68),Z5295,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u68 Z1859 68),Z6370,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2738 117),Z7350,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3874⟩,⟨⟨(R u65 Z851 65),(R Z5477 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u57 Z2097 57),Z6727,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R Z7577 u64 64) u128 128),(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩,(R Z4298 u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4718,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1180,Z5839,Z1180,Z1180⟩,⟨(R u109 Z2428 109),Z6952,(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3359⟩,⟨⟨(R u68 Z371 68),(R Z4886 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 (R u94 Z1634 94) 96),Z6134,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2649,Z7193,Z2649,Z2649⟩,Z3679⟩,⟨⟨Z659,(R (R Z5323 u90 90) u91 91),Z659,Z659⟩,⟨Z1961,(R (R Z6446 u64 64) u128 128),Z1961,Z1961⟩,⟨(R u117 Z2785 117),(R (R Z7394 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R (R Z3986 u78 78) u90 90)⟩,⟨⟨(R Z968 u91 91),(R (R Z5501 u91 91) u126 126),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2189,Z6784,Z2189,Z2189⟩,⟨(R u57 Z3010 57),(R (R Z7666 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R Z4355 u91 91)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4784 u78 78) u90 90) u91 91),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u86 Z1224 86),Z5859,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2469,(R (R Z7021 u64 64) u128 128),Z2469,Z2469⟩,Z3454⟩,⟨⟨Z461,(R Z4902 u78 78),Z461,Z461⟩,⟨(R Z1734 u42 42),Z6218,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2678,Z7243,Z2678,Z2678⟩,Z3762⟩,⟨⟨(R u15 Z713 15),(R (R Z5401 u90 90) u126 126),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u103 Z2012 103),Z6594,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2845 117),Z7455,(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R Z4039 u78 78)⟩,⟨⟨(R u68 Z1006 68),(R Z5552 u93 93),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2234,Z6859,Z2234,Z2234⟩,⟨(R Z3075 u64 64),(R (R Z7786 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩,(R Z4401 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4606,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 Z1114 86),(R Z5585 u93 93),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u106 Z2272 106),Z6902,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7848 u64 64) u128 128),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z250,(R (R Z4812 u78 78) u91 91),Z250,Z250⟩,⟨Z1394,Z5982,Z1394,Z1394⟩,⟨Z2507,(R (R Z7081 u64 64) u128 128),Z2507,Z2507⟩,Z3546⟩,⟨⟨(R u4 Z554 4),(R Z5226 u93 93),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u4 Z1828 4),Z6318,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2717,Z7304,Z2717,Z2717⟩,Z3837⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5429 u91 91) u93 93) u126 126),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u103 Z2058 103),Z6690,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u57 Z2918 57),Z7492,(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R (R Z4254 u90 90) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4683,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1153,Z5801,Z1153,Z1153⟩,⟨Z2363,Z6930,Z2363,Z2363⟩,Z3321⟩,⟨⟨(R u4 Z340 4),(R (R Z4847 u78 78) u126 126),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u15 Z1565 15),Z6078,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2608,(R (R Z7171 u64 64) u128 128),Z2608,Z2608⟩,Z3596⟩,⟨⟨(R u68 Z590 68),Z5302,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u68 Z1864 68),Z6386,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2748 117),Z7364,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3878⟩,⟨⟨(R Z885 u22 22),(R Z5489 u91 91),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u106 Z2176 106),Z6734,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2950 57),(R (R Z7587 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R (R Z4306 u90 90) u126 126)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4768 u78 78) u90 90),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R (R Z1203 u22 22) u32 32),Z5844,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u103 Z2435 103),Z6976,(R u103 Z2435 103),(R u103 Z2435 103)⟩,Z3376⟩,⟨⟨(R u68 Z378 68),(R Z4890 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 Z1640 96),Z6154,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2665,Z7199,Z2665,Z2665⟩,Z3719⟩,⟨⟨Z667,(R (R Z5333 u90 90) u93 93),Z667,Z667⟩,⟨Z1965,Z6478,Z1965,Z1965⟩,⟨(R u53 Z2807 53),Z7402,(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R Z4004 u78 78)⟩,⟨⟨(R u4 Z976 4),(R Z5505 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2196,Z6798,Z2196,Z2196⟩,⟨(R u57 Z3014 57),(R (R Z7684 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩,(R Z4359 u91 91)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4792 u78 78) u90 90),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u57 Z1239 57),(R Z5864 u126 126),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2477 u64 64),(R (R Z7035 u64 64) u128 128),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3460⟩,⟨⟨(R u106 Z470 106),(R Z5201 u90 90),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u106 Z1755 106),Z6234,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2684,Z7261,Z2684,Z2684⟩,Z3780⟩,⟨⟨(R u15 Z717 15),(R Z5405 u90 90),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u103 Z2023 103),Z6630,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2859,(R (R Z7460 u64 64) u128 128),Z2859,Z2859⟩,(R (R Z4043 u78 78) u126 126)⟩,⟨⟨(R u68 Z1015 68),(R Z5566 u93 93),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2238 u105 105),Z6869,(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨Z3088,(R (R Z7796 u64 64) u128 128),Z3088,Z3088⟩,(R (R Z4413 u93 93) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4649,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u94 (R u86 Z1120 86) 94),(R Z5678 u126 126),(R u94 (R u86 Z1120 86) 94),(R u94 (R u86 Z1120 86) 94)⟩,⟨(R u106 Z2282 106),Z6912,(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u86 Z270 86),(R (R Z4820 u78 78) u93 93),(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R Z1419 u32 32),Z6010,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7117 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3566⟩,⟨⟨(R u4 Z561 4),(R Z5231 u93 93),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u4 Z1836 4),Z6334,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2725 53),Z7321,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3859⟩,⟨⟨(R Z784 u32 32),(R Z5449 u91 91),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u103 Z2064 103),(R (R Z6705 u64 64) u128 128),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u57 Z2928 57),(R (R Z7511 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4266 u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4692,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1161,Z5808,Z1161,Z1161⟩,⟨(R u109 Z2376 109),Z6935,(R u109 Z2376 109),(R u109 Z2376 109)⟩,Z3337⟩,⟨⟨(R u4 Z347 4),(R Z4871 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u15 Z1569 15),(R (R Z6098 u64 64) u128 128),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2613,Z7179,Z2613,Z2613⟩,Z3641⟩,⟨⟨(R u15 Z601 15),Z5307,(R u15 Z601 15),(R u15 Z601 15)⟩,⟨Z1931,Z6406,Z1931,Z1931⟩,⟨(R u53 Z2755 53),Z7368,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3882⟩,⟨⟨Z917,(R Z5493 u91 91),Z917,Z917⟩,⟨(R u106 Z2180 106),Z6749,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2974 121),(R (R Z7626 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩,(R Z4322 u91 91)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4775 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u86 Z1211 86),(R Z5848 u126 126),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R u103 Z2444 103),Z6985,(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3415⟩,⟨⟨(R u1 Z392 1),(R Z4894 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1649 96),Z6170,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2669,Z7216,Z2669,Z2669⟩,Z3727⟩,⟨⟨(R Z678 u30 30),(R (R Z5339 u90 90) u93 93),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R Z1972 u101 101),Z6506,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R u53 Z2819 53),(R (R Z7422 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z4023 u78 78)⟩,⟨⟨(R u4 Z984 4),(R Z5523 u93 93),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2212,(R (R Z6828 u64 64) u128 128),Z2212,Z2212⟩,⟨(R u121 Z3028 121),(R (R Z7704 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩,(R Z4367 u91 91)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4796 u78 78) u90 90),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R (R (R Z1282 u90 90) u91 91) u93 93),(R Z5868 u126 126),(R (R (R Z1282 u90 90) u91 91) u93 93),(R (R (R Z1282 u90 90) u91 91) u93 93)⟩,⟨Z2484,Z7044,Z2484,Z2484⟩,Z3467⟩,⟨⟨(R u15 Z500 15),(R Z5207 u90 90),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1779,Z6250,Z1779,Z1779⟩,⟨Z2697,(R (R Z7277 u64 64) u128 128),Z2697,Z2697⟩,Z3789⟩,⟨⟨(R u15 Z721 15),(R (R Z5410 u90 90) u126 126),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u103 (R Z2027 u101 101) 103),Z6646,(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨(R Z2883 u64 64),Z7466,(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R Z4194 u91 91)⟩,⟨⟨(R u53 Z1038 53),(R (R Z5570 u93 93) u126 126),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2247,(R (R Z6882 u64 64) u128 128),Z2247,Z2247⟩,⟨Z3098,(R (R Z7816 u64 64) u128 128),Z3098,Z3098⟩,(R Z4419 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4660,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1129,(R Z5691 u126 126),Z1129,Z1129⟩,⟨Z2293,Z6918,Z2293,Z2293⟩,Z3237⟩,⟨⟨(R u15 Z295 15),(R (R (R Z4824 u78 78) u93 93) u126 126),(R u15 Z295 15),(R u15 Z295 15)⟩,⟨(R (R Z1444 u90 90) u91 91),(R (R Z6026 u64 64) u128 128),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨Z2576,Z7139,Z2576,Z2576⟩,Z3579⟩,⟨⟨(R u68 Z574 68),Z5257,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u68 Z1851 68),Z6350,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2732 53),Z7340,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3863⟩,⟨⟨(R u1 Z814 1),(R Z5453 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2072,Z6713,Z2072,Z2072⟩,⟨(R u121 Z2934 121),(R (R Z7563 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4290 u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4704 u126 126),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1176,Z5813,Z1176,Z1176⟩,⟨Z2407,Z6942,Z2407,Z2407⟩,Z3352⟩,⟨⟨(R u68 Z361 68),(R Z4875 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u15 Z1573 15),Z6114,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2639,Z7186,Z2639,Z2639⟩,Z3647⟩,⟨⟨Z653,Z5311,Z653,Z653⟩,⟨Z1942,Z6426,Z1942,Z1942⟩,⟨(R u53 Z2761 53),Z7385,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3886⟩,⟨⟨Z940,(R (R Z5497 u91 91) u126 126),Z940,Z940⟩,⟨(R u106 (R Z2184 u105 105) 106),Z6770,(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,⟨(R u57 Z3000 57),Z7634,(R u57 Z3000 57),(R u57 Z3000 57)⟩,(R Z4349 u91 91)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4780 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u96 Z1217 96),(R Z5852 u126 126),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2461,Z7005,Z2461,Z2461⟩,Z3422⟩,⟨⟨(R u65 Z424 65),(R Z4898 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1668 1),Z6190,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2673,Z7229,Z2673,Z2673⟩,Z3756⟩,⟨⟨(R u15 Z709 15),(R Z5386 u90 90),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1976,Z6522,Z1976,Z1976⟩,⟨(R u117 (R u103 Z2835 103) 117),(R (R Z7433 u64 64) u128 128),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩,(R Z4028 u78 78)⟩,⟨⟨(R u4 Z990 4),(R Z5528 u93 93),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2222,Z6851,Z2222,Z2222⟩,⟨Z3052,(R (R Z7729 u64 64) u128 128),Z3052,Z3052⟩,(R Z4393 u93 93)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4801 u78 78) u91 91),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1313 u30 30),(R Z5872 u126 126),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2491,Z7059,Z2491,Z2491⟩,Z3489⟩,⟨⟨Z517,(R Z5215 u91 91),Z517,Z517⟩,⟨(R Z1790 u39 39),Z6274,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2706,(R (R Z7289 u64 64) u128 128),Z2706,Z2706⟩,Z3806⟩,⟨⟨(R u15 Z725 15),(R Z5416 u90 90),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z2042,Z6662,Z2042,Z2042⟩,⟨(R Z2906 u128 128),Z7477,(R Z2906 u128 128),(R Z2906 u128 128)⟩,Z4226⟩,⟨⟨(R u117 (R u86 Z1056 86) 117),(R Z5576 u93 93),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R Z2264 u42 42),Z6886,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3102,(R (R Z7831 u64 64) u128 128),Z3102,Z3102⟩,Z4502⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25201 ok25201)
