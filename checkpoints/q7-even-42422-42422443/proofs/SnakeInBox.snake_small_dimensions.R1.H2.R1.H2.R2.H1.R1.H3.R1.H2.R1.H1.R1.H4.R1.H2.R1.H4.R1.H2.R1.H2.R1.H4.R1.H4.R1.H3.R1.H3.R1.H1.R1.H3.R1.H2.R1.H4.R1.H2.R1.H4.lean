import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s15205 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1022405086409916438) (lf 155653) (lf 155653)) (lf 31339638464533) (lf 16980484325) (lf 15034171527)) (node (node (lf 3288604689) (lf 7010483402019495477262) (lf 3288604689) (lf 3288604689)) (lf 69823216705583) (lf 16980549861) (lf 1144052855360962604)) (node (node (lf 2214764557) (lf 6936768495413189017636) (lf 2214764557) (lf 2214764557)) (lf 1062962225558880396) (lf 3391789) (lf 981897980947316794)) (node (lf 3020251147) (lf 1892579) (lf 3539321) (lf 9371972927815693402198))) (node (node (node (lf 1351813) (lf 1044959918857977888) (lf 1351813) (lf 1351813)) (lf 1107989974287270054) (lf 16175194343) (lf 125353252028516)) (node (node (lf 14161207443) (lf 6789194534027151147028) (lf 14161207443) (lf 14161207443)) (lf 1441185969646010400) (lf 13872496543863466164280) (lf 981902378188587054)) (node (node (lf 1318945) (lf 7969849224932702535736) (lf 1318945) (lf 1318945)) (lf 8855446076609906933904) (lf 3473723) (lf 138553499009082)) (node (lf 90673421238059478307602444) (lf 108203214782563847118798918) (lf 123156845395975) (lf 126458467909734))) (node (node (node (lf 1646725) (lf 140753059471464) (lf 1646725) (lf 1646725)) (lf 94905178115550791936065562) (lf 141303419117745) (lf 981880387821486124)) (node (node (lf 1237139) (lf 6493974572352735019030) (lf 1237139) (lf 1237139)) (lf 1026932878448541828) (lf 2089087) (lf 981886985428222004)) (node (lf 125906229502117) (lf 12618104419557713690646) (lf 3424599) (lf 139653010784382)) (node (lf 8781442908838841073806) (lf 132506789404901) (lf 112162266718260) (lf 131956428701808))) (node (node (node (lf 1155085) (lf 6936696424625011425292) (lf 1155085) (lf 1155085)) (lf 4094124077) (lf 2007251) (lf 1026940573351444524)) (node (node (lf 14563942553) (lf 7010591498306157215776) (lf 14563942553) (lf 14563942553)) (lf 15638012103) (lf 3195139) (lf 1026943872423198772)) (node (lf 7046766629) (lf 1794263) (lf 3375473) (lf 138553096519758)) (node (lf 1080961229026328720) (lf 1941675) (lf 1144016568860000314) (lf 1022405085738827788)))) (node (node (node (node (lf 1138821) (lf 1022425977399590938) (lf 1138821) (lf 1138821)) (lf 93091568025198314593222676) (lf 16980484269) (lf 16913219717)) (node (node (lf 11879456911) (lf 6493947549655459119124) (lf 11879456911) (lf 11879456911)) (lf 12819325103) (lf 8523817079) (lf 9371756733043346669614)) (node (node (lf 172045) (lf 7010591507102250238000) (lf 172045) (lf 172045)) (lf 13893198023) (lf 3359023) (lf 1135024766324490298)) (node (lf 11611234443) (lf 57731139018789) (lf 3359103) (lf 9371981935014948159574))) (node (node (node (lf 319495) (lf 140752723509296) (lf 319495) (lf 319495)) (lf 1107989973884518550) (lf 17114718439) (lf 1080990363332509798)) (node (node (lf 1220629) (lf 8560081965106489327636) (lf 1220629) (lf 1220629)) (lf 14161584323) (lf 1007675) (lf 123159933468718)) (node (node (lf 123156108083344) (lf 7969849227131725791292) (lf 123156108083344) (lf 123156108083344)) (lf 14698569923) (lf 3408193) (lf 123159128408142)) (node (lf 6936768500368374268044) (lf 135805324288167) (lf 94566926450732) (lf 138554573013104))) (node (node (node (lf 1384601) (lf 6493920523659648335884) (lf 1384601) (lf 1384601)) (lf 103916399583387) (lf 9445818464107209818288) (lf 1008905284120641580)) (node (node (lf 3825410071) (lf 6789194537325686030362) (lf 3825410071) (lf 3825410071)) (lf 98530627489893313900199942) (lf 1720444884832075838) (lf 1144026467618766900)) (node (lf 8412526040113757855876) (lf 119311374549144) (lf 3514795) (lf 138553901809766)) (node (lf 1450033) (lf 1080992019110461608) (lf 1026919680013271092) (lf 9371981942711529554020))) (node (node (node (lf 1171471) (lf 1153009474932572172) (lf 1171471) (lf 1171471)) (lf 103916399665325) (lf 2023603) (lf 138553096241196)) (node (node (lf 3959644171) (lf 1153022670414479392) (lf 3959644171) (lf 3959644171)) (lf 15638143177) (lf 3178761) (lf 1144037462735044660)) (node (lf 11879653543) (lf 2089167) (lf 3482023) (lf 9371972923417646891086)) (node (lf 3959857203) (lf 1859787) (lf 15034056711) (lf 1022399588717477908)))) (node (node (node (node (lf 1597603) (lf 1022408385615937568) (lf 1597603) (lf 1597603)) (lf 134702859493557) (lf 8523751535) (lf 15033475192)) (node (node (lf 11879587985) (lf 7010483405318030360596) (lf 11879587985) (lf 11879587985)) (lf 17114325167) (lf 8523800663) (lf 119860459061294)) (node (node (lf 12819112091) (lf 7010609521500759752752) (lf 12819112091) (lf 12819112091)) (lf 1513271052884049936) (lf 3375413) (lf 1080983769819512890)) (node (lf 12550758563) (lf 128108474179749) (lf 3473791) (lf 131956429504624))) (node (node (node (lf 1368199) (lf 140752723574840) (lf 1368199) (lf 1368199)) (lf 8120639513) (lf 1974385) (lf 138553900974087)) (node (node (lf 810731505810817156) (lf 7231952420594004721684) (lf 810731505810817156) (lf 810731505810817156)) (lf 1613893) (lf 2056379) (lf 138553096257582)) (node (node (lf 1351717) (lf 1153040264614051902) (lf 1351717) (lf 1351717)) (lf 729157) (lf 3547567) (lf 138552828067926)) (node (lf 8707709976289488437388) (lf 1908841) (lf 119858445459502) (lf 139654889947262))) (node (node (node (lf 1812062219) (lf 7231790286609372577804) (lf 1812062219) (lf 1812062219)) (lf 9224218816401005428890) (lf 958515) (lf 1144026467081895980)) (node (node (lf 5973155865) (lf 6789140497428692369440) (lf 5973155865) (lf 5973155865)) (lf 8486466157489772093574) (lf 141304359002337) (lf 9371909858729212428340)) (node (lf 11745435815) (lf 15101288655) (lf 3539301) (lf 139651667968120)) (node (lf 3288702993) (lf 892971) (lf 1144013270325116980) (lf 1144039658134372452))) (node (node (node (lf 7600842263877932630150) (lf 7674638245168773726220) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 103916332548268) (lf 9224480056518695862450) (lf 1080987067414872108)) (node (node (lf 14698111115) (lf 7969849211738563002400) (lf 14698111115) (lf 14698111115)) (lf 14698520779) (lf 3326217) (lf 8855473082258443518004)) (node (lf 12416524453) (lf 17248821457) (lf 3424627) (lf 119861129707606)) (node (lf 3959840787) (lf 1941613) (lf 13691297912) (lf 1022408384810631188)))) (node (node (node (node (lf 303109) (lf 1022424878290599968) (lf 303109) (lf 303109)) (lf 9002839869819446395028) (lf 7449927759) (lf 139653010202750)) (node (node (lf 10134659219) (lf 1153009475469443092) (lf 10134659219) (lf 10134659219)) (lf 4228259873) (lf 2023655) (lf 981897980142010414)) (node (node (lf 1269911) (lf 7969849220534656024624) (lf 1269911) (lf 1269911)) (lf 132506252353741) (lf 3522869) (lf 1026943872825851962)) (node (lf 26941055082509) (lf 9003056068993060733092) (lf 112161729847340) (lf 125358956281956))) (node (node (node (lf 1253511) (lf 1044959921408114758) (lf 1253511) (lf 1253511)) (lf 1531963) (lf 13577312605488510795824) (lf 16912523384)) (node (node (lf 1252013892092182534) (lf 7010609506107596963860) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 125907840344261) (lf 9445872513900345131196) (lf 1144037462332391470)) (node (lf 88255274378863047984037892) (lf 12544308436063285182484) (lf 3342673) (lf 16913219788)) (node (lf 97318524477583) (lf 66528037642341) (lf 1080959577006932014) (lf 1144039664711090276))) (node (node (node (lf 13624254603) (lf 5903651734897633214476) (lf 13624254603) (lf 13624254603)) (lf 4094124077) (lf 679987) (lf 1008923975818592300)) (node (node (lf 10805780629) (lf 7305703374689027883040) (lf 10805780629) (lf 10805780629)) (lf 7047028807) (lf 141304291885280) (lf 1080983769416859700)) (node (lf 15503581351) (lf 1843415) (lf 3457383) (lf 1026940575633145934)) (node (lf 132503030849681) (lf 109412288176133264657432618) (lf 1026922978548154426) (lf 1144046255204139120))) (node (node (node (lf 5435957263) (lf 1153029266142167052) (lf 5435957263) (lf 5435957263)) (lf 1564735) (lf 8121131061) (lf 9371972904725949218860)) (node (node (lf 2214813709) (lf 7969885240535582031904) (lf 2214813709) (lf 2214813709)) (lf 1062963875027697860) (lf 3195173) (lf 1144013269855305780)) (node (lf 15637881001) (lf 1153045214162190496) (lf 3424633) (lf 123159664590934)) (node (lf 1466515) (lf 16175177957) (lf 123159664697430) (lf 1022431474555158548))))) (node (node (node (node (node (lf 548869) (lf 1022405086678351898) (lf 548869) (lf 548869)) (lf 93091568025198314593337380) (lf 15906676941) (lf 125358956388452)) (node (node (lf 5436088337) (lf 7674566188674247294990) (lf 5436088337) (lf 5436088337)) (lf 12819325103) (lf 16980549813) (lf 7600869301964008489006)) (node (node (lf 270357) (lf 7010555471708161441828) (lf 270357) (lf 270357)) (lf 1062963875027648652) (lf 3440941) (lf 1008919578711539770)) (node (lf 3959808043) (lf 1859779) (lf 3187075) (lf 8855473100950141190230))) (node (node (node (lf 1613957) (lf 140752723378208) (lf 1613957) (lf 1613957)) (lf 1107989974287270038) (lf 17114734831) (lf 138553767010404)) (node (node (lf 12013756563) (lf 6936768486617095995412) (lf 12013756563) (lf 12013756563)) (lf 1441185969645944864) (lf 13872496543863466033208) (lf 1008923975952810030)) (node (node (lf 270353) (lf 1153025970560024632) (lf 270353) (lf 270353)) (lf 712787) (lf 3522875) (lf 1144037463137697850)) (node (lf 103915728511141) (lf 108203214782563847118798886) (lf 1026915281966759980) (lf 138553901924454))) (node (node (node (lf 1253521) (lf 5682263784414951669772) (lf 1253521) (lf 1253521)) (lf 105016045559979) (lf 9445818464107210014928) (lf 1008901985585709100)) (node (node (lf 1761431) (lf 6789122477532624715798) (lf 1761431) (lf 1761431)) (lf 1630279) (lf 1720444884832141422) (lf 1008908583192444980)) (node (lf 6641602578041397330052) (lf 8120901719) (lf 3473751) (lf 1035953272311824484)) (node (lf 8781505959783715651726) (lf 128108608659625) (lf 119858848112692) (lf 16913268856))) (node (node (node (lf 112711552835723) (lf 7010483400919983849484) (lf 112711552835723) (lf 112711552835723)) (lf 4094074925) (lf 2007219) (lf 1035947772606201900)) (node (node (lf 14564139161) (lf 7305739403486046912544) (lf 14564139161) (lf 14564139161)) (lf 14027399365) (lf 3260675) (lf 1035951071677956148)) (node (lf 3825606697) (lf 1794255) (lf 3408241) (lf 1144034165944991822)) (node (lf 1080961229026295952) (lf 1958115) (lf 117661435469910) (lf 1022418279878557708)))) (node (node (node (node (lf 1335429) (lf 1022435873004388378) (lf 1335429) (lf 1335429)) (lf 103915996995749) (lf 15906480301) (lf 16913219719)) (node (node (lf 10805715085) (lf 6493974571253223391252) (lf 10805715085) (lf 10805715085)) (lf 140200551866543) (lf 8121147495) (lf 981886985025568814)) (node (node (lf 499733) (lf 7674674293757002055728) (lf 499733) (lf 499733)) (lf 8781587041621250719886) (lf 3440943) (lf 123159933567034)) (node (lf 11745452195) (lf 107598678076773038304280644) (lf 3383707) (lf 9372026971011221946454))) (node (node (node (lf 581639) (lf 1022424879901212728) (lf 581639) (lf 581639)) (lf 1515577) (lf 16040911023) (lf 126452763656294)) (node (node (lf 434197) (lf 1153018271562596372) (lf 434197) (lf 434197)) (lf 13624729795) (lf 2072827) (lf 1026940573485662254)) (node (node (lf 2617548835) (lf 1153025970828460092) (lf 2617548835) (lf 2617548835)) (lf 14698569875) (lf 3440961) (lf 1144027568741007438)) (node (lf 8707709976289488486564) (lf 9076870068535266394310) (lf 138550008913964) (lf 1144046261378203760))) (node (node (node (lf 1646745) (lf 6789068428839538032652) (lf 1646745) (lf 1646745)) (lf 9224227824150620029098) (lf 9445818464106941382832) (lf 9371756731943835041836)) (node (node (lf 5972893719) (lf 7010555466210603302938) (lf 5972893719) (lf 5972893719)) (lf 127008023109831) (lf 14093884496544902529086) (lf 981897980544663604)) (node (lf 1368103) (lf 123159866572952) (lf 3391845) (lf 1144040762880540774)) (node (lf 3288719405) (lf 1049465172316979368) (lf 1080962875541815348) (lf 1135039062794436708))) (node (node (node (lf 96216999387275) (lf 1153011673955860492) (lf 96216999387275) (lf 96216999387275)) (lf 139100906021045) (lf 1859795) (lf 1144034163663290412)) (node (node (lf 12550627475) (lf 7010609512704666730528) (lf 12550627475) (lf 12550627475)) (lf 1663051) (lf 3211529) (lf 8855464075059188760628)) (node (lf 12416524455) (lf 1144037465285902542) (lf 3539313) (lf 123159933796438)) (node (lf 3557187619) (lf 1859755) (lf 125358016864356) (lf 1022401787740766228)))) (node (node (node (node (lf 7158066364012550996100) (lf 1022413883174158368) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 103915996881045) (lf 7584211023) (lf 15033491576)) (node (node (lf 14027202705) (lf 7674566191972782178324) (lf 14027202705) (lf 14027202705)) (lf 2089151) (lf 7986798679) (lf 123158993944622)) (node (node (lf 1319067) (lf 7231970450385677025328) (lf 1319067) (lf 1319067)) (lf 123709085573325) (lf 3391797) (lf 119859250659386)) (node (lf 12550758539) (lf 9003074085041039229124) (lf 3539327) (lf 15034171512))) (node (node (node (lf 1630343) (lf 972880880249536572) (lf 1630343) (lf 1630343)) (lf 12416622761) (lf 62129454063665) (lf 138554572316784)) (node (node (lf 98966046916740) (lf 7969822183543728963604) (lf 98966046916740) (lf 98966046916740)) (lf 6778560579) (lf 141304224719037) (lf 1144034163797508142)) (node (lf 29140078338083) (lf 729109) (lf 3342661) (lf 15034171596)) (node (lf 1433647) (lf 62129454243941) (lf 123156979630085) (lf 1035953273654001764))) (node (node (node (lf 9597722763) (lf 7674512144379207122956) (lf 9597722763) (lf 9597722763)) (lf 9224227823600260169882) (lf 974947) (lf 981897980007792684)) (node (node (lf 10268893333) (lf 1153011675298037792) (lf 10268893333) (lf 10268893333)) (lf 8486466157489704943750) (lf 141304358904033) (lf 123159933517876)) (node (lf 11745419427) (lf 17114603739) (lf 3359079) (lf 139654889832574)) (node (lf 7583703085) (lf 909411) (lf 112162669371450) (lf 1135039062928654438))) (node (node (node (lf 1187857) (lf 8560081960708442816524) (lf 1187857) (lf 1187857)) (lf 138551150198964) (lf 2007157) (lf 123156846018604)) (node (node (lf 14698373275) (lf 1153025968949411872) (lf 14698373275) (lf 14698373275)) (lf 13758980235) (lf 3162391) (lf 1035926878395613236)) (node (lf 15637749925) (lf 17248821409) (lf 3539315) (lf 138553096585302)) (node (lf 1482931) (lf 7584194661) (lf 16913105029) (lf 1022413882368851988)))) (node (node (node (node (lf 565253) (lf 1022425977802244128) (lf 565253) (lf 565253)) (lf 9002857884217955877012) (lf 8523735119) (lf 139653010145287)) (node (node (lf 10403094675) (lf 6789140490831622602772) (lf 10403094675) (lf 10403094675)) (lf 4094107697) (lf 2023639) (lf 927837188803641390)) (node (node (lf 1269903) (lf 1153025970023153712) (lf 1269903) (lf 1269903)) (lf 123709085556881) (lf 3359035) (lf 1035951072080609338)) (node (lf 90671650296583557193433100) (lf 9003074083391570215076) (lf 119858311241772) (lf 138553767706724))) (node (node (node (lf 1187973) (lf 1044959922616074328) (lf 1187973) (lf 1187973)) (lf 94905178124558541550665770) (lf 13577312604388730732592) (lf 139646903238776)) (node (node (lf 10256777027746147745798) (lf 7969849205141493235732) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 918844288368394372) (lf 1153060609606975676) (lf 1135033561612337198)) (node (lf 125905424130211) (lf 48934106488855) (lf 3391829) (lf 139652608131198)) (node (lf 131403519221927) (lf 62129454227497) (lf 138550143131694) (lf 1080990369439416422))) (node (node (node (lf 10403045515) (lf 6493947545257412608012) (lf 10403045515) (lf 10403045515)) (lf 499771) (lf 111830139851395718072385586) (lf 1135024765384966188)) (node (node (lf 12416393365) (lf 7674638256163890004000) (lf 12416393365) (lf 12416393365)) (lf 5973352521) (lf 141304291786976) (lf 119858848006196)) (node (lf 8486285992611741450374) (lf 17114603727) (lf 3359083) (lf 1035947774887903310)) (node (lf 132503030833321) (lf 1958125) (lf 1080966174076698682) (lf 1144052859924365424))) (node (node (node (lf 2214731789) (lf 5903633721598635327502) (lf 2214731789) (lf 2214731789)) (lf 4228341807) (lf 958565) (lf 9371981911925203976236)) (node (node (lf 270363) (lf 7969930276531855818784) (lf 270363) (lf 270363)) (lf 936861435992506508) (lf 3162407) (lf 1144052855897833524)) (node (lf 1400875) (lf 827491) (lf 3449251) (lf 138553499238486)) (node (lf 12550824099) (lf 16980517101) (lf 123159664713814) (lf 1022435872601735188))))) (node (node (node (node (node (lf 548883) (lf 1022413882771505178) (lf 548883) (lf 548883)) (lf 93091568025198314593337364) (lf 15906676909) (lf 14630822008)) (node (node (lf 5436219409) (lf 7674638246268285353998) (lf 5436219409) (lf 5436219409)) (lf 1564859) (lf 16443547829) (lf 981883686490636334)) (node (node (lf 270349) (lf 7231952429390097743908) (lf 270349) (lf 270349)) (lf 44535523106831) (lf 3457325) (lf 981902378993893434)) (node (lf 11745468587) (lf 1859747) (lf 3219847) (lf 1035945570093285462))) (node (node (node (lf 122887) (lf 1022418281489170468) (lf 122887) (lf 122887)) (lf 1107986675349635222) (lf 16175194319) (lf 1144039658604183652)) (node (node (lf 14161240211) (lf 7010555462912068419604) (lf 14161240211) (lf 14161240211)) (lf 1441184869865881632) (lf 13872496542763149099064) (lf 1135024765519183918)) (node (node (lf 15100813465) (lf 7969876246530466807864) (lf 15100813465) (lf 15100813465)) (lf 14430134467) (lf 3350935) (lf 1135039059975864378)) (node (lf 103915728511117) (lf 108203214782563297027211302) (lf 1035922481221517356) (lf 1144040763820064870))) (node (node (node (lf 1384593) (lf 5903624713299868942348) (lf 1384593) (lf 1384593)) (lf 105016045559963) (lf 9445818464107210014896) (lf 9371729710346070769708)) (node (node (lf 1253401) (lf 7010483406417541988374) (lf 1253401) (lf 1253401)) (lf 47834057990211) (lf 14093884496544902529086) (lf 119860459110452)) (node (lf 8412490009117514285188) (lf 123159866687688) (lf 3490135) (lf 125358016757860)) (node (lf 8781505959783715618958) (lf 132506789388489) (lf 123157382996020) (lf 139653010145400))) (node (node (node (lf 774698310208405636) (lf 7674566187574735667212) (lf 774698310208405636) (lf 774698310208405636)) (lf 499765) (lf 2023651) (lf 1080983768879988780)) (node (node (lf 1269787) (lf 7674674284960909033504) (lf 1269787) (lf 1269787)) (lf 15638012101) (lf 3547567) (lf 1080987067951743028)) (node (lf 7046832169) (lf 2089179) (lf 3441009) (lf 123159127720014)) (node (lf 1080961228892078224) (lf 1958091) (lf 15034056709) (lf 1022435872064864268)))) (node (node (node (node (lf 1597573) (lf 1044959918455324698) (lf 1597573) (lf 1597573)) (lf 103916265447589) (lf 1957999) (lf 139652607549566)) (node (node (lf 11879456909) (lf 6789122476433113088020) (lf 11879456909) (lf 11879456909)) (lf 17114325179) (lf 8121147479) (lf 1008908582789791790)) (node (node (lf 499725) (lf 7969822198936891752496) (lf 499725) (lf 499725)) (lf 1712209) (lf 3457327) (lf 1026940574290968634)) (node (lf 12550791339) (lf 107598678076773038304280612) (lf 3408255) (lf 125359359737956))) (node (node (node (lf 1171591) (lf 1022435875017654328) (lf 1171591) (lf 1171591)) (lf 8120639541) (lf 17114718383) (lf 138553900974085)) (node (node (lf 810731505810817156) (lf 6936804515414115024916) (lf 810731505810817156) (lf 810731505810817156)) (lf 14161600707) (lf 2089211) (lf 1080983769014206510)) (node (node (lf 11208532131) (lf 1153040264479834172) (lf 11208532131) (lf 11208532131)) (lf 981902380672499858) (lf 3473729) (lf 119861130395734)) (node (lf 8707655931444491223180) (lf 9076870068535266394278) (lf 1144008872278605868) (lf 16913219704))) (node (node (node (lf 1646761) (lf 6936642381429482881036) (lf 1646761) (lf 1646761)) (lf 9224227824150620029082) (lf 9445818463007429755056) (lf 1008908582655574060)) (node (node (lf 3825410069) (lf 1153025968546758682) (lf 3825410069) (lf 3825410069)) (lf 7896134315035445444742) (lf 9445881521099734106302) (lf 981902378591240244)) (node (lf 10846892702916925472774) (lf 1126020317460381850) (lf 3424613) (lf 138554572898416)) (node (lf 3288719377) (lf 1080992019110232232) (lf 98964972961844) (lf 9372026978707803340900))) (node (node (node (lf 11745239183) (lf 6789194529629104635916) (lf 11745239183) (lf 11745239183)) (lf 139100906021037) (lf 1859763) (lf 1026943871886327852)) (node (node (lf 14698111123) (lf 7305766425083811184672) (lf 14698111123) (lf 14698111123)) (lf 13893214411) (lf 3260681) (lf 1026919679140855860)) (node (lf 15637749927) (lf 17248821465) (lf 3359091) (lf 1026940576170016854)) (node (lf 3557187603) (lf 1663147) (lf 126457528492134) (lf 1022405086275698708)))) (node (node (node (node (lf 106501) (lf 1022418281220735008) (lf 106501) (lf 106501)) (lf 9002857885867424759972) (lf 7584210991) (lf 16913268869)) (node (node (lf 1543675923) (lf 7969714097152671875092) (lf 1543675923) (lf 1543675923)) (lf 4228325425) (lf 17114783975) (lf 138552156733486)) (node (node (lf 1564833) (lf 7969840213335401267248) (lf 1564833) (lf 1564833)) (lf 132505178595533) (lf 3424565) (lf 138553096355898)) (node (lf 6862972516324592599178) (lf 9003074085041039229092) (lf 810742499852582956) (lf 16913268954))) (node (node (node (lf 79791760605869320014184452) (lf 1022435875420307518) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 12416622745) (lf 13577312605488510992464) (lf 1144046255673950320)) (node (node (lf 98966248267908) (lf 8560117993903508357140) (lf 98966248267908) (lf 98966248267908)) (lf 11953940559313576148996) (lf 141304224653501) (lf 123156980236334)) (node (lf 55528894341157) (lf 5973254165) (lf 3260743) (lf 131956026736752)) (node (lf 91277957943850287122169894) (lf 66527500755045) (lf 123156980342830) (lf 1080989269927788644))) (node (node (node (lf 10403029131) (lf 8559955859918876213260) (lf 10403029131) (lf 10403029131)) (lf 1548349) (lf 974899) (lf 9371873825534146887724)) (node (node (lf 10805780631) (lf 6789194540624220913696) (lf 10805780631) (lf 10805780631)) (lf 5436416071) (lf 141304224686305) (lf 1026940573888315444)) (node (lf 127005338427555) (lf 1843419) (lf 3408231) (lf 981902380336070734)) (node (lf 91882494582086001678942224) (lf 909355) (lf 123157785649210) (lf 9372026979807314968678))) (node (node (node (lf 2214731791) (lf 1153022669072302092) (lf 2214731791) (lf 2214731791)) (lf 138551150198956) (lf 8121131109) (lf 138553498894380)) (node (node (lf 981886983751221386) (lf 1153029267484344352) (lf 981886983751221386) (lf 981886983751221386)) (lf 14698537163) (lf 3277079) (lf 1080962874669400116)) (node (lf 12416589993) (lf 141302345441489) (lf 3375481) (lf 1144034166481862742)) (node (lf 12550840499) (lf 7584194605) (lf 16913105031) (lf 1022418280415428628)))) (node (node (node (node (lf 1155205) (lf 1022431475360464928) (lf 1155205) (lf 1155205)) (lf 16577257623) (lf 8523735087) (lf 139653010219134)) (node (node (lf 14161191059) (lf 7010501419716539875348) (lf 14161191059) (lf 14161191059)) (lf 3825606689) (lf 66527500640313) (lf 1135020367472607278)) (node (node (lf 1564823) (lf 1153049059767681072) (lf 1564823) (lf 1564823)) (lf 132505178579089) (lf 3391803) (lf 1080987068354396218)) (node (lf 90673421238059478307651620) (lf 1892455) (lf 123156845395973) (lf 1144039664308437092))) (node (node (node (lf 1253509) (lf 140751984681048) (lf 1253509) (lf 1253509)) (lf 94905178124558541550665754) (lf 141303419314385) (lf 139654889250942)) (node (node (lf 1253527) (lf 8560145015501272629268) (lf 1253527) (lf 1253527)) (lf 8412634141899923931268) (lf 1153060609606910140) (lf 1135039059170557998)) (node (lf 99517413499043) (lf 12618104419557713788998) (lf 3424597) (lf 15034056824)) (node (lf 7010555477762724118670) (lf 66527500738633) (lf 1144009971790233646) (lf 126458870562918))) (node (node (node (lf 13624369291) (lf 6493974566855176880140) (lf 13624369291) (lf 13624369291)) (lf 33539064504365) (lf 2023669) (lf 9371909854331165917228)) (node (node (lf 14563877013) (lf 7969786161343779700768) (lf 14563877013) (lf 14563877013)) (lf 13490512069) (lf 141304157569248) (lf 138553096306740)) (node (lf 3288670245) (lf 1843407) (lf 3457387) (lf 1080983771161690190)) (node (lf 797232803100295312) (lf 1941731) (lf 102263507845178) (lf 1022398488668962828))) (node (node (node (lf 3288473613) (lf 6493974567954688507918) (lf 3288473613) (lf 3288473613)) (lf 8523341883) (lf 7852564533) (lf 9372026947921477763116)) (node (node (lf 221205) (lf 1153040262600785952) (lf 221205) (lf 221205)) (lf 8707800064226900869260) (lf 3211559) (lf 119860459159610)) (node (lf 3154485291) (lf 843875) (lf 3473785) (lf 1144037465016746070)) (node (lf 12550824083) (lf 16175177933) (lf 138552827486294) (lf 1044959918052671508))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1022418280818081818) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 93091568025196665124454420) (lf 16980484301) (lf 14630715399)) (node (node (lf 9731956877) (lf 5903651739295679725588) (lf 9731956877) (lf 9731956877)) (lf 17114325179) (lf 2023543) (lf 1008905284254859310)) (node (node (lf 499745) (lf 6936804530807277813808) (lf 499745) (lf 499745)) (lf 14027448519) (lf 3522861) (lf 1008923976758116410)) (node (lf 12550774955) (lf 59930430971973) (lf 3416479) (lf 1135033564296691798))) (node (node (node (lf 188423) (lf 1044959919931719728) (lf 188423) (lf 188423)) (lf 1107989974287171734) (lf 16175194287) (lf 1144039658738401380)) (node (node (lf 7748434236364146507923) (lf 7969786154746709934100) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 13356277955) (lf 1040507) (lf 9371909855430677545006)) (node (node (lf 15100813457) (lf 1153029269094957112) (lf 15100813457) (lf 15100813457)) (lf 14430134419) (lf 3375425) (lf 119860593524814)) (node (lf 103915460010125) (lf 131407277777063) (lf 1080958477495304236) (lf 131956026048624))) (node (node (node (lf 1646737) (lf 6051198665889813790732) (lf 1646737) (lf 1646737)) (lf 103916399648923) (lf 8892402629997261095088) (lf 981883686356418604)) (node (node (lf 1677910037) (lf 6493974574551758274586) (lf 1677910037) (lf 1677910037)) (lf 56630687948871) (lf 1720444884832141374) (lf 123158993993780)) (node (lf 8412526037914533249156) (lf 123159866687640) (lf 3318163) (lf 126457528385638)) (node (lf 8781505959233624260750) (lf 1080992019110461640) (lf 123157383012404) (lf 139654889996414))) (node (node (node (lf 918828891447050372) (lf 8560009903114404757516) (lf 918828891447050372) (lf 918828891447050372)) (lf 499757) (lf 2023635) (lf 119858311135276)) (node (node (lf 3959644179) (lf 7969822190140798730272) (lf 3959644179) (lf 3959644179)) (lf 14564335817) (lf 3383707) (lf 123157382889524)) (node (lf 11342766245) (lf 2089175) (lf 3457393) (lf 1144037464479875150)) (node (lf 1466419) (lf 1958059) (lf 15034056837) (lf 1044959917515800588)))) (node (node (node (node (lf 1335443) (lf 1022407286104293408) (lf 1335443) (lf 1335443)) (lf 103916265447573) (lf 7584211047) (lf 125359359058020)) (node (node (lf 14026940557) (lf 6936696429023057936404) (lf 14026940557) (lf 14026940557)) (lf 1564847) (lf 8523800679) (lf 1135009372356165678)) (node (node (lf 10805797015) (lf 1153022671488221232) (lf 10805797015) (lf 10805797015)) (lf 62127843434569) (lf 3309873) (lf 1035947773545726010)) (node (lf 11745452171) (lf 107598678076771388835266596) (lf 3441023) (lf 126458871365734))) (node (node (node (lf 1237127) (lf 1044959920468590648) (lf 1237127) (lf 1237127)) (lf 8120639529) (lf 16040714415) (lf 138553901228134)) (node (node (lf 83572884127876) (lf 7010591491709087449108) (lf 83572884127876) (lf 83572884127876)) (lf 14161633475) (lf 2056411) (lf 119858445353006)) (node (node (lf 8338730055520019054755) (lf 7969885257028256448574) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 5973368853) (lf 3522881) (lf 123159665279062)) (node (lf 8707709974640019669132) (lf 9076870067985174806694) (lf 837765197128482862) (lf 139652607492216))) (node (node (node (lf 7379454317793767374980) (lf 7010429357724455305228) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 9224227824150619963546) (lf 974965) (lf 123158993928236)) (node (node (lf 5972959257) (lf 6493992592248802672672) (lf 5972959257) (lf 5972959257)) (lf 8486466154191170060422) (lf 141304359002353) (lf 1008923976355463220)) (node (lf 10847144904496058220550) (lf 15101288663) (lf 3457381) (lf 1144046260438679664)) (node (lf 7583703087) (lf 1080992018976014504) (lf 138550545784884) (lf 138553766903908))) (node (node (node (lf 13892968591) (lf 7010555458514021908492) (lf 13892968591) (lf 13892968591)) (lf 139100905971885) (lf 1728691) (lf 1035951071141085228)) (node (node (lf 12550627467) (lf 7674701306558673305632) (lf 12550627467) (lf 12550627467)) (lf 13758980291) (lf 3293449) (lf 9371972909123995729972)) (node (lf 11879653541) (lf 15101272225) (lf 3391859) (lf 1080983771698561110)) (node (lf 3959840803) (lf 9224444023323630321834) (lf 131955086631024) (lf 1022407285298987028)))) (node (node (node (node (lf 172037) (lf 1022421579755667488) (lf 172037) (lf 172037)) (lf 9002857885867424759956) (lf 8523735143) (lf 139653010145285)) (node (node (lf 3422773267) (lf 8560009907512451268628) (lf 3422773267) (lf 3422773267)) (lf 4228325409) (lf 2089207) (lf 1144026467216113710)) (node (node (lf 10403111055) (lf 7674701315354766327856) (lf 10403111055) (lf 10403111055)) (lf 123709085556937) (lf 3473717) (lf 1144034164602814522)) (node (lf 1417261) (lf 8707908163813707907236) (lf 837764097616855084) (lf 139653010899070))) (node (node (node (lf 1187975) (lf 1044959921273897028) (lf 1187975) (lf 1187975)) (lf 101716906541208) (lf 13577312605488510992432) (lf 1144046255808168048)) (node (node (lf 1237015) (lf 1153022669609173012) (lf 1237015) (lf 1237015)) (lf 125907840311491) (lf 1153060609606975724) (lf 138553498910766)) (node (lf 88253503491431971867082756) (lf 565269) (lf 3342663) (lf 14631403640)) (node (lf 91277957943849737030778894) (lf 66528037642343) (lf 123156979630087) (lf 125359358935140))) (node (node (node (lf 11476770955) (lf 1153002877862707212) (lf 11476770955) (lf 11476770955)) (lf 4094124085) (lf 811059) (lf 981902378054369324)) (node (node (lf 12416393367) (lf 7010555469509138186272) (lf 12416393367) (lf 12416393367)) (lf 5973286983) (lf 141304291885296) (lf 1035947773143072820)) (node (lf 15503515811) (lf 17114603735) (lf 3424615) (lf 123159933730894)) (node (lf 132503030849709) (lf 811051) (lf 123157785665594) (lf 1144040757646000230))) (node (node (node (lf 3288473615) (lf 1153025967607234572) (lf 3288473615) (lf 3288473615)) (lf 138551150149804) (lf 991349) (lf 1144037462198173740)) (node (node (lf 2214813717) (lf 7674737335355692335136) (lf 2214813717) (lf 2214813717)) (lf 114912724033677) (lf 3178789) (lf 9372026952319524274228)) (node (lf 15637815465) (lf 141302345441441) (lf 3408249) (lf 1035951073959657558)) (node (lf 1532083) (lf 7315693613) (lf 139651668025470) (lf 1022425976996937748)))) (node (node (node (node (lf 1220741) (lf 1022435873407041568) (lf 1220741) (lf 1220741)) (lf 855785096216887446) (lf 7449731119) (lf 1080989263820882020)) (node (node (lf 10403111059) (lf 1153011674492731412) (lf 10403111059) (lf 10403111059)) (lf 1441185969646010416) (lf 13872496543863466164312) (lf 9371873826633658515502)) (node (node (lf 855771900466610318) (lf 7674701319752812838968) (lf 855771900466610318) (lf 855771900466610318)) (lf 8265082710607389065360) (lf 3440955) (lf 123157785542714)) (node (lf 90673421238059478307651596) (lf 57731273252903) (lf 123156846125100) (lf 1080990369036763238))) (node (node (node (lf 1384581) (lf 140752723837016) (lf 1384581) (lf 1384581)) (lf 94905178124558541550600218) (lf 141303419314353) (lf 139654889267326)) (node (node (lf 14429659287) (lf 1153040261795479572) (lf 14429659287) (lf 14429659287)) (lf 1026930679425286276) (lf 1139548161054703804) (lf 9372026949020989390894)) (node (lf 125906229436579) (lf 12618104419557713788950) (lf 3359063) (lf 16913268940)) (node (lf 8781505959783715651750) (lf 66527500738601) (lf 837768495663366196) (lf 1144040764222718054))) (node (node (node (lf 7453250302387237781643) (lf 6789122472035066576908) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 4094124085) (lf 2007267) (lf 123159933452332)) (node (node (lf 12416458905) (lf 1153018272367902752) (lf 12416458905) (lf 12416458905)) (lf 14027399367) (lf 3162371) (lf 1144034164200161332)) (node (lf 3825541157) (lf 2089185) (lf 3285391) (lf 119860592836686)) (node (lf 1080961229026328744) (lf 1941707) (lf 138550948438074) (lf 1022401787203895308))) (node (node (node (lf 5435957261) (lf 6789122473134578204686) (lf 5435957261) (lf 5435957261)) (lf 8523341871) (lf 958517) (lf 1144008871808794668)) (node (node (lf 221197) (lf 6789194542823244169252) (lf 221197) (lf 221197)) (lf 1062963875027697804) (lf 3375405) (lf 123158994042938)) (node (lf 3959791659) (lf 1876195) (lf 3506553) (lf 8486529212276024311894)) (node (lf 1482805) (lf 16175177901) (lf 15034171525) (lf 1022401787874983958))))))
set_option maxRecDepth 524288 in
private def p15205 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x250e2008481096d24ee2b3849f0a7f14fc2ba48fb88060ae41c9489181c60d2a2c5c475076a12822c3c1790799161627984e28b07101c25b457b82ee0f322bcc541067915ce1a1849e8adb0dfc44844ed86fa13b22b4c4a71275159e24989aa89971074265455f883a23ea16fc03305bd154e1be89c8895b12b44c5454d8952250a1d0c37d074102d600e80b48a9702344ae423f895208fa1c5c37b071504e600c8138826f006409b42b580360ad205dc027017502e601380b8829f00a40a7414d80520532164c02b0591131e25384c687470df41d145018b0e140229dc5870a7515262c3854a89df162c277453f8b16154a29ac58b0a7d001e2af80068a63157c29a45198a621462283c5310a0d15162a4854487b315a41ec45478ad2159a29ec57b0af114562bd85148a7315ec29e45338af61532292c5250a6514de29285388a1f149429b44fb8a8e143a270c58509c1137e2c184de89e3160c27d445b8ae6116a277c56d08b500d6278803489d713bc01a44e989d600d2271c4e90069001e271800689c313840034993894e264a11dc4a9047508f6254823c848312a4120438d86f60e324d2c4ad137526261fe89a480cb0234032497786fe26220d5c187035525be217896e92eb12ac4ba4963883625da47cc4b111f1133600f8962815b007c056415b8062056a167c033059d0b4e01982d2859b00cc16642d180660b4225dc4ad09990516010814484a712c4129434d895e0d32097c4ab0975019e00e806681670e1409740af803e02ca038c01f015d00b60168070875f0e041d74959803e2562058c01f0161273600f80b4872b0dfc1ca439986fe0e621d6c38107590eae1c083aa828700840a14149804205220a3c021028d0aee01182ba8583008c16042bf80460afa125c4b104950936258824c849f12c41274251896209421cbc37f072d0e6e1bf839a897f12ac25f44bd895612f225cc4ab097112de25584b693830ffc4e049ad895e26b215ec0230579137e26f800693970fac0c9819108e20c9e19283270025047608e82209393105c1d141c1805a00c40e049c787ee04d40ce49c583ee0a144c84891870a0fac0a381ac9103107420b86ba81c30384094486390c60424448451b91da220418288ee86f3044c1bc45058ad214140ce44e789ce146a4e1c5690a09269600e802306320c0a284c9a50a11250e0c189428b5f09fc13e85ae937f04d44df420383d2080a2a7c2030a9e15a428b49c1803a00840eb8185035926fe23e837b07ee072c0be8263071a06742a6857b0a0526d60e589b4937b00ec01f81dc9377108c26649b9803a008422283e70359214600f801d004621541c48850936f255c29349b582fa06d24d9c5690a9d0e8620b83a089e7160c279456f8b0e15bc22d4939805e00c411445718af615c422d45138b0e144a276c493067a13b41d0411d823a0892313c02d038d18963128627009d034649c829e81930324068833e936307f40fd89848a8315ec2a045238a62148a2acc5690ab1131625384c508aa08ea1d2c37d074926be2478417098526b61f4846b069926ae16383a093530f244d3c175046d26962c58526933f12c41f0899e9347072c15149a185da0be24cfc1f704a1254e25884bb097a118c4a941f983f200d249bc4b107da06440c9893689cf139c27f455d8822130a1ecc55d07b126760fb896c933703ec1514999831a0fba4cbc1fb03fa26564c283ee931f263c2a044c9894e1322165c2cb0611264e20d84c8928312c44a04979832603bc1a3c28512f10d1625881f7050a09320f0c34500960d1a0efc1e1008a077a4c8c49b018608a24c7c57b0b1d2636253848f082e13124c5c291099926260b681670729156e273855b07b1261e0c3896b896207dc4b5498585e60bbc009498388e2260602e82af014a004a0d5c26d081206aa4bfc1d3086d25f62ab858e92f70e0c1c2801292f312c40fb825292ef12442614975880e12f24b9c4a7098925c61bf848108020e524b7c06f031a0a240e1496d8936030c11144cb894e132a2abc57b0aad150e0c181b4874b0b1c1d244ed8ab215a42a144cb82fa09fc0e584cb09da06d24b5c285049525a6191833c926b0f8c1ed89348987129c261493589020e52499c0e3046d14362b4850c91f7129c0c18281036e132c276c50d0ad216420fcc55f09d902860fc84710142088a032c01d034a019247cc1f5049523de0f982228613126449a42db85b623e416a88fa85b70b5c16d88f6860f00cc15582ed05990af61bf838305790b7e18482df05a20b3c18382a705f10b7e16e82df05f10c26184893292cf0bb41f74965806205ac02740ad813602b24b1c09b01b602b24b0c1850816257e17883ee92bb06940f2495b803a019227cc58509f10c5e18b804e92b3026405949578b16146a4aac4a7050210740c184c9128a08fa1c7c37b08fa0fdc1c7495387c2092a4a8c1f504350e4e1bf8392929f12bc178834c929b12ac20382f1097e11841a6452f8b260a8c272c4e50a5d252e0fb847092930adc0094947896207dc12549458b1a14762c3851c928707a411d494183ee0634125438f826a0e3a49fc2e5079924f623c822d094524ee0e5841d04fe0a7c26289398a4e16262c58588926f0d34194832b002524d61c0842b02b20eba499c2ab05a50f26021804903c90f1e1e3804d0791) (q (ReplayFast.packedGroup 6 0xa6137837f0702102407180df01220354410802907960ba4172881f06622062014c0e30122102413780df01aa2084232846d009205b404c80e3081209bc16980df012203544108147101e05b4408812b005205dc409881502be00641c0837f078e0b8c0cb87ed1072033409b84f709f20a540ed84f1087a133c0a6881d0dd207341d082d509d1024606f80e305a609bc2048443102a036c04880e1025220b406c83330fe9110e1bf838105c60ed411686e085c708b437140df81c60b4c136826f07c60dfc1c084090456037c2b6880f057a20842e3871b0f661b8c23a83b907121eec40c860f08860b8c3d0460f83d209541c084cf0f7e09f4150852b149a14a22e3c0e3081209bc06f82d3057a2084136837f076a1ed4411880b0e310af61bf838102f20f2c025823681c70b4c136826f04aa1024071860f057915b61bf838510810af616980e3057a09bc09087e7020a1f9424e87e281c70af440b82d304de102441280e3105e08b42e385c50ad9038e0ba89ff046e1ff402580e310761e8419a8836904b0fac1bf8385035a210441342bd902e0484169826d04de102400e81a7034a0af440682550c1d1ed61da83b70f69183e1bf845f096e183c1da83b70e321ed4405c4cf13f609f4405460f84560dfc1c0871b0f661b8c23a83b90f76133c3df827d03d2040c07d820513d60bde4ab8510857b0f8c1c088270c1e0ed41dc86e30f7608b417b8447104a012c15e460f86fe1b84307822d020603ec3fa8417100d205e137837f0702102440b83cb009608dc1c0837f078e117c25b843f05ed205e0bb8179009209bc17bca3d105603ec0568806857b0bdc15e414786fe0e140b981468f430dfc1c182be83b7011402481db02f204a4414446b82da08821f4c81707d211ac1c0834d0db61ebc3d08713131a1634147851d0a9a1aba20bc01f082d035606d80910252012406a846508da0e041c28223044a0a3c0ad40db807600f409440b181b6273204cc0b101320892406c82101f6040c2b6880d0ffa00e405647dd820604143ee4a3d820628f2413c82f053a209a51ec7f5105703ec081829d147920964128389105528f63f980ad10091f9e3f387e101f6040c3ef8a3d0fb91f9e08280ff0212200c51e87ec81bf1f9c06f803b0251293628a851d040a03f44f5480b87d211ac1bf83810e321b843d9898d0b1a14744f580e5069a1e323fdc0fb0206202c26687fa8adb03ec2b64a4b81e203b44bd484182e2051a41cc815101e08043f6483188be102425b4829904620c414e88288fcf024450b47c188be12da2b6c80d020604143fe87e7082f026c02a897a81230114048808b0ad90b4e136826f08be1024373871f05a61f0425b83810f7a0fa423584cf0f8a123c13e841712e6163428e89eb01ca0d343c942d386fe1edc1c087bd08620ecc1e382d307020dfc21883c70f7a1edc1d984db10810b4e1c087bd07060da41b3876505a61de416388389493120425f4a47882212244b94141890a0502153c2a7057d04b60968142948b02344ad424b83ee126411141fb83f606441254a43873605cc1c94a4188060adc1cd4a3f881606ba51ec0dd01590e2e23a838a93b7276c2c7414982e2052251dc285125128e613584ac889b0fec25e444b889a0f6c2254a3787fa0c64221456786fa159a25dc423097523be46d88ef052a239249dc41306fa0edc49d4a358772127a519c407097d28c6079824c929712c44a54a1d87ee08b409a8a1c945f0ecc207897e945b144c2bb4a2b92e60f5411d432f8a2a14f42b88205065e128a514c53d0ac9289e0e9819c840708b4101497f87ea25fa512c4d50b05288e208827d07b126de4db829e934305fc11d43138626268250dca1b0b2128860fa8951042a036c03845498a92158a2bfc57f0b1d287e1dc8a1d871a2874250438b87720e2a50ec5490aed286e2a38436828310140a04137840204da181c42b037d0bee18183df05f5259e15f82bb0806259a50cc01500fe138a27dc3e107da0bfa275c4850735075627584fb03a9285e06f8128942b0f6c1f282fe942702640384a11893210ac0ac83ac941f0a9421b84698a8e14b2113c409090612fa10fc22708d2087a051c0a308e128360f9847087230e441e74a0b813601c2262c58912ae1312504c5290a4e14742c484c487b312a422983d90a421644262445388a6115c503c973128a08ea502c1710289143e0fc803509ea143c05d8005059114ee29d85768aff14f425045458a8a15fa501c4ef0ae9280622a823a80eb01dc03a88da93ff036c107823693fb020c03c887c93f71f141da87b88a13142414f49f988ee11fc37c43a1891e26344be83a093ef14f42c749f58046007417e41eb81ba2732099c1eb0266081a4f9c1f713d127c620e897293df0f8412849ed815608124f1c1f7050e278c25d49eb83d2095c11e49e98506063412946718dca1ed409a867093cf122426349e582b208a225dc497050e12ea4f1c3e704a512e609a847d071912b624184b8885b125c21684ac84830f4412049e1890a11c24efc18507dd27761a1833e828305041ca49db8a7a128a4ecc51908b52576191895c93af0504202839a93ab09640bf823e93a710bc1f749d1830e092a4e7c18711f1272615482ba93770b0c19e49ab87620b0c1d5498b854e0b32035c18f00d6070a4aec3430679) (ReplayFast.packedGroup 6 0xa5c46e41398f161e04368865d0d4e0ee44df405d876e1f2202ac05d00aa0bfa06bc90d0532239a049c3e90126066a05fc53b093d024e2688401090209e4258826b04da0d5409c818d03ee0d1c05e80ef00da121c24d809312de02fa04fc7af0f4a27e41708774812710042408a4501260f14045809f02760e82049c4010902050c0dd81b1002202cc06b82bb0276024a036c37f08560fbc0e0816f03ca00ec01b806d038e0ea40aa898282df0f0c0b78394855f0abc19641c186fe10ac1f781c1037e022c1d48155073611c4011898082af25fc328413984da09ac2688401090209e4050c0a1017a121c24d849906ba02fe4fc87a50eea1eac17087ae817b0d1c07780eb03ee09b4135840109020dfc2588939129602fc008832d1322055c05e40a186fe0fb40c88249032605c420b80a1090e126c24c835d027110f60e7864485c3103c1db834300c6127c1708654827310f40b88023082e27e41b9837102720adc3d7846b016e087c08f8091005911ae3d2874f076e1dd41a18323067e151424f413982720bfc029895b023e00dc22fc0c100250286011819303ee12c449c894b05a60aa44e4832d014202444ad837109f5024e0f280931429091e237824706990ea604583a90729050e2408401082e15ec04f893482730aec06bca43079a0e4a05fc401090205c4011841706fe11c4051898105520fbc19680bf0442022c09c8934817f1204200841701ae050c11b8935017e04e4114441782e20134172841688a707dc12983ed0322064c1a6817108ce0cac1948023088724e4009443d92ee056a20bc14307291016245840f076e0e8c29f84a0874f0fd40cf432585f60bfc0118984817b07dc49c837f12960e9c19280210116004c1108229027602f21f4c35f09ad0f4e4bb8395127e0e6a1e8c40503460f161ca839b05ca15ea1d3c39507360b9449f858708d502f605e82368743071c04481e480c711dc03142e1945225fa10bc3550f6104fe09f894882e30e6c521814280cf0154033414592fe156c2b0409b83ea026a05dc48303f607d44e7824d013702ec04d8951140a085a05dc1f5144205140248171017505e60bc82e1079d0e460ac8499142208841d8822b09410e2e1d884368713063447c4385839e0bda1c1c3f70396067c1bac0f905450c5e18d831686770ee4190c57f148d0c7e0258179079d0bde20883f3148e0ee450d42e984c6072c0be89c685cf061c4a342e38612284416ec2e105990b5e20e81cf0a5e132212ec1e904ba2682000c2d700010b5623e8a1c85a712c44e541d584ae0752094c25902510b3e1e98452825b0dfc096413982da04e20c4c48b0b1505ce135818880bf0bcc02f40df82e6037a164c3f3071501e620c856680eb01e403a42bf810a27f206cc48f0aa502d606c80b4810f05d42a5405380a6021a15ec0d914150a9e16e82a6844f12144eb420385ba262a0f5c257039e07520edc4790405075613d89b7025507161e288fa837b09bc25641b384da261a0d3c34d08ce047204fc16f028500ae17383488007095c0d3400180560cec28780030002027a0d8c04d008e077421381e4811b02340a741a9884a0bb41fe83ee834f07a409582f7040905860b082ba834307141f381bc83371004524418991f2120c0bbc3e1097d059e2c984c882c313ec4b3409d81b201c4505809d0699053e02a895a80c7124c1a1893a80bf018c0c4805e829b16244b140a5858e0ed427640a3814a028a0a3c1a907c206c209cc3a702b6109c1e6413785ca0afa096c1f313c101660bc83ca80af015c02c83ee8117059c0964087810e256a027c01d0116013a095c25704f61532094c27d02fe1312071c26f044d03860cd83d10341037e172839081af05e40b88394800714c40fc800305910356190831f07fa0c02063c589098d025606380950171034e1d98746819f008400e81ae817701c410b403981a6284a014c40908be12fc014803906da20c204fc4f5017500e622f8409007212da048c045008608da01cc039005209bc1c083830122012c1ac82ce8097012c0268236812309bc01c8091005213541b88359057a03542b6837f0706065c04f880f1042206c0b080cf10220e7c09580df029e0cec27e880109f2035c09c82370712013415f8818819f05ac4ff83330fd9027e07182bd01aa027c19d8027019e133407040cf81aa0b5c067856d032e1f7400e81a5101a037c1cf810307020e143fc87f30fde1fc40418165086600640b5815b03660752071c0e3020613343fb409f825213343ee801d00aa04dc017809f12f504de08187e88253040c07d87eb12b21ffa071c0fb1011038608180fb01621faa06fc37f07021dfc3c283b90f0503563fd881e812300a41b988308073117c20484b700720dcc0144039812220541378105020603ec3f187f50072201a04cc4d5096d02460488099053a1f740d281030fe5024604c8091005209bc1bf838110461fb426a81090fc2069c0d288391026035437986ed07661bd206ac37f0702127440f8375103a10cc37583b50de10266048802904da09bc12a809910461344066880301fe1f840d2881301aa12740f5881e81ab0a541f4409984de03ec14e810501321f7c066c09b015d02660d28805007302b401c8416812302441378099003e203204cc82102061ff2048c02906fe0e0441884d5078d))) (q (ReplayFast.packedGroup 6 0xae449f849908560c24019831707aa01541c684130ec60584043804f01750e361fa897f141e158c082838c87130ec41db8a1106a30d543d2414583e610c4275839504320ae401c83c3079a0544147821e81470ecc1af809f049e0aec05f817f07ea10c426b8483146609540f9847700ba028c0a2821902620d440ce879d0a060d3c29e80f50f0105161af809f0766093c15d80bf095210c426b840702fe028c02e81f300720f0c1aa83f508ee1e743d2837b0289028e218822b02f20d543ce80a30f490516207848b01ba051419882eb074102fe21884d7090628cc203838903e611dc05f866a85770d7c21884d70906093c5198255080e0ecc04f81f308ee0aec1fa817f07b60f941ef83e90d660d3c3538323091a0d0c054849f026214142be40a989d60ac405443e984f610541bb846912fd0f7e1ef833487cb05fc1fa825507620e54098819d138614b41bb83df84f60f921edc2bb08620d7c1d9809f09ae120c1278a3304aa101c1ed83df07cb0d5435943df87720dec0bf83f5095211dc13d841501ba05144bf833105d6158c1d0851d14010f6e1aa879c85770d7c1c482ba849f0d7c12743c587620edc508874a86ef266c1bb43c389320564112433584560cd21c6c501074d0d461dc838c82f328440bc8308814728bc514818880bb0ec4508805c813f0d7c04f405580aa028a170c2b10cf20a9c1648309136619ec2be818881bf0ec41db8a110cf5027e0e981f30862135c241847701c6027c1e184b50cd6194405fc2f1069e1974191848d06860f1433c83d507b60ac405480df142219ec1a882e0815311dc1ca8219076202a405f43db85e20dc417c43d5869e083452084eb072a0ae42c3835105c50f161f983b9093e15f44d9854705920ac418982f90caa0c342098434878728cc32840f5891a15ca051c0a301e90e361fa838d0aa214cc2838565033a0f5421b43b386be003c1d4c3550e2d02fe05f833887430ee424f857d1366151c164843b05620c3417c414987ea04d41dc8149071a11542a743898862038c26b437782fe09644ea81d30a42255c4e18527074e0414151433583a605fc12c829f0a5a14a44e1851d074e03fc11f432f819a2282196c52112ae143429381b5053e0c7e0a5822b04410c0e23b832e84a30cd4252424784a2091a0d7c3df07da06ba0a3c021003a051a16ac48d13b90b0617682fe857b0ff44af4253850a06ea007c00f09a6135410b417582ea0772007c35f001d094619983371249091e4588331116506ee13489ce82ef04641114157890a04fa038c7cb076a1f4a007c00f130e003c0d98071001e06cc0c3875302ae18fc31e89b1048e1ec20abc28504a505261f98a1e81bb0fcc1dc80dd0591050e3e886ef045a09940dd40dd8a9210da007c00f0c7e18f403887b1012724dc1a3407181e61ec2036c3db07ca0be2007c06d0126050c007824d03bd003e0a4814302ae120c04d8a330022003c16086510e9e074c1338177122601c419880dd1229055e066815702ee093404f41bb815622b20bbc8a306660db448a4149828605240fa848302ee09420a4c14902af099c132864a8293050c4cf82bc828712d4135814902ae09141e489cd134e06ec0798142837722bc081833311c20ddc490415793e6077a0a4c255057a0914066815703761bdc3e687d9015604d4116889d029222ba0ddc0cd03a606ec08188a482af19e433e864b0cfe0ee4055822d117a0c7c45740bb8176040c0ab42bd93f212c412782bb057a1bdc3e686370c6a1f640558135045a082428b85191386160417481890d7e1f540c689e9070210ac4cb42bd83a60a141aa88cb0f5e1b7c1168909016203f445242bb86aa19aa157c5770a260812127c3550e7501b6049806d03361f6c15781df0d02099c12782890492033437d80ab1171093e0ef818d0512093a09fc403072604fc1ca42af8d02074c133828512210936141894084930a241c441bb91ae0af40dd41c185d60fba036c06d04d6135a0ddc8a511ae0ccc1bb891882af02ec07e88c682871b7c09dc22d0f5d04e64318103020a213a05dc88901f6222a05ac48d0686128a050c8c901fe03ec07e886d11aa02d4450409f828610f433e406d84ee12c4240840101420634144835503ee27cc036809e81431004240828506aa028204fc09f0f5d024e04984d107d1024e09d827905ce04ec04983e904f2250405d405d8772017205dc279128e07dc12680bb01e604e404f87d90fa219fc3eb81570df106c622e84be813f0d741ac87a50f56122c04f413984f212641f389f906e20d6408c8223045208ac025809102d60f3c0a783ab09f60b0c3a88139064612341a184a30a8a0cf209dc35f0275023e047814e827704ec10b415787e60ecc5178549097104ee049835509a21ebc268826b04da12d4259813a82ab0564181414383a6072c35f413b83ee27e413c837306da0dc41ae8359027608ac048815504920464075814f02ae05bc3d2848b028505be24c89e482af27e409c848d0686128c2be89c30a8e055c37b867d0f9a0ba435f415782721234258809f070212644a582af07de0bfc206815707721e720aac9f3068e04e40c98323091a0d0c01684a3023e15d405b8535067d04ee0fb8279027627cc08c82230496121c0a1c09f0dee19f43e687d5076a0b5209dc1df02720d0c06bc0d7052a) (q (ReplayFast.packedGroup 6 0x25b40a582bb045610140ec82cf050a0aec21881f7049a06340b780bd0cde05243d941d9852205bc37140b1805207dc3ca849b00720b9c24481d9138a0a144b6816b057602c411b808b007a0b4c126818d046602f426d86e50ce202ac44f42d384560b3a148c6490d0e0a442b442cf8da6197c354823584c615a20ecc0290f2a101c241826b03ee126c4e2828512d60d1401881bb03f60b4c152809a80531e5401482e70e1602fc3698039086206de26d82d4805300a4173870b027b1b4c05fc27d0912129c11681e904ae01ac181851f017d04b6035845b0ae2148c05fc58f145501ae1eb82ce805300e403582f500521c2a034c2670ad100a603580c305ce096c24487950d52060c20e8973141216442c6850d0a3a037c07280290456017e07d82a0805317fc300848303e612ac24d8225029606d40db81cb00d2197c02f826f00520854238813d064d01ae0f987950956126c01c80c3051e05bc47b82290456052c0ec80bf0e461c742ea871b00d61c641da81890a7e036205fc03904fa1e5a035c42702a608d424d81f3127202fc035812c83b307cc24d8795051e030c11488f7046a05bc24184070e160c4c173406b92ca0c9c0ec806a8627052c11587910bfe1e3c213825b131a16442c785930ab214f427280d903120a7c1d8878d039223ec223831d12c90bd60ee872304fe1a32173c0390f2d0b8613c827d03ba05bc3df42c98f8e09fc35b4233806212c41fe842713e606340a980eb0466265213dc4271331077613e827b0d7105a60b481dc8527096433a428d868622ca143c577016901761a1892c80730d94146829300ba1e4426080390f2a1b4c38580ab050e197c0e9842d13c6077c06688aa80bb0174149c4c1051a00e414987950e16101c51c429389820a3401c842d0f221e5407186a903be0b2413d829312350b5624185828583096c06f89eb0d0d0a3614682b9892e0a4c4d2428d899e0d943ca41a3834615ba145c70702861b0a043c3290656021c1f740d58082008c00e803b01aa27d2128c3fd062a0b02050c0b7051900e601c800f09ba11dc3c886d300ba1c2c143865f02921e34050828b031a251c24b80bc81431e4426e86d3045a02ac02e870b050e197c0e981df014202c412888a706860ae2050c32f01410b260e981cf0c850aee13682e68523099c1328648851b08ac47b4039801e1374241828d0f22096c24b81f301c6197c1fa817f05760a4416a822b11ee088401c814b02b20864164878e85ab1e440e983f506d20d9c3ab876b082602d4031857d0f1e151c1c58a108577197c0bf879103a607cc24b825b0d52077c13d841505260cb419a80df0576242447b83e901fa078401c849d11750b26098840f076e122c1d18a270a021552146c00f09ba0a3438542bb852625b202ec4770da6096c116805d0a32160405a82b986ce1daa143c1f7050e09b44e8428d851a05ca0a4c22d02910ade21483aa8563102401489de855f0a4c11041eb845a07aa152c02300420e6a0a4c263029109460258890849f0c8c16a4241830e0672119c46503ee0a141a380ef127203ac4bd420f80a60c2a0e2c345030e09da0d1c3d708ae08ea0cec0f3068d05e61d882b1072505c6163857882c305fc0e989d506ea0e9a0a1c22d0169003e1af800f06aa1eba043c18f0316004a007c35f001e021c26a8142828b0a3c0b7414386aa1eaa07ac0f70541037e13d8183047d02fe24281c4813f0b1c497408786be085a02ec22d010d001e00384f48067280c05a400f8766037c007835f0862135c019809f02c2067411681e904b605c4203814304e2066c02e80bf028a03d20a1c3b306be10c426b8033013e05840ce822d03d2096c0b88477030a0d540bc8481033602ac102820f0a32068c1e8858114820e74051814282f308b40f4825b017e1e720b8c1e9045a0ec4508824f069e08ca0b0c35f0766096c23b8171045a07a40f5816082e300cc1af819c82870d741ac82e30f1103d62b2897f08260d743b4405d80ba11dc170867906260fcc32a8413086e03742b285150a7a0944102401180220adc0b840a388ee03d204fc0df00660ecc1af843109ae11dc0078179055e08b412b80a304e2066c328809f0292050c48383c91399028e1af843109ae12ac1d980df02f20abc2048029030a095c0f4822d0e760f1405181450a3e14ac2b2872b054a104c07d8241086d0abe019835f0d9105e601983b306be1b2411681eb0d2d037e01983b306be10c426b800f03a6073c12d8179055e192c06f8271045a07a40cd80bf0cf10abe0e7817904b607240c2819d03d20d54107424f88ee0edc3c480ab055e02d2107c22d08ee02ac10285190b0208cc250848b041e1e92119c3b1076e28443d2420f851e05520cec3550dbd05e612d84770d1208b40f481618156081428c8581016a1a9c1a786b2816b11dc05a414588ee051205fc477017d051628a853d040a0ccc25240bf8156081428b85191366160416483310949028e21782f507dd027e02e843108ee08ac0bc874b091612842bb85130d92021e0f489ec80ab1234250403386be10c426b8483049e28cc12a84070766027c0f984ab001e0aec05f83f502fe028c1c48033028a04c40ce89c30a0e14b42b5837712fe09e420783510932013e0ac822080670dfc12a8431045608cc11a820d041e290427583950046) (ReplayFast.packedGroup 6 0x78405f827d09120014363872f090607cc1a18929051e1a4c20e809b12e625144ea406f800a1bfa02ec0b100de01cc1b084c109b2078402e877a817b001439f40b1800a02a43a040af86c201ca054c36500e5029e13f89f0813f122432786c70d2608b411a409d890604bc26d83fb097d026e20e827d091205fc2b481cb0252282411582a309fe0854098808781f20382039c0050e6501be1498720807303cc4f44033884e021a014c4a70259001601481e1000a00cc142807301360d0c04f80a700de24c413f86a90052078404d8343006600e4002809f014e01bc41f84070962063404e836a814f101c14281f705e20674079819303220d341b1846706520cac06a844280df01cc037827f0d5200e426d8033005212c44f9818d01d603bc30085ff12f606a41b5406f8072136c0198029000a01cc04d809f050a0aec1a18323091201bc369822d059d027e3ca819d01e6071204dc073091200cc142800500521b3c116809b0576196403486a313e603cc3b5409d85da274a039c039000a1ba411680290efa00cc1428477016a15dc28987c7080e0aec33b82630156082409a87970f7203cc240845280670014014807300661224061827d04fe0c8c1a1828b0d1a15d42c48535135e0cf438d82c3061100ce002802903c200e43be86e90e4600cc20381e904ae12a4116848d06860c8c23b80b50aee144c2b781db06f60df441e883302621ee43df84db09660f041ca4073800a00a40f0803900e612240618343013e027414586c30aea09942c480a712e61074346409d80e6001404f82f10052030c1a1848903c200e405f825b014e1a1c20e89730b1a147416080e5013a03ec1a68115065602bc07e8894814f0a3c49888351252136c0588270813f00a40398005027a122414580c70ae901ce0028029007211dc3be86e90e460c8c246822d04ae07a4143806b895214740d1403389b2078423b877d0dd21c8c1918343091a08b425481e9107a00ca002c005050a05cc035800500721e540ce818d059101ae00282850052078401c806b01e60d1413584d912620d0c3bd406b800a0a140b98794800b001424481f3007201cc1918343014e12ac203848300d609f413f85d70baa1a3404f82f105aa136c213808701da03c452582bd0316004c194836308e21c0c24c89630e3605c42c7409f800a01ac13e870a80d7029c2418407095601cc1a18323000a12240f9802903c200e4035870b05aa038c25f84db0c9a095404f868d083a05f40e5856912e608ac2c8858f0a1a150429e81b50146052c19f833d016e0e7c11284990e35027e17885d50bae0a3c2138835057a021c0c7818b01da004c194836308e21c0c24c871b05be027a035c0a7007206dc053807306860c8c0028489094e11dc071825b00d602a40608183083a25cc2628a090b1e16342ba85410ae2147405a80a303e2037c117823101f60a8c0e681cb067e0cf42d0859d0179030612d806b06860c8c24484a708ee16dc2d9864302fe279c2c7858d0b26150429e85710a3a139405a80a303e208fc117823101f60a8c0e8833f067a02f605c82d90b0902a605380a904b60bc425580730686001401481e1051e109c41a82bd02f6027411f85230b26279a054c0a700e60d0c1918005091200a401c806f04b61aa40c1841d12e628242c6851d01be03ec15181cb01c6197a037c427098e163c1b5854105da01bc18a89bb0615029e00280a704fa1c82053c721005207840028073068600e426c8931051e1224498811511fa1adc07d841d017a16344b94073800a12240f98029007211dc383827d013612ac203825b014e0bc416a80e309b619640bf80a90d46107403481cb12e608ac2c8858d0a1a14740da807301bd02a613e85fb0bf212241478427010e03944ea851f0a4614f42c98391131a1dda043c9ad010e0d32053c0290ed5026e014877a812b0a3c1c840058052078401c877d068600143e38285037619dc13386190c3a101c2418a3904d6136c126896b068a07ec35c819301d6026c0e5813f087e2452002c03903b2120c203800509b612da002c02900721df40ec8723091a0d0c19181f3000a09e40ee8797012a15d429a8363067e0cf43b380b7058e0b8204ac427095612340f98477016a028c1c8822b0f7e029c4fd818f06fe0af2002c02900721df40ec872301c619dc05486b90396025405a80050145025612d85770b021474272899b13a90016118822f045600e401481e10efa0764391879701c619dc05486b9039605fc178848d0686185c30d81f308ee0d8c00287670a16147c20f81b513aa01ce0a580e5034d00162a0853902fe096c191833f067a0b6403989d50a42255c4e185270546048c271803509e6149404a80b90672001408282b5070e067a039c0b701ca039c04e834d0172045423384f5044a07e4039812302d22372054c039005207843be81d90e461e5c071867705e212ac1a1828f084e20d415e818f013a275428f853d016a08ac053409d81f603f4478809d1175029e1478407090612fc24683430646186430e81f308ee028c1c883b10f7e27ec054813f0426030419580ed014d076601c87c682df0c54107825081871b3c05f8706817b096c28e80df0d6d00a61b08028816312bc21389608053126c01c84770f2a101c01481f7016210c426d8a390f2e122406189c5050a)))) (q (q (ReplayFast.packedGroup 6 0xce23f818e8023024c3e1879301421f14008871f0066114423f86e701c619cc038852306c20d8c2c980648067004438f80a10f8a1e4c3e1873d016228cc12a858305e2101c25786130c2202e437380e309b619cc0bf836106c61de43b28491005203640f385910b1a156428e823f01ca253c23380a5023a08ac2b480330d690296248814b0996025405286b481731e4c3e1873d016228cc12a80a10f8a004438f81e90052086a058c7930e7a02843e280110e3e1184003894f0dce03940f4825f047a148c2c980b8814b05643de4095892602c2049c79300221c7c13e83650f8900a61918491005101963b289630ef100e61d783ad05560b72008c039050a004202bc05700c9004606a80950ce61ad40e58093014a1f0c135801101220d1c0ba8a170326232c46b895b01f221ba008c0d50f8609ac37386b501421f1420e80950ce6072c0be8093014a184c30881f7068e25b40c981910ef2124405385911386143417481b50f6e1cf40a584810022117c10f40d581260d1205cc9930992131c4d78765083a12443de86b505961de2052c0a50d6a00e60fb80390f2502c620c83a4814b09fc3e280a186ca1e4a04bc47f0156081a04ac1b30f85024e079879280e305fc12c823a80df001c010801f0431014620c80a4800f084c003835f0009013e1da807880370bc400d83010636053a00dc2f105f1001e1098005000e120c10b40078426120c0378051000e00141a18068800f117424181e10426013c13e89e70b1e122429e809500a2001c20e85390b2214342398463093e128c1de83bf045608c400d814b0239001e3528343000e03c411740518482084a00dc27d0abe150c01281cd0536255404e809700a211640f78071002e006c19c407189d2138415980fd067101be0378213090601c4120878680e3120c037862d0c62084c027827d13ce163c29e85410b22143424484a703c20dec239846308ba0c8c05180a1016a093c2b880c9077a0efc147822b016e07c435d8881044a02e40c1814b09ea06d40e681f880df084c027827d13ce163c29e81e109060ed40518005048201a61aa8772809f084c0f08483009e01a40ed83b5135e163c29e80a304f501a6109809309121214241846308ba0a140dd806f0c5e01a42ba85890186029c05887d30466081412440698906084c142806f0c5e06ec049848903c21214231845d04821e1c1a180a3014202d407880710b1e08ac05382150161013e10984890906118c22e804f13ce163c29e809501aa0a140dd80a104821a9432d84cb063e01a206ac2130912013c4f3858f0a7a02540f0848308ba1a3c0bc8725018e09ea04ac47308c60252027c2130912120c239846304f209fc027868f07220564184857513220b0c29a895d0e11013e13c827f0426024c24484850906013c0dd80b10b1e028435283610d6102c624480c309861af406a83fd0161024e2418239046a03cc2fa85f3012508e6241823904a21c5213dc00506b21c22128c21309120784241827d098e163c29e827b0e920ed4051825084f7120c22e81e1042608e413e848904f60a3c34a81790e9a131c2c780c70e620d643ca427b84261224263858f09060284128c73104830d64002423986aa0014109423589061ce2037c9af0b1e14f42ab821303c2118c22e806f063e0622050c21306860c8c05040f18912030c4fb80f0845f108421586bc84370d843bc421584660882109c4830f86120c1aa87ac84231044264420f801e1372027c283049a0844231845d009d0816108822083170ff40c541e1890a120c3e781e100090286239845d0a8214f419f80a1094507ee0e7899a83c3121424183550f3503761f983b901b905360a6857483bb104c20a869e81bb10dc06e8565066214f407841db8e360d5438741d984fe0b5a0e8c489098507162c480a6837b0a6449141b790be042444641a9801e160a0d3c5190b0202d20d1c00f09b1063e13289ec81eb03d4102413f87fa04fa0c5c4b104f50046201801082f309fc1c240d9892203620b8c4ab056105be055800282d3125415b413786320bfc17d8a1505de04dc51b413f8632112209ec30d05fd04b620082a482470f041cb411582821e6a078c475146903b620481bc81d3061421381d7037d039e1db807881bf08e413840d9883625ca06ac41d08361a72058c2ed0161031e2108006818712242ae40bd928a291a058c425062a05bc15382f88153108424c800680e70d0c19184770a7214f40398338813b0a0420e8183140d01ce0bc80a280df0ed406c4007891a0d0c19185410a7a0cf44d580a2800b001c002824100e5001603780a900090176147892a800b01740028741017e1b1a02ec00701c602f2003c0a900ba001c13881f700e6001401c809c800f01cc00281f3000e0674079828507da0d3423389390bce24da057c12909fd001e058807306c2001432780050dfe01cc1b1848900ba0954002847704fa1cbc191802903e207bc1a1832304fa122400285e50bd21ca420d89630252163c2c685750a82147405a833f067a275411880b9058a03a4003409f845a122411a409d813e1d0204dc0d712410176002805d04ce193a02ec05d00e607dc04d82791461026e02e80af03c20014397834314750176037825b016202fc02e84c101360274324409b81620174057809a8183008400f821a8137) (q (ReplayFast.packedGroup 6 0x8dc116890e813b002400d803b007e078a038c02100460a941cc83f1071500460f4809c801300440f880710012122406785cf018209540e28568819f07c413f801100121224053859309ca163428e8071032e006c4de81cb003e007409680cf0b9203041358255039a0a8c08289d501ee2122067c01104ce07c413f801100121224053859107ee05f40e5859309ca270c1518105033d002603881f1002209fc0be8009014e16442c68593138614742728639025a18842e680c104d609542ee80b187062752004c639091e0fec09684ab00e207c413f801102fa065c20e801b0012002c310862b0b9a0fdc1c08421018209ac12a85dd032a07041ec40718022065c00d89bd03e2072c13f817d083a129c0108263013e02c42478639095604b41fd86210c560fdc0388135070210840c985dd1202240c175824307dd02c60f88011013e029c2c889c305d218e40968620802307c400880b107f6030406880db028e033c0e481870bba16fc244827f045a029c2c984e504ca0a7a06dc01103e202c406083fb003606442ca85a908ea12244de818881a300440f880c101a216542d481e90912097c04e40d183e2004405883fb028e007401081af0182008c06880db08820bf42e040db802207c422680b081a307c4140841d01b604aa058c5ab0c72051c1ff81c9019e03040c385cf02e2177a008c0110b5618e41ff825503e20074010848900de177c0c38269035a173c13f80a7039208b4068406f891209540f8841d003e007401080230502060c04e84c5141227c422881e703d215d42c685cf0a3a089c037823f0c4608ac15084a101f203dc0da401184aa00f402081f303fa09b405884d5069603542e281f103d20274244801081ab00fc01e8237003e008c2ee81ef0b7d02c6136825503e202c40e480d50bba16fc244822d04fe03444f840d58392035206dc52302cd03560f88183083a0a04504801f003a0a8c09080f2816300fc01e823707f6007401081ad137205ec1f383b1016203542e180df0b8103560f8841d0502282400f801d03d20274227848902020354055889901b604fc2f840d5803e048414e80d5040222aa080c00310ea040415040b183e217740e685bf091211d411680b1094107f62d481f1003626f40c881f30b2a11f41fd8489031308b4053858f0a7a06220f9c3fb04aa07c420e801b04de09ac4de81910b5e165c0c184c50aea07cc03785a90456122423a8189894206241d885a50842167c26a844483e3006c2d883550b69078600d803b007e09bc0f1814683a3006c01d801d004200fc205818703c606b2091c3f9024506d61d88851108d048e01080230245066605585c0832316ac09685a2822700840118403073503960c6828302a9017e208897e8037017c072801b00be044c0c885990036017c06f859a8227017c096801b0332044c0da822d007e00f411b801f008217642cb89c10bb60f3c1dc80ab116906d605f81d0822704b40e8801d004217242ca85c1030a270420581ad0322172c0e481130b7d066602f812d00360304135826f0b2e16640cc85a280bf006c0e8801d0042008c31c85f30b5606144e08a3f081606b431981c900be173c11382690c46177c089c27d05ed017e0e884c1003616ac4e084d70c7200f401f81ff03f9006e0e8801b0c72065c02f85df017e07842e7405f8036007401189f3036a017c19b88790202044c47a41b583a202962f984c109b2262426b405f8c7200f400f8041014a0d242fe8343117d006e02f80e5007e00f400d81ff046e04d400f8021004608b448283371135006e00d80e58be2181406fc407003a008c102401b803603042e080df049a16fa06fc1d1091209f4263858d0a3a2754072894d0b85006e23a81d10912006c2e0826b0ba609f40f984c700de163c115853d094206240f8401b81be06d42df89f3000a101c0cb80230036170a06fc19701be06660f9806f0456074413e8198836b0074011800505aa0dc417d419988ea074424484c70676163c29e84a103120ec40028a11131218a202fc12d03a218842f5848903321724060825504d617640f9827d00de131c115858d0b261474272805f13a906660968621007a00fc0ff822d046e065c01d801f003a0084011803f0156212c44d88b7033222840da82fa840b0bc418041f1876228442f641c5845607120e8c1d103e2081431e82d50bed08160f8803f007a074431d85d103fb08dc116801f004607e645b8337124d07c600781d10c3107be116824683a310b40e8863909a218420f0c275018107460078004839b176409685de838b07cc037419184da06420dac44103c9064e1bd855b09fe271a096c4810259030600381f3018106460c28409019d03ae07581fd13d1015e02b813e831f063c01883e307d60a24313818f88da27a407580ef12f505d61ee87c082e308b40ea40f381e62264082885681e7040c079416b86b20566002801081e7042443440a5814a0d8430440d5803e0074010889f10d6040446940a5850a0294126803d138a26740b5826b046d0296142899d045627140b5836703ee00f411b81bb000e030412a814b06c2029430685b1083a09fc0e58509136902e60e581d30b7102961ac80a4816307142ba40a586c2197a050c41b03a100e62158159007205c2049c27d04b901c609584e705d1019600883550f4d) (ReplayFast.packedGroup 6 0x163428e803b0ccd01e614082110b1a147409586da80d31ab400886d88017002c02ec35d02b1002e0ac805d001601740ac835500d21ec438a87730ec2096c13e80d90b2216342ac851d051e01e4334827513aa24ac1b980fb11d501e60c281d701d205540a580950f4501a60ac83550e2a05641aa87b100ba1dcc3b086b1092202e412d87ad092202742c984e50b1e16442ac89c30502016c03c800707f201a40a083950cd204c40e58087054501a61d883c100d101e63cd804f01521e8a034c0790f45016e140805a80bb05641af805c805b054c0df802d038d01760ac806902b2085c0ac805d06aa1c5202ec4d70922096c13e8355098e16442c7858d0b26270c29e851d09ca1eb43d4803b0cd2017405183b10772045202ec27300ba02e636e80710d6102262b1856b0a3a1404272803a805307a423f827d005101ae191806a81070a0405e80b880d711fc035405b81b2251405c402d80b6022408b80830059035e46188c1052a231204dc09b01ae23c414e891880d707a412b806a819f1b3405f8770810b054410f400d801a033c48d407d820601f203bc077119e057c46a4081810a020206ac4910986263c1a0407580ea035442c8109110d035607f80fd1089034e06980db1125034e08180d48103034c3a2407f810201fc44b40cf91be0a5c4874075820603ec0828842804f01d401340838372087a026c8ef0106033a00ec01d020a040c4244049809a012206fc04700860d22024c0490691036e084886481ab041442940d181aa0344085810d108903560838103020a2132068c8610212223a042c3b9076e1d0a041c29d0532247a040c103020a215203fc10910cd01f6041807e8043222c01088d480f701f4040807a80fb01ec042807d10c901d60408074804f009c03a4083853a0a64457407f914a0a5c450407782ba058c4684027810a01da012c027004a21ea03dc07f00f6020c438407f90ba01fc46d40cf92160a5c48b407580ea0afc44240cb83a6073c320407780ee220a018c00707021264506402f805e00c410f409793b2025a060c66d06aa198205cc183050208fa058c12f097a118c4f740af84fa25cc4a289ea814b0d0c078409d850227c200cc17f0822074c05783a6802b005400c81d301c101be03c897d12c50016002818e80ab00141194045800a055a020c005130900fe0028964802700140094039893200e201ec41103b900ee130816080570ff409b402388f2052200fc4890641000606580008037011c02283cc802f005c00a8844801b0034479829511d1003614e81bc8013239443f830511c5001600280090be5002e26982b880130014004863d0016001c089800d0c6601bc00280090c7a002c0038113001a0ae4319400d800a006c2dd81cf000a188c00d8431001200ec01f80410c720f3c0f1820f0139002e00d803b007e002c0f1800d000a002401e802b0bde007c2d380b9046e008c032402b83e2006c01d803f0016078c0068005001200f40e782370c72008e116820f121d007e00d803b007e002c0f1800503a2007a010c201119d007e13981468017002c006c0050b9d002e01e803f046e002c004863b045a0024002801f0046068c0fc400b807e00f411b80050036002c0108023001a188c1fc81230736056c22e802a801b001431c822d003616ec01f803d046e00342d583ff014a177c0608055137207240ea4055800a18e400d85bb014a177c095851f076202c429e8479045a0152060c00500dd02c61b385fc814b001425d806f89a61852006c01b0042065c0e58135137a23fa002c00d000a1842015c463055d0076445810910b90036006812d001200fc01e803b008218941a98602801b002400d800d0b7a0d4c2d8400d801a002431d83530c0900360378009003600f401d801f007e010400681e3137a262407682370bee17040cc8357045a0d2414685e2801b01bc00681cf039611d405883fb097a262400e826d0b31007623a800d039e072c05883fb00de0104096803f003a0f2c2108449096e001c4c4802b03320292015c009007a178406a83570055029623a80a500061702058c0210b4e07840d585cb0bb608b40b7401d801211144dc84230b590036037812d007a00fc00683fb131212dc0038237003a029611685c0803b007c0cc88a0801b0024006803f00820f3c04e8635003a0ed4314816906b60d5c166401d803e00744398109115102761dc891c80df003c004c06f025a00240f880cf0912036c2c8858d0b26270c28e84e504fe029430f80d1013a176c0f080c10306169c12a80b081a30294067801b007600fc00481e300de07c401081ab0b4e027c06885ca814b033c00d803b007e00240f1806f025a07c40108179014a07340d585a3013e03442e440a583e2033c0bc827f0912036c2c984e50b1a14742c889c300de04b400481eb0b92078406080a50b45036e05381f0819f00240f8806504fe0844037812d0c42006c01d803f0012078c0f880210b22270c06785dd035616a417485cd01a309ac06040cf801201940f8806f0b22164c272858d0a3a270c13f812b0b9a078406085a9014b09540b0409d891200240f885db0b9601c612f801080df002431981f1039e029431c809d00de16ac24480090c6607c420e8179013e029c31185cf0b22001c2a3807080df18e401e803f028e01bc2ef82690b9e))) (q (ReplayFast.packedGroup 6 0x37c1bc400182b2000c00381b300020d140028127024a043c08881f712d600a41f081b0800b0a140fb896b07c212fc22e80cd01a2053c0488176800305641b9800f02b2000c003805d06aa12d40d9801f051200044f9800500a60234033808f029e068401d80430122022c056804d00fa21f446c8021060a1b2a002c003000e056402e81b306aa003c00f800113e6033426a801d135200c40028065045a1b62002c37102320a2426a89a9005e03ac25a84b30496087c042808b02a607941e983250036020403f4001800601740ac800703660d54007801f051203ac0c68005096a12cc0e489f301de00440298067011e053c0e181a1004e00ec01b8043012201b404580ad00fa01dc00b815300260aa406f894b0136087406b80010a360a54004401791da0a54471401180060564003805d03660d54007801f13e603340e4828909aa004414a82990062005c048804b01ca0b442c3807f02ca00f41b683710232046c16d807b01a600940d0803f018a00d429b8310803f001c25a815909aa000c0ef801f00720914020805300ce023c0a7803b008602440568033009a01f443e88d711b209fc182869b045a1a0a020c00702b213540ef80cd003900e600f800702b213540ef8003007202ec0298959050a047a00fc00702b21354065801f0396199201ec1c9096a12cc26a83710236034c0d08433011601fc1e983c68077080c17c82f3060e011c4ad40398072041407d885a8073231c07f885c801f003c0ac403391aa040c4504031836e040c082884a805b0a140b940298452088c025803e803f032c356401180ea091409c400782b20d74003800d86be0562005c31912f20d1c1f384fb148a04fa003c00b000605641aa87610ee6182c00381f5002203ac14489e9037603bc3348739001a1ec430587a912c616442a3805f076201143cd83b90f59004600383550f621dcc24886b1014e164c272827f050a25e40dd866904ce072c265814b0ad20a8c48d822b148a087c43b811901f22332003c3550ee61d84003873905121b743d8849103ee093413b80110f52258c2c8858f0ab214f43d684790722039c3d1400786aa1ec43b984910d62029c2c7853d000e1b7200cc96301421dc2008c1d7084e04fa005c00b0006056400781f504a60d543b087730c16004426b800d0e7100464b185910a1a19a4133849108361ac413f89b50ad2052c11587ad050a087c11080b709321e8c03782c7093a0352006c42703ea27a4124828901d60634002818b00aa0104059820d0059002e0018159001609dc1aa86690dba1ec43d6809f049a1ac2005c187033a1b743d887610ee6258c2c7853d000f050c3d6400382b20d740ac835f02b2002c0018011001a00642558323003e0fec26a800706aa25d44a181750e2600ac386834300a2076c2108056803f0d543884011800605641d4800302b2002c008800d0032101c4b1858f0a8214f41aa871300c60d0c12780a303b603c405b83b10e1a25c4240819b00e6095405581030d82076410581450d1500661aa8700802305640018006801b0d54382400786aa1bf2001c15906be002c0ac800d06aa000c00381a90e75000e1aa800d0032000c00882d50e59004626a876e8007000c00683550032007c01482d5000e004439a4029892212ac26a896300ca163c1a1854112d20b1c018879e803f001c3ae8a250e4d00661aa800d0006038c00f80190956258c2c8858d0b26270c28e84e504fa00ec33380630079007e3aa8491007100461fd8098801b0d54006877513f2003c19184a90dbe1ebc0f4822d091a00cc28884ef06f6250c3ce400d86aa033c001801106aa007c36d86d90686096c13e84d5051e24c44958049126609c41b781d70019007e1aa801f092209f402780d8803f02fc3af401180220d543ba86df03d21ebc11681a70065004600183550022033c01480630686030c078858d0a3a007c138819b0182024c02d401f817e007a014c0290db5016e36d80a50da90166333879906f604d404b401180060d543aa8491002200e2027c06b0b1900a612f802880471b7c33580230f39006620886570e5a096c13e817f03a60fd400c84070112288c21c806105d604f201ec66300630c2417182ad006100e6208865304c205fc094827d141213fc4b989450075007e01c86d680231d7c365847904fa08b401c801f076e1d6a001c03d06aa000c35986ad0d421a6413e84d5092203642c6806b0d0a0b54348400386aa0044007873b05aa1b7c055847f0276000a008c355007a01e402c805b0b060b544ba894308ba095414080cf0922036403480110b22163c36d86d50ab2013c06386d680b70a0426a8065091227c4038859309ca1dbc36c825b00b6038c07d89a30cc901663ae84d50632289422682d51286117423182710056069409f844b084201b41728059079605b408e407986aa00f403c87350e5a0fec24884b700e2001c362407989aa1cd201ec03d06aa025403c86b3080e00f435786a10d320d0c4b180f10b1e1aac29e84810336028c03982550762042404381410032190203cc0790f5e06a40f580070dbd01e612d82810306282426284ff00f207ec041409586aa1a4439d825b0502060c01e81cf14120a8c39b80fb0105021e13e8a470b1e164c28a84e50d0a09f424481e908f208b407a80ae80f30a0403c821101c6) (q (ReplayFast.packedGroup 3 0x4440024009800e0004001825502b201740d9801112860d5400980170016160c2398009001e005402d86cc802b003c0e9841b002a1dc43b6848901b900560e983f50836129c24889630b22163c4d989c30a8e14542a0853d002a017c21c830f028602ac09983230f32181c02c8135071e271c1dd81ed04120384159818109be032450c400b8026005c39684910d8a002c39b40178eb21d7c3658755026a11ec11680ab016a28b410440138c8e199c329865708fe12241a1822d13b60062008c1590006001c000894306aa06cc3d7873b004600243d5400f80ca1b643b7848900170d0c0a6893c80130c64015800b029e) (ReplayFast.packedGroup 1 0x564002815906b2000c0168000800b0d64003400182d600340038003000200240d989530162)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15205 : (runProg 6 (evenMask 217) (s15205,get4 s15205 0) p15205).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.H4 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  intro h14 h32 h42 h46 h64 h78 h79 h91 h96 h106 h111 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u110 := (R u46 Z2348 46)
  have u45 := (R u46 (R u42 (R u14 Z2355 14) 42) 46)
  have u48 := (R u46 (R u42 (R u14 Z2361 14) 42) 46)
  have u38 := (R u46 (R u42 (R u14 Z2366 14) 42) 46)
  have u62 := (R u46 (R u42 (R u14 Z2367 14) 42) 46)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s15205 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6174,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1302,(R u117 Z2784 117),(R (R Z4624 u45 45) u48 48)⟩,⟨⟨(R u4 Z351 4),Z6937,(R u4 Z351 4),(R u4 Z351 4)⟩,Z1568,(R u121 Z2977 121),(R Z5192 u62 62)⟩,⟨⟨(R u14 Z663 14),Z7502,(R u14 Z663 14),(R u14 Z663 14)⟩,(R Z1975 u110 110),Z3528,(R Z5534 u45 45)⟩,⟨(R u53 Z1033 53),(R u121 (R u117 Z2544 117) 121),Z3864,Z5806⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z6342,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,(R u91 Z1389 91),(R u117 Z2833 117),(R Z4682 u124 124)⟩,⟨⟨(R u65 Z428 65),Z7107,(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R u32 Z1629 32) u64 64),(R Z3074 u64 64),(R Z5277 u45 45)⟩,⟨⟨Z758,Z7700,Z758,Z758⟩,Z2081,Z3594,(R (R Z5570 u48 48) u62 62)⟩,⟨Z1102,Z2634,(R Z4163 u48 48),(R (R Z5829 u45 45) u124 124)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z6710 u64 64),(R u68 Z167 68),(R u68 Z167 68)⟩,Z1472,Z2905,(R Z5065 u45 45)⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z7190,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,(R Z1763 u106 106),Z3211,(R Z5332 u45 45)⟩,⟨Z908,(R Z2214 u47 47),Z3719,(R (R Z5692 u38 38) u48 48)⟩,⟨Z1178,Z2693,(R Z4266 u38 38),(R (R Z5847 u48 48) u124 124)⟩⟩,⟨⟨⟨Z228,Z6783,Z228,Z228⟩,(R u14 Z1508 14),(R u121 Z2933 121),(R Z5166 u45 45)⟩,⟨⟨(R u68 Z590 68),Z7435,(R u68 Z590 68),(R u68 Z590 68)⟩,(R u68 Z1854 68),Z3319,(R Z5397 u48 48)⟩,⟨(R u4 Z986 4),(R u111 (R u79 Z2440 79) 111),Z3826,(R (R Z5730 u45 45) u62 62)⟩,⟨(R Z1232 u96 96),(R u117 Z2741 117),Z4418,Z5970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6266,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1314,(R u117 Z2788 117),(R (R Z4642 u45 45) u62 62)⟩,⟨⟨(R u68 Z366 68),Z7056,(R u68 Z366 68),(R u68 Z366 68)⟩,(R u79 Z1593 79),(R u57 Z3000 57),Z5207⟩,⟨⟨(R u46 (R u14 Z670 14) 46),Z7634,(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,(R u111 Z2014 111),Z3536,(R Z5557 u62 62)⟩,⟨(R u117 Z1059 117),Z2576,Z3880,Z5810⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z6490 u64 64),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,(R u91 Z1393 91),(R u117 Z2843 117),Z4694⟩,⟨⟨Z440,Z7116,Z440,Z440⟩,(R u65 Z1694 65),(R u57 (R u53 Z3123 53) 57),(R (R Z5285 u45 45) u48 48)⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z7736,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,(R u121 Z2126 121),Z3615,(R (R Z5656 u38 38) u48 48)⟩,⟨Z1123,Z2648,(R Z4178 u124 124),(R (R Z5833 u45 45) u62 62)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z6736,(R u68 Z171 68),(R u68 Z171 68)⟩,Z1481,Z2909,(R Z5081 u48 48)⟩,⟨⟨(R u4 Z554 4),Z7332,(R u4 Z554 4),(R u4 Z554 4)⟩,Z1787,(R (R Z3235 u47 47) u64 64),(R Z5362 u38 38)⟩,⟨Z916,(R (R Z2292 u106 106) u124 124),Z3763,(R (R Z5700 u38 38) u62 62)⟩,⟨Z1182,(R Z2714 u124 124),Z4290,Z5856⟩⟩,⟨⟨⟨Z281,(R Z6792 u64 64),Z281,Z281⟩,Z1531,(R u121 Z2938 121),(R (R Z5170 u45 45) u62 62)⟩,⟨⟨(R u14 Z607 14),(R Z7443 u64 64),(R u14 Z607 14),(R u14 Z607 14)⟩,(R u68 Z1864 68),Z3351,(R Z5402 u48 48)⟩,⟨(R u68 Z1002 68),(R u111 (R u79 Z2447 79) 111),Z3830,Z5742⟩,⟨(R u57 Z1242 57),(R u117 Z2747 117),(R (R Z4487 u38 38) u48 48),Z6102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6298,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1327,(R u53 Z2808 53),(R (R Z4662 u48 48) u124 124)⟩,⟨⟨(R u68 Z377 68),Z7073,(R u68 Z377 68),(R u68 Z377 68)⟩,(R u91 Z1597 91),(R u57 Z3011 57),(R (R Z5250 u38 38) u45 45)⟩,⟨⟨(R u79 Z734 79),Z7643,(R u79 Z734 79),(R u79 Z734 79)⟩,(R (R Z2056 u38 38) u48 48),Z3563,(R Z5562 u45 45)⟩,⟨(R u117 Z1067 117),Z2602,Z3884,(R (R Z5819 u45 45) u48 48)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z6530 u64 64),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R u32 Z1413 32),Z2859,(R Z4703 u62 62)⟩,⟨⟨(R Z490 u106 106),Z7120,(R Z490 u106 106),(R Z490 u106 106)⟩,Z1712,(R u121 (R u117 Z3149 117) 121),(R (R Z5290 u45 45) u62 62)⟩,⟨⟨Z864,(R Z7790 u64 64),Z864,Z864⟩,(R u46 (R u42 Z2147 42) 46),Z3620,(R (R Z5678 u38 38) u62 62)⟩,⟨Z1128,Z2666,(R Z4222 u45 45),(R (R Z5837 u45 45) u62 62)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z6740,(R u1 Z186 1),(R u1 Z186 1)⟩,Z1498,(R u57 Z2918 57),(R Z5137 u38 38)⟩,⟨⟨(R u4 Z566 4),Z7400,(R u4 Z566 4),(R u4 Z566 4)⟩,Z1816,Z3293,Z5389⟩,⟨(R u91 Z948 91),(R u111 Z2429 111),Z3783,(R (R Z5706 u38 38) u124 124)⟩,⟨(R u32 Z1196 32),(R u53 Z2725 53),Z4310,(R Z5861 u124 124)⟩⟩,⟨⟨⟨Z330,Z6823,Z330,Z330⟩,(R (R Z1547 u78 78) u96 96),(R u121 Z2945 121),(R Z5174 u48 48)⟩,⟨⟨(R u79 Z640 79),Z7456,(R u79 Z640 79),(R u79 Z640 79)⟩,(R u117 Z1905 117),Z3359,Z5408⟩,⟨(R u68 Z1010 68),(R u111 Z2488 111),Z3837,(R (R Z5793 u45 45) u124 124)⟩,⟨(R u57 Z1254 57),Z2753,(R (R Z4502 u38 38) u124 124),Z6118⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z6318,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,Z1338,(R u53 Z2818 53),(R Z4670 u48 48)⟩,⟨⟨(R u65 Z415 65),(R Z7081 u64 64),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u32 Z1614 32),(R u121 (R u91 Z3040 91) 121),(R Z5260 u45 45)⟩,⟨⟨(R u111 (R u79 Z744 79) 111),Z7655,(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,Z2070,Z3570,(R Z5566 u48 48)⟩,⟨Z1088,Z2610,(R Z4142 u38 38),(R (R Z5825 u45 45) u124 124)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z6646,(R u68 Z161 68),(R u68 Z161 68)⟩,Z1447,(R Z2883 u64 64),(R (R Z4722 u62 62) u124 124)⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z7128,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,Z1750,Z3206,(R Z5297 u48 48)⟩,⟨Z887,(R u42 Z2160 42),Z3696,(R (R (R Z5685 u38 38) u45 45) u62 62)⟩,⟨Z1161,Z2677,Z4238,(R Z5842 u48 48)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z6764,(R u65 Z208 65),(R u65 Z208 65)⟩,(R u32 Z1502 32),(R u57 Z2928 57),(R Z5158 u48 48)⟩,⟨⟨(R u68 Z583 68),Z7427,(R u68 Z583 68),(R u68 Z583 68)⟩,(R u4 Z1828 4),(R (R Z3313 u96 96) u124 124),(R Z5393 u45 45)⟩,⟨(R u91 Z961 91),(R u111 (R u79 Z2434 79) 111),Z3789,(R Z5726 u45 45)⟩,⟨Z1218,(R u53 Z2736 53),Z4398,(R Z5870 u124 124)⟩⟩,⟨⟨⟨(R u4 Z341 4),(R Z6862 u64 64),(R u4 Z341 4),(R u4 Z341 4)⟩,Z1553,(R u57 Z2950 57),Z5182⟩,⟨⟨(R u14 Z654 14),Z7469,(R u14 Z654 14),(R u14 Z654 14)⟩,(R Z1971 u110 110),Z3489,(R Z5416 u124 124)⟩,⟨(R u68 Z1016 68),(R Z2506 u110 110),Z3860,(R (R Z5799 u48 48) u124 124)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R u117 Z2780 117),(R Z4594 u48 48),Z6146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6234,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1310,(R u117 Z2785 117),(R Z4626 u45 45)⟩,⟨⟨(R u4 Z352 4),Z6940,(R u4 Z352 4),(R u4 Z352 4)⟩,(R u91 Z1590 91),(R u121 Z2979 121),Z5197⟩,⟨⟨(R u46 (R u14 Z665 14) 46),Z7503,(R u46 (R u14 Z665 14) 46),(R u46 (R u14 Z665 14) 46)⟩,(R Z1976 u110 110),Z3530,(R Z5535 u48 48)⟩,⟨(R u53 Z1038 53),(R u121 (R u117 Z2550 117) 121),Z3866,Z5807⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z6346 u64 64),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,(R u91 Z1390 91),(R u117 Z2834 117),(R Z4686 u62 62)⟩,⟨⟨(R u65 Z430 65),Z7108,(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R u32 Z1630 32) u64 64),(R Z3075 u64 64),(R Z5278 u48 48)⟩,⟨⟨(R u32 (R u14 Z772 14) 32),(R Z7704 u64 64),(R u32 (R u14 Z772 14) 32),(R u32 (R u14 Z772 14) 32)⟩,(R u57 (R u42 Z2086 42) 57),Z3596,(R Z5571 u48 48)⟩,⟨Z1113,Z2635,Z4166,(R (R Z5830 u45 45) u62 62)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z6732,(R u68 Z168 68),(R u68 Z168 68)⟩,Z1475,Z2906,(R Z5066 u48 48)⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z7191,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,Z1765,(R (R Z3232 u47 47) u64 64),(R Z5333 u48 48)⟩,⟨Z911,(R u42 Z2245 42),Z3721,(R Z5693 u38 38)⟩,⟨Z1179,Z2696,(R Z4282 u45 45),(R (R (R Z5850 u48 48) u62 62) u124 124)⟩⟩,⟨⟨⟨Z264,Z6784,Z264,Z264⟩,(R u32 Z1511 32),(R u121 Z2934 121),(R Z5167 u45 45)⟩,⟨⟨(R u68 Z592 68),Z7437,(R u68 Z592 68),(R u68 Z592 68)⟩,(R u68 Z1857 68),Z3323,(R Z5398 u48 48)⟩,⟨(R u4 Z987 4),(R u111 (R u79 Z2442 79) 111),Z3827,(R Z5731 u45 45)⟩,⟨(R Z1233 u96 96),(R u117 Z2742 117),(R Z4478 u38 38),Z5986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6274,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1319,(R u117 Z2789 117),(R (R Z4644 u45 45) u62 62)⟩,⟨⟨(R u68 Z371 68),Z7070,(R u68 Z371 68),(R u68 Z371 68)⟩,Z1594,(R u57 Z3001 57),(R Z5227 u45 45)⟩,⟨⟨(R u46 (R u14 Z671 14) 46),Z7637,(R u46 (R u14 Z671 14) 46),(R u46 (R u14 Z671 14) 46)⟩,Z2026,Z3539,(R (R Z5559 u45 45) u48 48)⟩,⟨(R u117 Z1062 117),Z2581,Z3881,Z5813⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z6502,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,Z1394,(R u117 Z2845 117),(R Z4698 u124 124)⟩,⟨⟨(R u42 (R u14 Z459 14) 42),(R Z7117 u64 64),(R u42 (R u14 Z459 14) 42),(R u42 (R u14 Z459 14) 42)⟩,(R u65 Z1698 65),(R u121 (R u117 Z3136 117) 121),(R Z5286 u45 45)⟩,⟨⟨(R u1 Z814 1),(R Z7740 u64 64),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u121 Z2128 121),Z3616,(R Z5662 u38 38)⟩,⟨Z1124,Z2660,(R Z4182 u62 62),(R Z5834 u45 45)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z6737,(R u68 Z172 68),(R u68 Z172 68)⟩,Z1495,Z2910,Z5087⟩,⟨⟨(R u4 Z555 4),Z7334,(R u4 Z555 4),(R u4 Z555 4)⟩,Z1808,(R Z3237 u47 47),(R Z5365 u45 45)⟩,⟨Z917,(R (R Z2294 u106 106) u124 124),Z3776,(R Z5701 u38 38)⟩,⟨(R u32 Z1184 32),(R Z2716 u124 124),Z4298,(R Z5858 u62 62)⟩⟩,⟨⟨⟨Z310,(R Z6805 u64 64),Z310,Z310⟩,Z1533,(R u121 Z2942 121),(R Z5171 u45 45)⟩,⟨⟨(R u79 Z637 79),Z7444,(R u79 Z637 79),(R u79 Z637 79)⟩,Z1871,Z3352,Z5404⟩,⟨(R u68 Z1004 68),(R u111 Z2448 111),Z3832,(R (R Z5789 u45 45) u48 48)⟩,⟨(R u57 Z1244 57),(R u117 Z2748 117),(R Z4490 u38 38),Z6106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z6302,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1331,(R u53 Z2809 53),(R (R Z4664 u48 48) u124 124)⟩,⟨⟨(R u68 Z379 68),Z7076,(R u68 Z379 68),(R u68 Z379 68)⟩,(R u91 (R u79 Z1598 79) 91),(R u57 Z3013 57),(R (R Z5251 u38 38) u48 48)⟩,⟨⟨(R u111 (R u79 Z735 79) 111),Z7644,(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,Z2058,Z3564,(R (R Z5563 u45 45) u124 124)⟩,⟨(R u117 Z1069 117),Z2607,Z3886,(R (R (R Z5820 u45 45) u48 48) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z6549,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R u91 Z1422 91),Z2878,(R Z4714 u62 62)⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z7123,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,(R u42 Z1720 42),Z3197,(R Z5291 u45 45)⟩,⟨Z869,(R u46 (R u42 Z2149 42) 46),Z3641,(R (R (R Z5680 u38 38) u45 45) u48 48)⟩,⟨Z1129,Z2667,(R Z4225 u48 48),(R Z5838 u48 48)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z6742,(R u65 Z202 65),(R u65 Z202 65)⟩,Z1499,(R u57 Z2920 57),(R Z5140 u45 45)⟩,⟨⟨(R u68 Z574 68),(R Z7410 u64 64),(R u68 Z574 68),(R u68 Z574 68)⟩,Z1817,Z3298,(R (R Z5390 u45 45) u48 48)⟩,⟨(R u91 Z954 91),(R u111 Z2430 111),Z3784,(R (R Z5707 u38 38) u62 62)⟩,⟨(R u32 Z1197 32),(R u53 Z2726 53),(R Z4374 u38 38),(R Z5864 u62 62)⟩⟩,⟨⟨⟨Z334,Z6827,Z334,Z334⟩,(R (R Z1549 u78 78) u96 96),Z2946,(R (R Z5175 u48 48) u124 124)⟩,⟨⟨(R u79 Z641 79),(R Z7460 u64 64),(R u79 Z641 79),(R u79 Z641 79)⟩,(R u117 Z1907 117),Z3422,(R Z5409 u124 124)⟩,⟨(R u68 Z1012 68),(R u111 Z2490 111),Z3841,(R (R Z5794 u45 45) u62 62)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R u53 Z2754 53),(R (R Z4506 u38 38) u62 62),Z6122⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z6322,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,Z1339,(R u53 Z2820 53),(R Z4671 u48 48)⟩,⟨⟨(R u65 Z418 65),Z7084,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u32 Z1617 32),(R u121 (R u91 Z3041 91) 121),(R Z5265 u124 124)⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R Z7659 u64 64),(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,Z2071,Z3589,(R Z5567 u48 48)⟩,⟨Z1097,Z2611,(R Z4158 u45 45),(R (R Z5826 u45 45) u62 62)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z6682,(R u68 Z164 68),(R u68 Z164 68)⟩,Z1469,(R Z2885 u64 64),(R Z4726 u124 124)⟩,⟨⟨(R Z515 u15 15),Z7140,(R Z515 u15 15),(R Z515 u15 15)⟩,(R Z1760 u106 106),(R Z3207 u110 110),(R Z5305 u62 62)⟩,⟨Z894,Z2198,Z3708,(R (R Z5686 u38 38) u45 45)⟩,⟨Z1162,Z2679,(R Z4246 u62 62),(R Z5843 u48 48)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z6767,(R u65 Z212 65),(R u65 Z212 65)⟩,(R u32 (R u14 Z1503 14) 32),(R u57 Z2929 57),(R Z5163 u62 62)⟩,⟨⟨(R u68 Z586 68),Z7428,(R u68 Z586 68),(R u68 Z586 68)⟩,(R u4 Z1836 4),(R (R Z3315 u96 96) u124 124),(R (R Z5394 u45 45) u124 124)⟩,⟨Z966,(R u111 Z2435 111),Z3801,(R Z5727 u45 45)⟩,⟨Z1221,(R u117 Z2737 117),Z4406,(R Z5871 u62 62)⟩⟩,⟨⟨⟨(R u4 Z345 4),Z6902,(R u4 Z345 4),(R u4 Z345 4)⟩,(R u32 Z1555 32),(R u57 (R u42 Z2954 42) 57),Z5186⟩,⟨⟨(R u46 (R u14 Z656 14) 46),Z7474,(R u46 (R u14 Z656 14) 46),(R u46 (R u14 Z656 14) 46)⟩,(R Z1972 u110 110),Z3498,(R Z5417 u62 62)⟩,⟨Z1023,(R u57 (R u53 Z2512 53) 57),Z3861,(R (R Z5800 u48 48) u62 62)⟩,⟨(R u121 Z1279 121),(R u117 Z2781 117),(R Z4596 u48 48),Z6150⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z6246,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1311,(R u117 Z2786 117),(R (R Z4638 u45 45) u124 124)⟩,⟨⟨(R u4 Z353 4),Z6976,(R u4 Z353 4),(R u4 Z353 4)⟩,(R u91 (R u79 Z1591 79) 91),(R u121 Z2981 121),(R Z5200 u45 45)⟩,⟨⟨(R u46 (R u14 Z667 14) 46),Z7514,(R u46 (R u14 Z667 14) 46),(R u46 (R u14 Z667 14) 46)⟩,Z1984,Z3531,(R Z5551 u45 45)⟩,⟨(R u117 Z1053 117),(R u121 (R u117 Z2551 117) 121),Z3868,(R Z5808 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z6358,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,(R u91 Z1391 91),(R u117 Z2835 117),Z4690⟩,⟨⟨(R u65 Z431 65),Z7109,(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R u32 Z1632 32) u64 64),(R Z3078 u64 64),(R Z5283 u62 62)⟩,⟨⟨(R u79 Z791 79),Z7707,(R u79 Z791 79),(R u79 Z791 79)⟩,(R u121 Z2123 121),Z3613,(R Z5582 u62 62)⟩,⟨Z1116,Z2639,Z4170,(R Z5831 u45 45)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z6733,(R u68 Z169 68),(R u68 Z169 68)⟩,Z1476,Z2907,Z5072⟩,⟨⟨Z546,Z7193,Z546,Z546⟩,Z1776,(R Z3233 u64 64),(R (R Z5355 u38 38) u45 45)⟩,⟨Z913,(R (R Z2289 u106 106) u124 124),Z3722,(R (R Z5695 u38 38) u124 124)⟩,⟨Z1180,Z2704,(R Z4286 u48 48),(R (R Z5851 u48 48) u124 124)⟩⟩,⟨⟨⟨(R Z275 u78 78),Z6787,(R Z275 u78 78),(R Z275 u78 78)⟩,(R u32 (R u14 Z1512 14) 32),(R u121 Z2936 121),(R Z5168 u45 45)⟩,⟨⟨Z599,Z7438,Z599,Z599⟩,(R u68 Z1860 68),Z3339,(R Z5399 u48 48)⟩,⟨(R u4 Z989 4),(R u111 (R u79 Z2443 79) 111),Z3828,(R (R Z5735 u48 48) u124 124)⟩,⟨(R Z1234 u96 96),(R u117 Z2744 117),(R (R Z4485 u38 38) u48 48),Z6010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6286,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1325,Z2806,(R Z4646 u45 45)⟩,⟨⟨(R u68 Z372 68),Z7071,(R u68 Z372 68),(R u68 Z372 68)⟩,(R u79 Z1595 79),(R u57 Z3002 57),(R Z5228 u48 48)⟩,⟨⟨(R u46 (R u14 Z672 14) 46),Z7638,(R u46 (R u14 Z672 14) 46),(R u46 (R u14 Z672 14) 46)⟩,Z2030,Z3540,(R Z5560 u45 45)⟩,⟨(R u117 Z1064 117),Z2582,Z3882,(R (R Z5817 u45 45) u48 48)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z6514,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,(R u32 Z1407 32),(R u117 Z2847 117),(R Z4701 u62 62)⟩,⟨⟨(R Z487 u78 78),Z7118,(R Z487 u78 78),(R Z487 u78 78)⟩,(R u65 Z1700 65),(R u121 (R u117 Z3142 117) 121),(R Z5288 u45 45)⟩,⟨⟨(R u65 Z840 65),(R Z7762 u64 64),(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z2131 u106 106),Z3617,(R (R Z5672 u38 38) u45 45)⟩,⟨Z1125,Z2661,Z4186,(R (R (R Z5835 u45 45) u62 62) u124 124)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z6738,(R u68 Z173 68),(R u68 Z173 68)⟩,Z1496,Z2911,(R Z5108 u48 48)⟩,⟨⟨(R u4 Z560 4),(R Z7369 u64 64),(R u4 Z560 4),(R u4 Z560 4)⟩,Z1813,Z3259,(R Z5382 u45 45)⟩,⟨(R Z938 u27 27),(R Z2346 u110 110),Z3778,(R (R Z5703 u38 38) u62 62)⟩,⟨(R u32 Z1190 32),(R Z2717 u124 124),(R Z4302 u124 124),Z5859⟩⟩,⟨⟨⟨(R u79 Z315 79),Z6818,(R u79 Z315 79),(R u79 Z315 79)⟩,Z1535,(R u121 Z2943 121),(R Z5172 u48 48)⟩,⟨⟨(R u79 Z638 79),Z7454,(R u79 Z638 79),(R u79 Z638 79)⟩,(R u117 Z1900 117),Z3355,(R Z5405 u124 124)⟩,⟨(R u68 Z1006 68),(R u111 Z2486 111),Z3833,(R Z5790 u45 45)⟩,⟨(R u57 Z1245 57),(R u117 Z2751 117),(R Z4494 u38 38),Z6110⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z6306,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,Z1336,(R u53 Z2810 53),(R (R Z4666 u48 48) u62 62)⟩,⟨⟨(R u1 Z389 1),Z7077,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u32 Z1611 32),(R u121 Z3036 121),(R (R Z5256 u38 38) u62 62)⟩,⟨⟨(R u111 (R u79 Z741 79) 111),Z7647,(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,Z2059,Z3566,(R (R Z5564 u45 45) u62 62)⟩,⟨Z1070,Z2608,Z4126,(R (R (R Z5821 u45 45) u48 48) u62 62)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z6582,(R u4 Z158 4),(R u4 Z158 4)⟩,(R u91 Z1423 91),(R Z2880 u64 64),Z4718⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z7126,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,(R Z1735 u38 38),Z3199,(R (R Z5295 u48 48) u124 124)⟩,⟨Z882,(R u42 Z2151 42),Z3647,(R (R Z5683 u38 38) u45 45)⟩,⟨Z1151,Z2668,(R Z4226 u48 48),(R Z5839 u48 48)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z6746,(R u65 Z206 65),(R u65 Z206 65)⟩,Z1500,(R u57 Z2922 57),Z5147⟩,⟨⟨(R u68 Z577 68),Z7423,(R u68 Z577 68),(R u68 Z577 68)⟩,(R u4 Z1825 4),Z3304,(R Z5391 u45 45)⟩,⟨Z956,(R u111 (R u79 Z2431 79) 111),Z3786,(R Z5717 u45 45)⟩,⟨Z1205,(R u53 Z2729 53),(R Z4394 u48 48),Z5865⟩⟩,⟨⟨⟨(R u4 Z339 4),(R Z6838 u64 64),(R u4 Z339 4),(R u4 Z339 4)⟩,(R (R Z1550 u78 78) u96 96),(R u57 Z2948 57),(R (R Z5176 u48 48) u62 62)⟩,⟨⟨(R Z650 u78 78),(R Z7467 u64 64),(R Z650 u78 78),(R Z650 u78 78)⟩,(R u117 Z1911 117),Z3427,(R Z5412 u124 124)⟩,⟨(R u68 Z1013 68),Z2497,Z3858,(R Z5795 u45 45)⟩,⟨(R u121 Z1268 121),(R u53 Z2757 53),(R (R Z4508 u38 38) u62 62),Z6126⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z6326,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,(R u91 Z1387 91),(R u53 Z2821 53),(R Z4672 u48 48)⟩,⟨⟨(R u65 Z422 65),Z7086,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u32 Z1623 32),Z3072,(R Z5266 u62 62)⟩,⟨⟨(R u111 (R u79 Z750 79) 111),(R Z7687 u64 64),(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,Z2072,Z3591,(R Z5568 u48 48)⟩,⟨Z1098,Z2613,(R Z4161 u48 48),(R Z5827 u45 45)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z6685 u64 64),(R u68 Z165 68),(R u68 Z165 68)⟩,Z1470,Z2902,(R Z4730 u62 62)⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z7143,(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,Z1761,(R Z3208 u110 110),(R Z5308 u62 62)⟩,⟨Z895,(R Z2210 u47 47),Z3710,(R (R (R Z5690 u38 38) u48 48) u124 124)⟩,⟨Z1176,Z2680,Z4250,(R (R Z5844 u48 48) u124 124)⟩⟩,⟨⟨⟨(R u65 Z219 65),Z6781,(R u65 Z219 65),(R u65 Z219 65)⟩,Z1505,(R u121 Z2930 121),Z5164⟩,⟨⟨(R u68 Z587 68),Z7429,(R u68 Z587 68),(R u68 Z587 68)⟩,(R u68 Z1848 68),(R (R Z3316 u96 96) u124 124),(R (R Z5395 u45 45) u62 62)⟩,⟨(R u4 Z982 4),(R u111 (R u79 Z2436 79) 111),Z3806,(R Z5728 u45 45)⟩,⟨(R Z1229 u96 96),(R u117 Z2738 117),(R Z4410 u124 124),Z5958⟩⟩,⟨⟨⟨(R u4 Z346 4),Z6934,(R u4 Z346 4),(R u4 Z346 4)⟩,(R u32 Z1557 32),(R u57 Z2955 57),Z5189⟩,⟨⟨(R u46 (R u14 Z659 14) 46),(R Z7482 u64 64),(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,Z1973,Z3500,(R (R Z5524 u38 38) u45 45)⟩,⟨(R u53 Z1027 53),(R u57 (R u53 Z2518 53) 57),Z3862,(R Z5801 u48 48)⟩,⟨(R u121 Z1280 121),(R u117 Z2782 117),(R Z4614 u62 62),Z6162⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z6250,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1313,(R u117 Z2787 117),(R (R Z4639 u45 45) u124 124)⟩,⟨⟨(R u68 Z361 68),Z7053,(R u68 Z361 68),(R u68 Z361 68)⟩,(R u91 Z1592 91),Z2999,(R Z5201 u48 48)⟩,⟨⟨(R u46 (R u14 Z668 14) 46),Z7633,(R u46 (R u14 Z668 14) 46),(R u46 (R u14 Z668 14) 46)⟩,(R u111 Z2008 111),Z3534,(R Z5552 u48 48)⟩,⟨(R u117 Z1058 117),Z2572,Z3875,(R Z5809 u62 62)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z6486,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,(R u91 Z1392 91),(R u117 Z2836 117),Z4692⟩,⟨⟨Z436,Z7113,Z436,Z436⟩,(R u65 Z1689 65),(R u57 (R u53 Z3116 53) 57),Z5284⟩,⟨⟨(R u79 Z793 79),(R Z7711 u64 64),(R u79 Z793 79),(R u79 Z793 79)⟩,(R u121 Z2125 121),Z3614,(R (R Z5655 u38 38) u45 45)⟩,⟨Z1119,Z2646,Z4174,(R (R Z5832 u45 45) u124 124)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z6734,(R u68 Z170 68),(R u68 Z170 68)⟩,Z1479,Z2908,(R Z5080 u45 45)⟩,⟨⟨(R u4 Z548 4),Z7295,(R u4 Z548 4),(R u4 Z548 4)⟩,Z1782,(R (R Z3234 u47 47) u64 64),(R (R Z5356 u38 38) u48 48)⟩,⟨Z914,(R (R Z2291 u106 106) u124 124),Z3756,(R (R Z5699 u38 38) u124 124)⟩,⟨Z1181,(R Z2713 u124 124),(R Z4288 u48 48),(R (R Z5852 u48 48) u62 62)⟩⟩,⟨⟨⟨(R Z279 u78 78),Z6791,(R Z279 u78 78),(R Z279 u78 78)⟩,(R u32 (R u14 Z1514 14) 32),(R u121 Z2937 121),(R (R Z5169 u45 45) u124 124)⟩,⟨⟨(R u14 Z605 14),Z7439,(R u14 Z605 14),(R u14 Z605 14)⟩,(R u68 Z1862 68),Z3341,(R (R Z5400 u48 48) u124 124)⟩,⟨(R u68 Z999 68),(R u111 (R u79 Z2446 79) 111),Z3829,(R Z5737 u48 48)⟩,⟨Z1235,(R u117 Z2745 117),(R (R Z4486 u38 38) u48 48),Z6022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6294,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1326,(R u53 Z2807 53),(R Z4652 u48 48)⟩,⟨⟨(R u68 Z373 68),Z7072,(R u68 Z373 68),(R u68 Z373 68)⟩,(R u91 (R u79 Z1596 79) 91),(R u57 Z3010 57),(R Z5233 u62 62)⟩,⟨⟨(R u79 Z732 79),(R Z7642 u64 64),(R u79 Z732 79),(R u79 Z732 79)⟩,Z2036,Z3550,(R Z5561 u45 45)⟩,⟨(R u117 Z1065 117),Z2585,Z3883,(R (R Z5818 u45 45) u48 48)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z6526,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R u32 Z1412 32),(R u117 Z2848 117),(R Z4702 u62 62)⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z7119,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,(R u65 Z1703 65),(R u121 (R u117 Z3148 117) 121),(R (R Z5289 u45 45) u124 124)⟩,⟨⟨Z859,Z7777,Z859,Z859⟩,(R u42 Z2140 42),Z3619,(R (R Z5673 u38 38) u48 48)⟩,⟨Z1127,Z2665,Z4198,(R (R Z5836 u45 45) u124 124)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z6739,(R u68 Z174 68),(R u68 Z174 68)⟩,Z1497,(R u57 Z2914 57),(R (R Z5131 u38 38) u48 48)⟩,⟨⟨(R u4 Z564 4),Z7399,(R u4 Z564 4),(R u4 Z564 4)⟩,Z1815,Z3292,(R Z5383 u48 48)⟩,⟨(R Z941 u27 27),(R u111 Z2428 111),Z3780,(R Z5704 u38 38)⟩,⟨(R u32 Z1191 32),(R Z2718 u124 124),(R Z4306 u62 62),(R (R Z5860 u62 62) u124 124)⟩⟩,⟨⟨⟨(R u79 Z327 79),Z6820,(R u79 Z327 79),(R u79 Z327 79)⟩,Z1544,(R u121 Z2944 121),(R Z5173 u48 48)⟩,⟨⟨(R u79 Z639 79),Z7455,(R u79 Z639 79),(R u79 Z639 79)⟩,(R u117 Z1903 117),Z3357,Z5407⟩,⟨(R u68 Z1008 68),(R u111 Z2487 111),Z3835,(R Z5792 u45 45)⟩,⟨(R u57 Z1253 57),(R u117 Z2752 117),(R Z4498 u38 38),Z6114⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z6314,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,Z1337,(R u53 Z2817 53),(R Z4669 u48 48)⟩,⟨⟨(R u1 Z404 1),Z7080,(R u1 Z404 1),(R u1 Z404 1)⟩,(R u32 Z1612 32),(R u121 (R u91 Z3038 91) 121),(R Z5257 u38 38)⟩,⟨⟨(R u79 Z742 79),Z7654,(R u79 Z742 79),(R u79 Z742 79)⟩,Z2067,Z3568,(R Z5565 u45 45)⟩,⟨Z1076,Z2609,Z4134,(R (R Z5822 u45 45) u48 48)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z6622,(R u68 Z160 68),(R u68 Z160 68)⟩,(R (R Z1446 u96 96) u124 124),(R Z2881 u64 64),Z4720⟩,⟨⟨Z493,(R Z7127 u64 64),Z493,Z493⟩,Z1744,(R Z3205 u110 110),(R (R Z5296 u48 48) u62 62)⟩,⟨Z885,(R u46 (R u42 Z2154 42) 46),Z3651,(R (R (R Z5684 u38 38) u45 45) u124 124)⟩,⟨Z1155,Z2671,(R Z4227 u48 48),(R (R Z5840 u48 48) u124 124)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z6747 u64 64),(R u65 Z207 65),(R u65 Z207 65)⟩,(R u32 Z1501 32),(R u57 Z2927 57),(R Z5157 u45 45)⟩,⟨⟨(R u68 Z580 68),Z7425,(R u68 Z580 68),(R u68 Z580 68)⟩,(R u4 Z1827 4),(R (R Z3312 u96 96) u124 124),(R Z5392 u45 45)⟩,⟨(R u91 Z958 91),(R u111 Z2433 111),Z3787,(R (R Z5725 u45 45) u48 48)⟩,⟨Z1212,(R u53 Z2732 53),(R Z4396 u48 48),(R Z5867 u124 124)⟩⟩,⟨⟨⟨(R u4 Z340 4),(R Z6855 u64 64),(R u4 Z340 4),(R u4 Z340 4)⟩,(R (R Z1552 u78 78) u96 96),(R u57 (R u42 Z2949 42) 57),(R Z5177 u48 48)⟩,⟨⟨(R u14 Z653 14),Z7468,(R u14 Z653 14),(R u14 Z653 14)⟩,Z1963,Z3488,Z5414⟩,⟨(R u68 Z1015 68),Z2499,Z3859,(R Z5797 u48 48)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u53 Z2760 53),(R Z4510 u38 38),Z6142⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z6330,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,(R u91 Z1388 91),(R u53 Z2822 53),Z4678⟩,⟨⟨(R u65 Z424 65),(R Z7094 u64 64),(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R u32 Z1628 32) u64 64),(R Z3073 u64 64),Z5267⟩,⟨⟨(R u79 Z752 79),Z7699,(R u79 Z752 79),(R u79 Z752 79)⟩,Z2078,Z3593,(R (R Z5569 u48 48) u124 124)⟩,⟨Z1100,Z2623,(R Z4162 u48 48),(R Z5828 u45 45)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z6686 u64 64),(R u68 Z166 68),(R u68 Z166 68)⟩,Z1471,Z2903,(R Z4732 u62 62)⟩,⟨⟨(R u91 Z529 91),(R Z7166 u64 64),(R u91 Z529 91),(R u91 Z529 91)⟩,(R Z1762 u106 106),(R Z3209 u110 110),Z5309⟩,⟨Z899,(R Z2212 u47 47),Z3716,(R (R (R Z5691 u38 38) u48 48) u62 62)⟩,⟨Z1177,Z2681,Z4258,(R Z5846 u48 48)⟩⟩,⟨⟨⟨Z225,Z6782,Z225,Z225⟩,(R u14 Z1506 14),(R u121 Z2932 121),(R (R Z5165 u45 45) u48 48)⟩,⟨⟨(R u68 Z589 68),(R Z7433 u64 64),(R u68 Z589 68),(R u68 Z589 68)⟩,(R u68 Z1851 68),Z3317,(R Z5396 u45 45)⟩,⟨(R u4 Z984 4),(R u111 (R u79 Z2437 79) 111),Z3823,(R (R Z5729 u45 45) u124 124)⟩,⟨(R Z1230 u96 96),(R u117 Z2740 117),(R Z4414 u62 62),Z5966⟩⟩,⟨⟨⟨(R u4 Z347 4),Z6935,(R u4 Z347 4),(R u4 Z347 4)⟩,(R u32 Z1562 32),(R u57 (R u42 Z2956 42) 57),(R Z5191 u124 124)⟩,⟨⟨(R u46 (R u14 Z661 14) 46),Z7501,(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,(R Z1974 u110 110),Z3527,(R (R Z5525 u38 38) u48 48)⟩,⟨(R u53 Z1032 53),(R u121 (R u117 Z2538 117) 121),Z3863,Z5802⟩,⟨Z1288,(R u117 Z2783 117),(R (R Z4622 u45 45) u48 48),Z6170⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15205 ok15205)
