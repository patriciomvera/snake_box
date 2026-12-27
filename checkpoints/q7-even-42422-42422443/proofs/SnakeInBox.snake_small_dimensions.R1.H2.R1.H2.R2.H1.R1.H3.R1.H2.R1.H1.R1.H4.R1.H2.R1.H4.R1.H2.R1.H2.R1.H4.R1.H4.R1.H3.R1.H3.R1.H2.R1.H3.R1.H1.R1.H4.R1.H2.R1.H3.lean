import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s28393 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342663) (lf 8117540273311982485564) (lf 90117)) (node (lf 96218610196643) (lf 95665833754670) (lf 96218610196643) (lf 96218610196643)) (node (lf 1515697) (lf 1022413882503069718) (lf 1515697) (lf 1515697)) (node (lf 128108608413863) (lf 936830091722489876) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1646737) (lf 3506559) (lf 1646737) (lf 1646737)) (node (lf 97318390243469) (lf 12214452278) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980291) (lf 1130517866685792292) (lf 13758980291) (lf 13758980291)) (node (lf 8523751535) (lf 8191183113528157863958) (lf 8523751535) (lf 8523751535))) (node (node (lf 10403111059) (lf 12483354682) (lf 10403111059) (lf 10403111059)) (node (lf 3959857203) (lf 963882478765523020) (lf 3959857203) (lf 3959857203)) (node (lf 14698569875) (lf 1022438074980466758) (lf 14698569875) (lf 14698569875)) (node (lf 2023641) (lf 846773490995822624) (lf 2023641) (lf 2023641))) (node (node (lf 12684845205) (lf 8043564137036567134252) (lf 12684845205) (lf 12684845205)) (node (lf 101717107974297) (lf 125352782299236) (lf 101717107974297) (lf 101717107974297)) (node (lf 6376087639) (lf 8191210129628363997196) (lf 6376087639) (lf 6376087639)) (node (lf 3211543) (lf 8560226089090658467876) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1204359) (lf 3473755) (lf 8191291225207982391364) (lf 1204359)) (node (lf 3825541159) (lf 95665834033198) (lf 3825541159) (lf 3825541159)) (node (lf 11953940561512800755716) (lf 137999044313114) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 13282160193960214593576) (lf 8191147083631627206676) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 11476787339) (lf 963864887183458348) (lf 11476787339) (lf 11476787339)) (node (lf 34637904994347) (lf 1026920779055136822) (lf 34637904994347) (lf 34637904994347)) (node (lf 114912724082829) (lf 1022420481317765168) (lf 114912724082829) (lf 114912724082829)) (node (lf 13577312604388730732592) (lf 8191327228716233981974) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10256777027746147745798) (lf 119855827861582) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 33538661720085) (lf 117656066375758) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441649815) (lf 1044959922616074328) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007675) (lf 882808885621522464) (lf 1007675) (lf 1007675))) (node (node (lf 14966546583) (lf 837764097147093036) (lf 14966546583) (lf 14966546583)) (node (lf 94905178124557991190806554) (lf 1022420478901846028) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6376071201) (lf 8191029986742780477454) (lf 6376071201) (lf 6376071201)) (node (lf 3195173) (lf 8191210143922015158310) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1351813) (lf 3228009) (lf 1351813) (lf 1351813)) (node (lf 15637815465) (lf 112162266251316) (lf 15637815465) (lf 15637815465)) (node (lf 127008023060679) (lf 138000520839200) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958125) (lf 8191345242015231868948) (lf 1958125) (lf 1958125))) (node (node (lf 9961593089371192508422) (lf 963865986695086126) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 97318524510351) (lf 102263037739066) (lf 97318524510351) (lf 97318524510351)) (node (lf 52232238784583) (lf 1022435875017654328) (lf 52232238784583) (lf 52232238784583)) (node (lf 2056439) (lf 8191102050933888303130) (lf 2056439) (lf 2056439))) (node (node (lf 3825410069) (lf 1089648) (lf 3825410069) (lf 3825410069)) (node (lf 9002857884217955877012) (lf 126458467762266) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384921) (lf 7674521151578461880332) (lf 14564384921) (lf 14564384921)) (node (lf 3227907) (lf 990899676335603744) (lf 3227907) (lf 3227907))) (node (node (lf 2617548835) (lf 11543740460) (lf 2617548835) (lf 2617548835)) (node (lf 12685107381) (lf 1022413881966198798) (lf 12685107381) (lf 12685107381)) (node (lf 1859779) (lf 7010555459613533536270) (lf 1859779) (lf 1859779)) (node (lf 3211569) (lf 8117459201921619902512) (lf 3211569) (lf 3211569)))) (node (node (node (lf 204817) (lf 3252619) (lf 204817) (lf 204817)) (node (lf 12550758563) (lf 963869283820683316) (lf 12550758563) (lf 12550758563)) (node (lf 7047094345) (lf 124809334456352) (lf 7047094345) (lf 7047094345)) (node (lf 7584194661) (lf 8191093041535610290198) (lf 7584194661) (lf 7584194661))) (node (node (lf 9731956877) (lf 98964368424967) (lf 9731956877) (lf 9731956877)) (node (lf 62125695688749) (lf 102263038017594) (lf 62125695688749) (lf 62125695688749)) (node (lf 7583965201) (lf 1022425979815510078) (lf 7583965201) (lf 7583965201)) (node (lf 2007221) (lf 747687700647411744) (lf 2007221) (lf 2007221))) (node (node (lf 1270064574753816586) (lf 125353252077668) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 135802505322647) (lf 8486529212276024311894) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610379350171) (lf 999876089398689804) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244301) (lf 1044957166320730144) (lf 3244301) (lf 3244301))) (node (node (lf 125905692565667) (lf 8412526041208705155118) (lf 125905692565667) (lf 125905692565667)) (node (lf 12819325103) (lf 1022420479438716948) (lf 12819325103) (lf 12819325103)) (node (lf 9003074085041039229092) (lf 675621310113693716) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3391803) (lf 8191210153817619808312) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548871) (lf 3408207) (lf 8560289152679581302844) (lf 548871)) (node (lf 100617059360931) (lf 11677859886) (lf 100617059360931) (lf 100617059360931)) (node (lf 97322144410151951708749891) (lf 1022424877619511318) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9076870068535266394278) (lf 1044916484389994516) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7379454317793767374980) (lf 783720902088310828) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 130304007577741) (lf 117659958689846) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698504331) (lf 1022413883576811558) (lf 14698504331) (lf 14698504331)) (node (lf 7449927759) (lf 7674701301061115166742) (lf 7449927759) (lf 7449927759))) (node (node (lf 7748434236364146507923) (lf 102263507894330) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170915) (lf 112158508449868) (lf 12148170915) (lf 12148170915)) (node (lf 65427317907527) (lf 1022435876628267088) (lf 65427317907527) (lf 65427317907527)) (node (lf 2007273) (lf 936845484885409824) (lf 2007273) (lf 2007273))) (node (node (lf 14832607387) (lf 810742496161595436) (lf 14832607387) (lf 14832607387)) (node (lf 1515703) (lf 124805710831654) (lf 1515703) (lf 1515703)) (node (lf 8523604055) (lf 8117459182130410602508) (lf 8523604055) (lf 8523604055)) (node (lf 3326231) (lf 6789194543922755797030) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335435) (lf 3408225) (lf 8191327255104513048646) (lf 1335435)) (node (lf 7046766629) (lf 100067638165556) (lf 7046766629) (lf 7046766629)) (node (lf 8412634141899923931268) (lf 1022420479841370138) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241481) (lf 8560117993903508357140) (lf 15638241481) (lf 15638241481))) (node (node (lf 9887652990688889487364) (lf 94566926499884) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 61026184060967) (lf 100064014762038) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912724033677) (lf 1130517867491098672) (lf 114912724033677) (lf 114912724033677)) (node (lf 958515) (lf 792718200034033690) (lf 958515) (lf 958515))) (node (node (lf 14429659287) (lf 8322138117) (lf 14429659287) (lf 14429659287)) (node (lf 103915996995749) (lf 125352647884878) (lf 103915996995749) (lf 103915996995749)) (node (lf 135804116066455) (lf 1130531064583618652) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020088513050675347548) (lf 990895278289027104) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12819030159) (lf 8486421102795223040044) (lf 12819030159) (lf 12819030159)) (node (lf 9224227824150619963546) (lf 1022431474018287628) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241787937) (lf 747675606019473422) (lf 6241787937) (lf 6241787937)) (node (lf 3162407) (lf 7674674293757002055728) (lf 3162407) (lf 3162407)))) (node (node (node (lf 188423) (lf 3391851) (lf 188423) (lf 188423)) (node (lf 3154485291) (lf 12080234548) (lf 3154485291) (lf 3154485291)) (node (lf 8486466154191170060422) (lf 138001326243872) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941675) (lf 8559982887014198624278) (lf 1941675) (lf 1941675))) (node (node (lf 783705509597364358) (lf 95665833492487) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 105015240155279) (lf 126456320278586) (lf 105015240155279) (lf 105015240155279)) (node (lf 100949364644900102929465414) (lf 1044959920468590648) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2056419) (lf 8117396139432208695322) (lf 2056419) (lf 2056419))) (node (node (lf 5973155865) (lf 1015815) (lf 5973155865) (lf 5973155865)) (node (lf 34638441930775) (lf 15301738596) (lf 34638441930775) (lf 34638441930775)) (node (lf 52233044189259) (lf 8191048000041778364428) (lf 52233044189259) (lf 52233044189259)) (node (lf 3416479) (lf 990900775847247904) (lf 3416479) (lf 3416479))) (node (node (lf 12013838499) (lf 963864886713696300) (lf 12013838499) (lf 12013838499)) (node (lf 1548461) (lf 1022425976594284558) (lf 1548461) (lf 1548461)) (node (lf 57731139018789) (lf 7674674275065304383502) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326257) (lf 8117504237917893689392) (lf 3326257) (lf 3326257)))) (node (node (node (lf 598057) (lf 3375485) (lf 598057) (lf 598057)) (node (lf 26941055131661) (lf 981883683269722164) (lf 26941055131661) (lf 26941055131661)) (node (lf 14564270279) (lf 138003608223776) (lf 14564270279) (lf 14564270279)) (node (lf 8389501029) (lf 7674593214670058078230) (lf 8389501029) (lf 8389501029))) (node (node (lf 14026940557) (lf 837769595174993974) (lf 14026940557) (lf 14026940557)) (node (lf 11215841098488869093392) (lf 981896874993238092) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 114912656949392) (lf 1130524465500487742) (lf 114912656949392) (lf 114912656949392)) (node (lf 8523800663) (lf 936838887815544864) (lf 8523800663) (lf 8523800663))) (node (node (lf 1269899) (lf 126452293746693) (lf 1269899) (lf 1269899)) (node (lf 9076653869361651925142) (lf 117656066588758) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675162) (lf 8117315066942334484492) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162383) (lf 7674638258362913259556) (lf 3162383) (lf 3162383))) (node (node (lf 125906229502117) (lf 819750797209681966) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564847) (lf 1130517865612050452) (lf 1564847) (lf 1564847)) (node (lf 1892455) (lf 7969669061156398088212) (lf 1892455) (lf 1892455)) (node (lf 3309887) (lf 8191291218610912624696) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 286739) (lf 3244369) (lf 8117504245614475083838) (lf 286739)) (node (lf 6715398561535624495238) (lf 981880384600621102) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13624729795) (lf 1022435872735952918) (lf 13624729795) (lf 13624729795)) (node (lf 1908841) (lf 8191102047635353419796) (lf 1908841) (lf 1908841))) (node (node (lf 2885787659) (lf 810742494416699399) (lf 2885787659) (lf 2885787659)) (node (lf 6936768500368374268044) (lf 12214730806) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388872717) (lf 1022424878693253158) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449731119) (lf 7674737329858134196246) (lf 7449731119) (lf 7449731119))) (node (node (lf 10182836929063844724740) (lf 13691314252) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12282388627) (lf 15301640270) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038389123694614) (lf 999913473130086480) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1908953) (lf 1044931877552914464) (lf 1908953) (lf 1908953))) (node (node (lf 14832607373) (lf 810742499382820908) (lf 14832607373) (lf 14832607373)) (node (lf 1515701) (lf 1022399588180606988) (lf 1515701) (lf 1515701)) (node (lf 69825364451407) (lf 8560226075896518934540) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277083) (lf 6936804525309719674918) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597603) (lf 3391845) (lf 8560262142076933308496) (lf 1597603)) (node (lf 11342766245) (lf 7527109350565335220276) (lf 11342766245) (lf 11342766245)) (node (lf 1630279) (lf 1022435873004388378) (lf 1630279) (lf 1630279)) (node (lf 893027) (lf 8191201126827155750932) (lf 893027) (lf 893027))) (node (node (lf 11610988683) (lf 819750798618968110) (lf 11610988683) (lf 11610988683)) (node (lf 34637770711055) (lf 8412634134196832010298) (lf 34637770711055) (lf 34637770711055)) (node (lf 130305886822541) (lf 1022439173015715888) (lf 130305886822541) (lf 130305886822541)) (node (lf 974899) (lf 891797393312579610) (lf 974899) (lf 974899))) (node (node (lf 14429905047) (lf 14362386518) (lf 14429905047) (lf 14429905047)) (node (lf 101716973625493) (lf 8456634446) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076770979996205891734) (lf 7674485122781442850828) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 114852565098911132447113276) (lf 891817184522125344) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 104463940632718) (lf 1026915279751987244) (lf 104463940632718) (lf 104463940632718)) (node (lf 33539064504365) (lf 1022439170599796748) (lf 33539064504365) (lf 33539064504365)) (node (lf 1585318752055590944) (lf 855761998686978062) (lf 1585318752055590944) (lf 1585318752055590944)) (node (lf 3309863) (lf 7674692308155511570480) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1237127) (lf 3375473) (lf 1237127) (lf 1237127)) (node (lf 3959775243) (lf 98964502855732) (lf 3959775243) (lf 3959775243)) (node (lf 4899528773) (lf 138001863180320) (lf 4899528773) (lf 4899528773)) (node (lf 1958059) (lf 855766396733489174) (lf 1958059) (lf 1958059))) (node (node (lf 3288473615) (lf 95666572345390) (lf 3288473615) (lf 3288473615)) (node (lf 131403384938639) (lf 8043744288718243676218) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712209) (lf 1022431477239513148) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 8191210137324945391642) (lf 1859763) (lf 1859763))) (node (node (lf 12416393365) (lf 1032199) (lf 12416393365) (lf 12416393365)) (node (lf 101717107957911) (lf 15436054630) (lf 101717107957911) (lf 101717107957911)) (node (lf 50033349713947) (lf 828739301008474124) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178761) (lf 990906273405468704) (lf 3178761) (lf 3178761))) (node (node (lf 8338730055520019054755) (lf 1035922480617537580) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 69823216705591) (lf 1022438071222370318) (lf 69823216705591) (lf 69823216705591)) (node (lf 130307766132933) (lf 8117423154432903200782) (lf 130307766132933) (lf 130307766132933)) (node (lf 3424567) (lf 8191327243009885143088) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1384583) (lf 3473789) (lf 1384583) (lf 1384583)) (node (lf 59926672416781) (lf 98964368916532) (lf 59926672416781) (lf 59926672416781)) (node (lf 15638012101) (lf 1022413883442593828) (lf 15638012101) (lf 15638012101)) (node (lf 8389500973) (lf 7674638250666331865110) (lf 8389500973) (lf 8389500973))) (node (node (lf 1543675923) (lf 12214919222) (lf 1543675923) (lf 1543675923)) (node (lf 97318524526761) (lf 117661435084876) (lf 97318524526761) (lf 97318524526761)) (node (lf 1728595) (lf 1022435875822960708) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 792724797103849504) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550627467) (lf 8456634373) (lf 12550627467) (lf 12550627467)) (node (lf 1515577) (lf 1026940570264436826) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 7969786150348663422988) (lf 1810525) (lf 1810525)) (node (lf 3293455) (lf 8560118002699601379364) (lf 3293455) (lf 3293455))) (node (node (lf 8412526040113556504708) (lf 837765195719196718) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819341489) (lf 1130525562193559572) (lf 12819341489) (lf 12819341489)) (node (lf 57731273252903) (lf 738671705165398036) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195205) (lf 8560280143281303289912) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3227993) (lf 8191345265104976052286) (lf 1138821)) (node (lf 8486322024707295297670) (lf 1026916381008625710) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 55530505150531) (lf 1130525562327777302) (lf 55530505150531) (lf 55530505150531)) (node (lf 62129454227529) (lf 7305703368091958116372) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10403029131) (lf 918828887084204039) (lf 10403029131) (lf 10403029131)) (node (lf 8707709974640019669132) (lf 963870384137617462) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827885064449117683724) (lf 1022438072832983078) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129454063665) (lf 8117504223624242528278) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12147957909) (lf 1089614) (lf 12147957909) (lf 12147957909)) (node (lf 1482805) (lf 1032270) (lf 1482805) (lf 1482805)) (node (lf 122610110881991) (lf 1130531063778312272) (lf 122610110881991) (lf 122610110881991)) (node (lf 1108019664322756792) (lf 990893079265738784) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 120958896783500) (lf 819749698637578284) (lf 120958896783500) (lf 120958896783500)) (node (lf 34638710399003) (lf 1022407284762116108) (lf 34638710399003) (lf 34638710399003)) (node (lf 6376104025) (lf 8560280119092047478796) (lf 6376104025) (lf 6376104025)) (node (lf 3277089) (lf 7010609516003201613862) (lf 3277089) (lf 3277089)))) (node (node (node (lf 303109) (lf 3424615) (lf 8191345279398627213400) (lf 303109)) (node (lf 11879653541) (lf 8043618184630142189620) (lf 11879653541) (lf 11879653541)) (node (lf 98530627489893313900199942) (lf 137999715434528) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909355) (lf 8191237155624174780436) (lf 909355) (lf 909355))) (node (node (lf 13758734477) (lf 837765192095219719) (lf 13758734477) (lf 13758734477)) (node (lf 91277957880799342247591950) (lf 981886979388588090) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8707800064226900869260) (lf 1022421581366280248) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023669) (lf 999883785980084250) (lf 2023669) (lf 2023669))) (node (node (lf 2214797335) (lf 15301910628) (lf 2214797335) (lf 2214797335)) (node (lf 6936804533563976614036) (lf 14362214486) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973401673) (lf 7231790286609372577804) (lf 5973401673) (lf 5973401673)) (node (lf 14093884496544365527102) (lf 999903577189629984) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 122058542596238) (lf 119858310889516) (lf 122058542596238) (lf 122058542596238)) (node (lf 12685107381) (lf 124804099473422) (lf 12685107381) (lf 12685107381)) (node (lf 811075) (lf 972855590743441422) (lf 811075) (lf 811075)) (node (lf 3359023) (lf 7674701315354766327856) (lf 3359023) (lf 3359023)))) (node (node (node (lf 139271) (lf 3482023) (lf 139271) (lf 139271)) (node (lf 11611234443) (lf 12080513076) (lf 11611234443) (lf 11611234443)) (node (lf 5436416069) (lf 124808529051680) (lf 5436416069) (lf 5436416069)) (node (lf 2056363) (lf 999881586956828694) (lf 2056363) (lf 2056363))) (node (node (lf 5435957261) (lf 12080021511) (lf 5435957261) (lf 5435957261)) (node (lf 8781505959783715651726) (lf 981886981804605498) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7583965263) (lf 1022439173821022268) (lf 7583965263) (lf 7583965263)) (node (lf 8389566565) (lf 8117540254620284813338) (lf 8389566565) (lf 8389566565))) (node (node (lf 1269787) (lf 119855828156506) (lf 1269787) (lf 1269787)) (node (lf 135802102669463) (lf 1032316) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584816600607743361050) (lf 891789696731185164) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293449) (lf 999917870841004064) (lf 3293449) (lf 3293449))) (node (node (lf 88253503491431971867082756) (lf 94566456721452) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1432213954964701238) (lf 1022407285298987028) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 128108474179749) (lf 8117504219226196017166) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227961) (lf 7010609525898806263864) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1384581) (lf 3383707) (lf 1384581) (lf 1384581)) (node (lf 90673421238059478307651596) (lf 837769593765707830) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1663051) (lf 1022421580024102948) (lf 1663051) (lf 1663051)) (node (lf 15906480301) (lf 6936804516513626652694) (lf 15906480301) (lf 15906480301))) (node (node (lf 10134659219) (lf 100064014286855) (lf 10134659219) (lf 10134659219)) (node (lf 11879686313) (lf 13691125836) (lf 11879686313) (lf 11879686313)) (node (lf 14698602707) (lf 1044959921273897028) (lf 14698602707) (lf 14698602707)) (node (lf 16577781975) (lf 990883183660941344) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698111123) (lf 8926511228) (lf 14698111123) (lf 14698111123)) (node (lf 11511025036863824265240) (lf 1035953266943115364) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 8389369933) (lf 8191183108030599725068) (lf 8389369933) (lf 8389369933)) (node (lf 3277077) (lf 8191210142822503530532) (lf 3277077) (lf 3277077))) (node (node (lf 88858040197222780681601030) (lf 112161863598126) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1564849) (lf 124804636344342) (lf 1564849) (lf 1564849)) (node (lf 108203214782563297027211302) (lf 846758097832902676) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3342661) (lf 8191246184813662093372) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 90119) (lf 3375437) (lf 8191327249606954909756) (lf 90119)) (node (lf 100617059377319) (lf 95665967972398) (lf 100617059377319) (lf 100617059377319)) (node (lf 104466222612656) (lf 1130500273559961622) (lf 104466222612656) (lf 104466222612656)) (node (lf 131407143297191) (lf 972858889278324756) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1384601) (lf 3539327) (lf 1384601) (lf 1384601)) (node (lf 130304007577765) (lf 1035927976699084854) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698520779) (lf 1022435873675477028) (lf 14698520779) (lf 14698520779)) (node (lf 7584211023) (lf 8560117995003019984918) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013723795) (lf 981886982408585274) (lf 12013723795) (lf 12013723795)) (node (lf 3959873587) (lf 981896877409255500) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 1130525565549002822) (lf 1761367) (lf 1761367)) (node (lf 2023609) (lf 855780690384781344) (lf 2023609) (lf 2023609))) (node (node (lf 14832328853) (lf 783720901484331052) (lf 14832328853) (lf 14832328853)) (node (lf 12416639157) (lf 126452293828710) (lf 12416639157) (lf 12416639157)) (node (lf 6376087631) (lf 7674728317161321299980) (lf 6376087631) (lf 6376087631)) (node (lf 3227927) (lf 8191327236412815376420) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335431) (lf 3490139) (lf 8191327254005001420868) (lf 1335431)) (node (lf 7046766631) (lf 95665968250926) (lf 7046766631) (lf 7046766631)) (node (lf 125907840311491) (lf 1022407285701640218) (lf 125907840311491) (lf 125907840311491)) (node (lf 15638257893) (lf 7674674278363839266836) (lf 15638257893) (lf 15638257893))) (node (node (lf 13624270987) (lf 1026915279751708679) (lf 13624270987) (lf 13624270987)) (node (lf 26941189349391) (lf 1035927978175676470) (lf 26941189349391) (lf 26941189349391)) (node (lf 121509793849485) (lf 1022421580829409328) (lf 121509793849485) (lf 121509793849485)) (node (lf 974965) (lf 8191345243114743496726) (lf 974965) (lf 974965))) (node (node (lf 84023517546404981246148614) (lf 126450682937351) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93091568025198314593337380) (lf 117656200593486) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804250415255) (lf 1022439175968505948) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056411) (lf 891816085010481184) (lf 2056411) (lf 2056411))) (node (node (lf 12819062927) (lf 918828887218683948) (lf 12819062927) (lf 12819062927)) (node (lf 103916399648923) (lf 1022421578413490188) (lf 103916399648923) (lf 103916399648923)) (node (lf 6376005665) (lf 693632410088325134) (lf 6376005665) (lf 6376005665)) (node (lf 3227941) (lf 8117504232420335550502) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1613957) (lf 3309929) (lf 1613957) (lf 1613957)) (node (lf 15637881001) (lf 8412634130898297126964) (lf 15637881001) (lf 15637881001)) (node (lf 127008023044291) (lf 124806918242336) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941731) (lf 8560280123490093989908) (lf 1941731) (lf 1941731))) (node (node (lf 9961593105863934074886) (lf 963865983540641799) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 105015240155303) (lf 117660227125306) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535523106831) (lf 1022438074040942648) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023651) (lf 6936768489915630878746) (lf 2023651) (lf 2023651))) (node (node (lf 5972893717) (lf 1106032) (lf 5972893717) (lf 5972893717)) (node (lf 9002857885867424645268) (lf 14630649946) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311374549144) (lf 8191029985643268849676) (lf 119311374549144) (lf 119311374549144)) (node (lf 3260675) (lf 999906875724562464) (lf 3260675) (lf 3260675))) (node (node (lf 87650737709102135901454371) (lf 11543756844) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 12685107373) (lf 1022418280012775438) (lf 12685107373) (lf 12685107373)) (node (lf 1859747) (lf 7674638246268285353998) (lf 1859747) (lf 1859747)) (node (lf 3244337) (lf 8191246178216592326704) (lf 3244337) (lf 3244337)))) (node (node (node (lf 335889) (lf 3449251) (lf 335889) (lf 335889)) (node (lf 12550758539) (lf 963869284625989684) (lf 12550758539) (lf 12550758539)) (node (lf 7047159881) (lf 138003473989664) (lf 7047159881) (lf 7047159881)) (node (lf 8389533805) (lf 6494001593950499291158) (lf 8389533805) (lf 8389533805))) (node (node (lf 11879456911) (lf 98964502642693) (lf 11879456911) (lf 11879456911)) (node (lf 62125695688745) (lf 102263038115898) (lf 62125695688745) (lf 62125695688745)) (node (lf 101553901283135817486237712) (lf 1022431477373730878) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16443547829) (lf 792723697592205344) (lf 16443547829) (lf 16443547829))) (node (node (lf 1270064576834265106) (lf 125353386295396) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 135801968320663) (lf 1026938371106963542) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245066955) (lf 1044912086343483404) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260685) (lf 8560036937906308562980) (lf 3260685) (lf 3260685))) (node (node (lf 125906229436579) (lf 810743598894448686) (lf 125906229436579) (lf 125906229436579)) (node (lf 1564859) (lf 1022424877485293588) (lf 1564859) (lf 1564859)) (node (lf 8707908163813707907236) (lf 6493929535256949604372) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3473723) (lf 8191246182614638837816) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 155659) (lf 3440975) (lf 8117459209618201296958) (lf 155659)) (node (lf 127005338427555) (lf 11677958190) (lf 127005338427555) (lf 127005338427555)) (node (lf 13356277955) (lf 1022425977131155478) (lf 13356277955) (lf 13356277955)) (node (lf 8781695141208057757862) (lf 7231862348601457147924) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1138699) (lf 783720896249823239) (lf 1138699) (lf 1138699)) (node (lf 103915460010125) (lf 119858981978166) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 1022418281623388198) (lf 1679437) (lf 1679437)) (node (lf 7449927727) (lf 8191210135125922136086) (lf 7449927727) (lf 7449927727))) (node (node (lf 1220629) (lf 102263037575175) (lf 1220629) (lf 1220629)) (node (lf 12148170899) (lf 112158642667596) (lf 12148170899) (lf 12148170899)) (node (lf 52232641372183) (lf 1130522267685158992) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007257) (lf 972874282441244704) (lf 2007257) (lf 2007257))) (node (node (lf 12684796045) (lf 98967589650476) (lf 12684796045) (lf 12684796045)) (node (lf 12416639145) (lf 124807724097604) (lf 12416639145) (lf 12416639145)) (node (lf 8523604047) (lf 8191246158425383026700) (lf 8523604047) (lf 8523604047)) (node (lf 3162395) (lf 7674638259462424887334) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597579) (lf 3490145) (lf 8191345269503022563398) (lf 1597579)) (node (lf 3825606697) (lf 8043600170231632674868) (lf 3825606697) (lf 3825606697)) (node (lf 1026930679425286276) (lf 1022424877887946778) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638241449) (lf 7674692292762348781588) (lf 15638241449) (lf 15638241449))) (node (node (lf 9887797105876965343236) (lf 94566456066055) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 34637904994319) (lf 100064014860342) (lf 34637904994319) (lf 34637904994319)) (node (lf 121510062301325) (lf 1022435874480783408) (lf 121510062301325) (lf 121510062301325)) (node (lf 1007735) (lf 846761396367786010) (lf 1007735) (lf 1007735))) (node (node (lf 12282159251) (lf 9060712526) (lf 12282159251) (lf 12282159251)) (node (lf 103915996995733) (lf 125352782102606) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076798002144061571270) (lf 1130531064717836382) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14020088513050675347516) (lf 999902477677985824) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14966513807) (lf 918828889500385324) (lf 14966513807) (lf 14966513807)) (node (lf 9224218816401005428890) (lf 1130517865075179532) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 5973352481) (lf 792711602964267022) (lf 5973352481) (lf 5973352481)) (node (lf 3211559) (lf 8117396151526836600880) (lf 3211559) (lf 3211559)))) (node (node (node (lf 319495) (lf 3457387) (lf 319495) (lf 319495)) (node (lf 3959791659) (lf 1035926877187457076) (lf 3959791659) (lf 3959791659)) (node (lf 1035945575462789254) (lf 124807320944672) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1958115) (lf 738672804677025814) (lf 1958115) (lf 1958115))) (node (node (lf 1187857) (lf 95665967710213) (lf 1187857) (lf 1187857)) (node (lf 131403519221903) (lf 12483166266) (lf 131403519221903) (lf 131403519221903)) (node (lf 100949364581849158054887438) (lf 1022421581634715708) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2056403) (lf 8191183115727181119514) (lf 2056403) (lf 2056403))) (node (node (lf 10268893333) (lf 1106044) (lf 10268893333) (lf 10268893333)) (node (lf 31339772698647) (lf 15301836900) (lf 31339772698647) (lf 31339772698647)) (node (lf 51133398212635) (lf 738667307118886924) (lf 51133398212635) (lf 51133398212635)) (node (lf 3514795) (lf 999907975236206624) (lf 3514795) (lf 3514795))) (node (node (lf 11476983971) (lf 981879285088993324) (lf 11476983971) (lf 11476983971)) (node (lf 12685058221) (lf 1022431474152505358) (lf 12685058221) (lf 12685058221)) (node (lf 107598678076773038304280644) (lf 8117396132835138928654) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3424565) (lf 8191291214212866113584) (lf 3424565) (lf 3424565)))) (node (node (node (lf 79791760605869320014184452) (lf 3391869) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 33538393350181) (lf 8486529193584326639668) (lf 33538393350181) (lf 33538393350181)) (node (lf 15638012103) (lf 127558583386144) (lf 15638012103) (lf 15638012103)) (node (lf 7315693645) (lf 8191102048734865047574) (lf 7315693645) (lf 7315693645))) (node (node (lf 14027202705) (lf 837769590141796359) (lf 14027202705) (lf 14027202705)) (node (lf 91882494582086001678942224) (lf 1026932871938031692) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14027423888) (lf 1044959920871243838) (lf 14027423888) (lf 14027423888)) (node (lf 8523800631) (lf 990882084149297184) (lf 8523800631) (lf 8523800631))) (node (node (lf 1532059) (lf 126452763705446) (lf 1532059) (lf 1532059)) (node (lf 9076626847213796245654) (lf 117656200806486) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956933029609626) (lf 7010555458514021908492) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211535) (lf 7969786163542802956324) (lf 3211535) (lf 3211535))) (node (node (lf 6641602578041397330052) (lf 819750798014988334) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819325111) (lf 1022435872601735188) (lf 12819325111) (lf 12819325111)) (node (lf 65428391796839) (lf 8191029990041315360788) (lf 65428391796839) (lf 65428391796839)) (node (lf 3350935) (lf 8117540271112959230008) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548883) (lf 3342673) (lf 8191291221909447508030) (lf 548883)) (node (lf 8486285992611741450374) (lf 981880384734838830) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14161600707) (lf 1022438071759241238) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243941) (lf 8560036929110215540756) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5033271307) (lf 837764092583575557) (lf 5033271307) (lf 5033271307)) (node (lf 8707709976289488486564) (lf 12214829110) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 51132727140365) (lf 1022425978204897318) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040911023) (lf 8117459187627968741398) (lf 16040911023) (lf 16040911023))) (node (node (lf 1243022086067363844) (lf 1026932871938015239) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 12550824099) (lf 15435874382) (lf 12550824099) (lf 12550824099)) (node (lf 122610110882003) (lf 1022439175163199568) (lf 122610110882003) (lf 122610110882003)) (node (lf 1908921) (lf 855785088431357984) (lf 1908921) (lf 1908921))) (node (node (lf 103364428988556) (lf 6863008545114027376684) (lf 103364428988556) (lf 103364428988556)) (node (lf 1515689) (lf 1022401787203895308) (lf 1515689) (lf 1515689)) (node (lf 69825364418639) (lf 8117540246923703418892) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178785) (lf 7674674288259443916838) (lf 3178785) (lf 3178785)))) (node (node (node (lf 7158066364012550996100) (lf 3424613) (lf 8191345275000580702288) (lf 7158066364012550996100)) (node (lf 11879653543) (lf 837768491972378676) (lf 11879653543) (lf 11879653543)) (node (lf 47834058006599) (lf 1130525562596212762) (lf 47834058006599) (lf 47834058006599)) (node (lf 893003) (lf 7674701299961603538964) (lf 893003) (lf 893003))) (node (node (lf 13758472331) (lf 819750793317302279) (lf 13758472331) (lf 13758472331)) (node (lf 61027123585063) (lf 918836586081779770) (lf 61027123585063) (lf 61027123585063)) (node (lf 130306960629901) (lf 1130525564072607792) (lf 130306960629901) (lf 130306960629901)) (node (lf 811091) (lf 936833390257373210) (lf 811091) (lf 811091))) (node (node (lf 7896026202252887867526) (lf 14362402902) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 134702591025301) (lf 8456732750) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061472918) (lf 666609712812425228) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14093884496544902529118) (lf 936853181466918944) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 122056126677134) (lf 94566322126892) (lf 122056126677134) (lf 122056126677134)) (node (lf 68723570860085) (lf 1130525561656688652) (lf 68723570860085) (lf 68723570860085)) (node (lf 1585318751787155488) (lf 882783596853854222) (lf 1585318751787155488) (lf 1585318751787155488)) (node (lf 3375405) (lf 7969840213335401267248) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1368199) (lf 3408241) (lf 1368199) (lf 1368199)) (node (lf 11745468587) (lf 117659824472116) (lf 11745468587) (lf 11745468587)) (node (lf 5436416071) (lf 124807857881120) (lf 5436416071) (lf 5436416071)) (node (lf 1859787) (lf 936831191234117654) (lf 1859787) (lf 1859787))) (node (node (lf 5435957263) (lf 837768490630152197) (lf 5435957263) (lf 5435957263)) (node (lf 7010555477762724118670) (lf 963872583160873018) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535523156041) (lf 1130517868296405052) (lf 44535523156041) (lf 44535523156041)) (node (lf 1728691) (lf 8191246166121964421146) (lf 1728691) (lf 1728691))) (node (node (lf 14563877013) (lf 1106046) (lf 14563877013) (lf 14563877013)) (node (lf 105015777091751) (lf 15436071014) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584825608357357961290) (lf 846753699786391564) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3211529) (lf 999913472794427424) (lf 3211529) (lf 3211529))) (node (node (lf 1351717) (lf 1035922480751755308) (lf 1351717) (lf 1351717)) (node (lf 69823216705583) (lf 1044959917650018318) (lf 69823216705583) (lf 69823216705583)) (node (lf 130307766132901) (lf 8117459183229922230286) (lf 130307766132901) (lf 130307766132901)) (node (lf 3522871) (lf 8560262124484747264048) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1646727) (lf 3506557) (lf 1646727) (lf 1646727)) (node (lf 33538124849165) (lf 98964503134260) (lf 33538124849165) (lf 33538124849165)) (node (lf 14564335817) (lf 1022418281489170468) (lf 14564335817) (lf 14564335817)) (node (lf 7315497005) (lf 8117360108436166410262) (lf 7315497005) (lf 7315497005))) (node (node (lf 1812111379) (lf 981884783385329718) (lf 1812111379) (lf 1812111379)) (node (lf 11879702701) (lf 119860458373196) (lf 11879702701) (lf 11879702701)) (node (lf 6107619411) (lf 1022438074846249028) (lf 6107619411) (lf 6107619411)) (node (lf 2023655) (lf 855775192826560544) (lf 2023655) (lf 2023655))) (node (node (lf 14698111115) (lf 8926511216) (lf 14698111115) (lf 14698111115)) (node (lf 31339772813337) (lf 1035947769519194202) (lf 31339772813337) (lf 31339772813337)) (node (lf 6241869901) (lf 8117360102938608271372) (lf 6241869901) (lf 6241869901)) (node (lf 3326223) (lf 7969840206738331500580) (lf 3326223) (lf 3326223))) (node (node (lf 8412526040113757855876) (lf 837765196524503086) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1564861) (lf 1044959918052671508) (lf 1564861) (lf 1564861)) (node (lf 108203214782563847118798918) (lf 747678904554356756) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227973) (lf 8560289150480558047288) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3293529) (lf 8560280146579838173246) (lf 1204357)) (node (lf 1384489) (lf 1035923579323858990) (lf 1384489) (lf 1384489)) (node (lf 11953832472922519257092) (lf 1044959918186889238) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 62129454227497) (lf 7674638249566820237332) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 11476770955) (lf 94566926106668) (lf 11476770955) (lf 11476770955)) (node (lf 8707709976289488437388) (lf 981884782647132214) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114947084) (lf 1022439172344627238) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13577312605488510992464) (lf 8191291199919214952470) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 810731505810817156) (lf 1105998) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33538930286629) (lf 981902372551442510) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804653084887) (lf 1022438076188426328) (lf 135804653084887) (lf 135804653084887)) (node (lf 1024123) (lf 999900278654697504) (lf 1024123) (lf 1024123))) (node (node (lf 120958896734348) (lf 102266124582956) (lf 120958896734348) (lf 120958896734348)) (node (lf 33539064422427) (lf 1022408384273760268) (lf 33539064422427) (lf 33539064422427)) (node (lf 6376104017) (lf 6493920524759159963662) (lf 6376104017) (lf 6376104017)) (node (lf 3359011) (lf 8117414160427787976742) (lf 3359011) (lf 3359011)))) (node (node (node (lf 565253) (lf 3457383) (lf 8560280160873489334360) (lf 565253)) (node (lf 12416524453) (lf 8412553066105004310580) (lf 12416524453) (lf 12416524453)) (node (lf 98531217785703672605851654) (lf 124805710135328) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811051) (lf 8191246162823429537812) (lf 811051) (lf 811051))) (node (node (lf 7527046280383705464964) (lf 95666437734446) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91277957943850287122137102) (lf 1026922976333381690) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8707854109071898132620) (lf 1022424879901212728) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007267) (lf 1044919782924877850) (lf 2007267) (lf 2007267))) (node (node (lf 3825410071) (lf 15301927012) (lf 3825410071) (lf 3825410071)) (node (lf 9002857885867424759972) (lf 14362312790) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973401625) (lf 8191020978444014092300) (lf 5973401625) (lf 5973401625)) (node (lf 115457101795695841518534718) (lf 1044939574134423584) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 999903581216882830) (lf 125355869110316) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 12685107373) (lf 137998239006734) (lf 12685107373) (lf 12685107373)) (node (lf 811043) (lf 990869989521358862) (lf 811043) (lf 811043)) (node (lf 3457327) (lf 8117423173124600873008) (lf 3457327) (lf 3457327)))) (node (node (node (lf 204807) (lf 3539313) (lf 204807) (lf 204807)) (node (lf 11745452195) (lf 12080611380) (lf 11745452195) (lf 11745452195)) (node (lf 5973286981) (lf 138002668584992) (lf 5973286981) (lf 5973286981)) (node (lf 1663147) (lf 1044917583901622294) (lf 1663147) (lf 1663147))) (node (node (lf 3288604689) (lf 12080701492) (lf 3288604689) (lf 3288604689)) (node (lf 8781505959783715618958) (lf 1026922977944174650) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7583965261) (lf 1130525564877914172) (lf 7583965261) (lf 7583965261)) (node (lf 8389566517) (lf 8191327230915257237530) (lf 8389566517) (lf 8389566517))) (node (node (lf 50031738707987) (lf 1035953267547095140) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015642841255) (lf 981902374027870294) (lf 105015642841255) (lf 105015642841255)) (node (lf 104576584825607806998102042) (lf 936825693675978764) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3326217) (lf 1044953867785797664) (lf 3326217) (lf 3326217))) (node (node (lf 88255274378863047984037892) (lf 6862999539014284247086) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1432213954964701230) (lf 1022408384810631188) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 130307497435301) (lf 8191291195521168441358) (lf 130307497435301) (lf 130307497435301)) (node (lf 3277113) (lf 8117414170323392626744) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1646725) (lf 3408255) (lf 1646725) (lf 1646725)) (node (lf 90673421238057828838834188) (lf 837769594571014198) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5302231115) (lf 1022424878559035428) (lf 5302231115) (lf 5302231115)) (node (lf 130307430383788) (lf 7305739397988488773654) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 10403094675) (lf 100064618856502) (lf 10403094675) (lf 10403094675)) (node (lf 11879686289) (lf 13691224140) (lf 11879686289) (lf 11879686289)) (node (lf 14430134467) (lf 1022431477910601798) (lf 14430134467) (lf 14430134467)) (node (lf 16577781943) (lf 999890383049900064) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698111115) (lf 6715398563727063498796) (lf 14698111115) (lf 14698111115)) (node (lf 1405154423445192728) (lf 1035953267077333092) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 14832853197) (lf 7969840193544191967244) (lf 14832853197) (lf 14832853197)) (node (lf 3293461) (lf 8117450188125295378468) (lf 3293461) (lf 3293461))) (node (node (lf 88859811084653856798556166) (lf 11677581358) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12685090993) (lf 137998775877654) (lf 12685090993) (lf 12685090993)) (node (lf 131407277777095) (lf 855765297221861396) (lf 131407277777095) (lf 131407277777095)) (node (lf 3162439) (lf 7969930291925018607676) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 155655) (lf 3457357) (lf 8191345264005464424508) (lf 155655)) (node (lf 127005338443943) (lf 117659421818926) (lf 127005338443943) (lf 127005338443943)) (node (lf 1597507) (lf 1022418280549646358) (lf 1597507) (lf 1597507)) (node (lf 135805189808295) (lf 990873288056242196) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1646745) (lf 126452897726469) (lf 1646745) (lf 1646745)) (node (lf 103915728511117) (lf 100063074959414) (lf 103915728511117) (lf 103915728511117)) (node (lf 13758980235) (lf 1022438072698765348) (lf 13758980235) (lf 13758980235)) (node (lf 7584210991) (lf 7010609507207108591638) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161207443) (lf 1026922978548154426) (lf 14161207443) (lf 14161207443)) (node (lf 12282405043) (lf 1026932873548824652) (lf 12282405043) (lf 12282405043)) (node (lf 52232775720983) (lf 1044959921408114758) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577798361) (lf 882802288551657504) (lf 16577798361) (lf 16577798361))) (node (node (lf 12684845197) (lf 783720901618548780) (lf 12684845197) (lf 12684845197)) (node (lf 12416639145) (lf 126452293927014) (lf 12416639145) (lf 12416639145)) (node (lf 8523604059) (lf 8191237151226128269324) (lf 8523604059) (lf 8523604059)) (node (lf 3277079) (lf 8191345250811324891172) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597575) (lf 3318163) (lf 8191345268403510935620) (lf 1597575)) (node (lf 3288670245) (lf 95665968349230) (lf 3288670245) (lf 3288670245)) (node (lf 125907840344261) (lf 1022408385213284378) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638257865) (lf 8117396136133673811988) (lf 15638257865) (lf 15638257865))) (node (node (lf 7453250302387237781643) (lf 1035922479140667399) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34637904994343) (lf 1035927978309894198) (lf 34637904994343) (lf 34637904994343)) (node (lf 121510062301381) (lf 1022424879364341808) (lf 121510062301381) (lf 121510062301381)) (node (lf 958563) (lf 8560280124589605617686) (lf 958563) (lf 958563))) (node (node (lf 10256777044238889312262) (lf 126452897726542) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 93091568025196665124454420) (lf 119855089664078) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 118211661586583) (lf 1130525567025397852) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056379) (lf 936852081955274784) (lf 2056379) (lf 2056379))) (node (node (lf 14966546575) (lf 112161729380396) (lf 14966546575) (lf 14966546575)) (node (lf 9224227824150620029098) (lf 1022424876948422668) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6241853521) (lf 8117261024846317568014) (lf 6241853521) (lf 6241853521)) (node (lf 3260709) (lf 8191327237512327004198) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1105927) (lf 3342697) (lf 1105927) (lf 1105927)) (node (lf 8560118009301034123428) (lf 8486421107193269551156) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 963880284776317062) (lf 138001057775648) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 2056429) (lf 7674539171474529533974) (lf 2056429) (lf 2056429))) (node (node (lf 11745239183) (lf 981880385338818606) (lf 11745239183) (lf 11745239183)) (node (lf 97318524477583) (lf 119859250413626) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232238784527) (lf 1130524465097834552) (lf 52232238784527) (lf 52232238784527)) (node (lf 2023635) (lf 8117360110635189665818) (lf 2023635) (lf 2023635))) (node (node (lf 3825475609) (lf 1015813) (lf 3825475609) (lf 3825475609)) (node (lf 1499191) (lf 14630748250) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 693631310576697356) (lf 1794139) (lf 1794139)) (node (lf 3293443) (lf 1044942872669356064) (lf 3293443) (lf 3293443))) (node (node (lf 11208532131) (lf 8043744281021662281772) (lf 11208532131) (lf 11208532131)) (node (lf 12685058221) (lf 1022420479036063758) (lf 12685058221) (lf 12685058221)) (node (lf 1876069) (lf 8117360104038119899150) (lf 1876069) (lf 1876069)) (node (lf 3260721) (lf 8560181059691454447664) (lf 3260721) (lf 3260721)))) (node (node (node (lf 598033) (lf 3187075) (lf 598033) (lf 598033)) (node (lf 6862972516324592599178) (lf 963869284760207412) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13490512069) (lf 122052435230752) (lf 13490512069) (lf 13490512069)) (node (lf 7584194637) (lf 6936723451720333836310) (lf 7584194637) (lf 7584194637))) (node (node (lf 14026940559) (lf 98964973010996) (lf 14026940559) (lf 14026940559)) (node (lf 62125695672361) (lf 13690847308) (lf 62125695672361) (lf 62125695672361)) (node (lf 14027423944) (lf 1022435875420307518) (lf 14027423944) (lf 14027423944)) (node (lf 2023543) (lf 828752495148040224) (lf 2023543) (lf 2023543))) (node (node (lf 1270064576834265098) (lf 126451354222599) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 7010591510958326464662) (lf 1026938371241181270) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245066907) (lf 7969732107153134878732) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293453) (lf 6789194542823244169252) (lf 3293453) (lf 3293453))) (node (node (lf 99517413531813) (lf 100067235512366) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819292335) (lf 1022425976996937748) (lf 12819292335) (lf 12819292335)) (node (lf 9003056068993060733092) (lf 6789077440436839301140) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522875) (lf 7969930289725995352120) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 286731) (lf 3457359) (lf 8191246185913173721150) (lf 286731)) (node (lf 127005875298467) (lf 11677974574) (lf 127005875298467) (lf 127005875298467)) (node (lf 13624713411) (lf 1022431474689376278) (lf 13624713411) (lf 13624713411)) (node (lf 9076843046387410583718) (lf 8117306064141126238228) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1006739467) (lf 810742494416699397) (lf 1006739467) (lf 1006739467)) (node (lf 130303739076749) (lf 125356540198966) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388921869) (lf 1022420480646676518) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523735119) (lf 7305793441184017317910) (lf 8523735119) (lf 8523735119))) (node (node (lf 10182836929063844724740) (lf 112155421147141) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12550856883) (lf 14362001486) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038939215151174) (lf 1022438075651555408) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007225) (lf 990888681219162144) (lf 2007225) (lf 2007225))) (node (node (lf 14832279693) (lf 7896017206044386557996) (lf 14832279693) (lf 14832279693)) (node (lf 12416639129) (lf 1022395190134030348) (lf 12416639129) (lf 12416639129)) (node (lf 52232909938767) (lf 8117504218126684389388) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195163) (lf 7969786164642314584102) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335443) (lf 3514795) (lf 8117540284307098763344) (lf 1335443)) (node (lf 7046832169) (lf 8486322028001467220020) (lf 7046832169) (lf 7046832169)) (node (lf 1026932878448541828) (lf 1022431474957811738) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1049465172316979368) (lf 7969840197942238478356) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 81000834017446539126980612) (lf 94567060717612) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 61027123601455) (lf 918836583800078394) (lf 61027123601455) (lf 61027123601455)) (node (lf 130306155323533) (lf 1022438073504071728) (lf 130306155323533) (lf 130306155323533)) (node (lf 974947) (lf 855768595756744730) (lf 974947) (lf 974947))) (node (node (lf 14429642899) (lf 8456355845) (lf 14429642899) (lf 14429642899)) (node (lf 99517816152213) (lf 126452293746766) (lf 99517816152213) (lf 99517816152213)) (node (lf 8191327264458147414166) (lf 639588115048153100) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 14020088513050675216444) (lf 1044938474622779424) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14966841495) (lf 918828890305691692) (lf 14966841495) (lf 14966841495)) (node (lf 9224227823600260169882) (lf 1022435872064864268) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1585318752055656528) (lf 828740400520101902) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 3227943) (lf 8191183127821809025072) (lf 3227943) (lf 3227943)))) (node (node (node (lf 581639) (lf 3539307) (lf 581639) (lf 581639)) (node (lf 3959808043) (lf 98963563331636) (lf 3959808043) (lf 3959808043)) (node (lf 1035945575395639430) (lf 138001460477984) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2056431) (lf 792716001010778134) (lf 2056431) (lf 2056431))) (node (node (lf 1140973581) (lf 95666438127662) (lf 1140973581) (lf 1140973581)) (node (lf 96218744414351) (lf 12483264570) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364644900102929465358) (lf 1022424880169648188) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2056371) (lf 7674692296060883664922) (lf 2056371) (lf 2056371))) (node (node (lf 12416393367) (lf 1032197) (lf 12416393367) (lf 12416393367)) (node (lf 34638307581975) (lf 15301853284) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909905947) (lf 747674506507845644) (lf 52232909905947) (lf 52232909905947)) (node (lf 3547567) (lf 1044943972181000224) (lf 3547567) (lf 3547567))) (node (node (lf 12013854883) (lf 981879285223211052) (lf 12013854883) (lf 12013854883)) (node (lf 1564735) (lf 1130517865209397262) (lf 1564735) (lf 1564735)) (node (lf 107598678076773038304280612) (lf 8117414147233648443406) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3473717) (lf 8560226095687728234544) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1187975) (lf 3416479) (lf 1187975) (lf 1187975)) (node (lf 26941055082509) (lf 1026919679543509044) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027399365) (lf 138004279394336) (lf 14027399365) (lf 14027399365)) (node (lf 7315693613) (lf 6789194535126662774806) (lf 7315693613) (lf 7315693613))) (node (node (lf 936845489248256140) (lf 100064618463286) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 11216124826914795094032) (lf 112158508171340) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14027391120) (lf 1022425980218163268) (lf 14027391120) (lf 14027391120)) (node (lf 7986798679) (lf 999889283538255904) (lf 7986798679) (lf 7986798679))) (node (node (lf 1794203) (lf 126452293746695) (lf 1794203) (lf 1794203)) (node (lf 9076653869361651826838) (lf 117656200904790) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224362949183415074970) (lf 7231916387398939181068) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244303) (lf 8560081973902582349860) (lf 3244303) (lf 3244303))) (node (node (lf 8412490009117514285188) (lf 819750798149206062) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819325103) (lf 1022438071625023508) (lf 12819325103) (lf 12819325103)) (node (lf 61029942616103) (lf 8559964871516177481748) (lf 61029942616103) (lf 61029942616103)) (node (lf 3547567) (lf 8191327247407931654200) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548899) (lf 3424599) (lf 8117540274411494113342) (lf 548899)) (node (lf 8486322021408760414342) (lf 8486529190285791756334) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8338874188302428700867) (lf 1130524462816133142) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273498697) (lf 6789194534027151147028) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1812062219) (lf 837764097616855084) (lf 1812062219) (lf 1812062219)) (node (lf 8707655931444491223180) (lf 12214845494) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 51132458639373) (lf 1022431475763118118) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040902830) (lf 8191246163922941165590) (lf 16040902830) (lf 16040902830))) (node (node (lf 10268876947) (lf 112157702848519) (lf 10268876947) (lf 10268876947)) (node (lf 12550824083) (lf 917582) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748167) (lf 1130525566220091472) (lf 119311441748167) (lf 119311441748167)) (node (lf 1777849) (lf 936849882931986464) (lf 1777849) (lf 1777849))) (node (node (lf 120956615032972) (lf 100067101294636) (lf 120956615032972) (lf 120956615032972)) (node (lf 1515673) (lf 124803965255692) (lf 1515673) (lf 1515673)) (node (lf 14967070935) (lf 8191327223218675843084) (lf 14967070935) (lf 14967070935)) (node (lf 3211553) (lf 8117396146029278461990) (lf 3211553) (lf 3211553)))) (node (node (node (lf 106501) (lf 3457381) (lf 8560280156475442823248) (lf 106501)) (node (lf 12416524455) (lf 102266661453876) (lf 12416524455) (lf 12416524455)) (node (lf 56630687899719) (lf 1044959918455324698) (lf 56630687899719) (lf 56630687899719)) (node (lf 892971) (lf 8560145015501272629268) (lf 892971) (lf 892971))) (node (node (lf 11611021453) (lf 819750798753185838) (lf 11611021453) (lf 11611021453)) (node (lf 91276186993368266130636814) (lf 12482887738) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8707854109071898132676) (lf 1044959919931719728) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811059) (lf 972862187813208090) (lf 811059) (lf 811059))) (node (node (lf 1253401) (lf 14630821978) (lf 1253401) (lf 1253401)) (node (lf 103915996881045) (lf 119861129461846) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798001593970114710) (lf 6051198665889813790732) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14093884496544902529086) (lf 972881979022753824) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 122058542629014) (lf 94566456344620) (lf 122058542629014) (lf 122058542629014)) (node (lf 68723570860077) (lf 1044959917515800588) (lf 68723570860077) (lf 68723570860077)) (node (lf 827491) (lf 891790796242812942) (lf 827491) (lf 827491)) (node (lf 3457325) (lf 8191201142220318539824) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1630343) (lf 3441009) (lf 1630343) (lf 1630343)) (node (lf 11611234467) (lf 119858847760436) (lf 11611234467) (lf 11611234467)) (node (lf 5973286983) (lf 138001997414432) (lf 5973286983) (lf 5973286983)) (node (lf 1859755) (lf 972859988789952534) (lf 1859755) (lf 1859755))) (node (node (lf 2214731789) (lf 837768495663366196) (lf 2214731789) (lf 2214731789)) (node (lf 8781505959783715651750) (lf 963872583295090746) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436465229) (lf 1022435875286089788) (lf 5436465229) (lf 5436465229)) (node (lf 9224480056518695862450) (lf 8117504225823265783834) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14564139161) (lf 119855223881733) (lf 14564139161) (lf 14564139161)) (node (lf 105015777091735) (lf 1015920) (lf 105015777091735) (lf 105015777091735)) (node (lf 104576584825608357357961242) (lf 855760899175350284) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227913) (lf 1044949469739221024) (lf 3227913) (lf 3227913))) (node (node (lf 55528894275619) (lf 94566322405420) (lf 55528894275619) (lf 55528894275619)) (node (lf 69823216672815) (lf 124804502126612) (lf 69823216672815) (lf 69823216672815)) (node (lf 134705812644037) (lf 8191246159524894654478) (lf 134705812644037) (lf 134705812644037)) (node (lf 3178809) (lf 8191345257408394657840) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1187973) (lf 3539325) (lf 1187973) (lf 1187973)) (node (lf 90673421238059478307651620) (lf 98964503232564) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638077641) (lf 1022420480512458788) (lf 15638077641) (lf 15638077641)) (node (lf 15906676941) (lf 8191147084731138834454) (lf 15906676941) (lf 15906676941))) (node (node (lf 5570207763) (lf 1035927978913873974) (lf 5570207763) (lf 5570207763)) (node (lf 11879702697) (lf 125358016593996) (lf 11879702697) (lf 11879702697)) (node (lf 6107586627) (lf 1022439174357893188) (lf 6107586627) (lf 6107586627)) (node (lf 2023639) (lf 891803990382395424) (lf 2023639) (lf 2023639))) (node (node (lf 14698373275) (lf 8456634375) (lf 14698373275) (lf 14698373275)) (node (lf 11511025036863824265240) (lf 119855224062042) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 8389369947) (lf 8191147079233580695564) (lf 8389369947) (lf 8389369947)) (node (lf 3178773) (lf 8117414159328276348964) (lf 3178773) (lf 3178773))) (node (node (lf 1368103) (lf 837765196658720814) (lf 1368103) (lf 1368103)) (node (lf 12819308721) (lf 1130531059751780372) (lf 12819308721) (lf 12819308721)) (node (lf 108203214782563847118798886) (lf 792714901499150356) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260741) (lf 8191210156016643063868) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 7674737355146901635140) (lf 1335429)) (node (lf 2751782949) (lf 1035923580129165358) (lf 2751782949) (lf 2751782949)) (node (lf 97926681079912863791333380) (lf 1130531059885998102) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282128667113555558440) (lf 7969786154746709934100) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 13624254603) (lf 11543814188) (lf 13624254603) (lf 13624254603)) (node (lf 1433647) (lf 8486529194683838267446) (lf 1433647) (lf 1433647)) (node (lf 100344827939107644646129676) (lf 1044959919260631078) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13577312605488510992432) (lf 8560226081394077073430) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1237015) (lf 117656804573262) (lf 1237015) (lf 1237015)) (node (lf 33538930286613) (lf 1026938369496236110) (lf 33538930286613) (lf 33538930286613)) (node (lf 122610110881943) (lf 1022439175700070488) (lf 122610110881943) (lf 122610110881943)) (node (lf 1040507) (lf 1044936275599491104) (lf 1040507) (lf 1040507))) (node (node (lf 10403111055) (lf 7896044227642150830124) (lf 10403111055) (lf 10403111055)) (node (lf 94905178124558541550665770) (lf 1022413881831981068) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6376103969) (lf 7305586271203111387150) (lf 6376103969) (lf 6376103969)) (node (lf 3457315) (lf 8191201136722760400934) (lf 3457315) (lf 3457315)))) (node (node (node (lf 1155205) (lf 3539303) (lf 8560289168072744091736) (lf 1155205)) (node (lf 15637749925) (lf 837768495193604148) (lf 15637749925) (lf 15637749925)) (node (lf 98531217821732469624815622) (lf 137999849668640) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 614443) (lf 8560226080294565445652) (lf 614443) (lf 614443))) (node (node (lf 1171471) (lf 95662746484743) (lf 1171471) (lf 1171471)) (node (lf 91277957943849737030778894) (lf 102262098214970) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707854107422429315212) (lf 1022431476971077688) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007251) (lf 8191093043734633545754) (lf 2007251) (lf 2007251))) (node (node (lf 5972893719) (lf 15435874309) (lf 5972893719) (lf 5972893719)) (node (lf 9002857885867424759956) (lf 14362329174) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1549287205854838808) (lf 675616912067182604) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3162371) (lf 891820483057057824) (lf 3162371) (lf 3162371))) (node (node (lf 158331889188880) (lf 126455380754476) (lf 158331889188880) (lf 158331889188880)) (node (lf 1548475) (lf 1022407284896333838) (lf 1548475) (lf 1548475)) (node (lf 1876195) (lf 999877188910317582) (lf 1876195) (lf 1876195)) (node (lf 3522863) (lf 8191210149419573297200) (lf 3522863) (lf 3522863)))) (node (node (node (lf 335879) (lf 3359091) (lf 335879) (lf 335879)) (node (lf 12550791339) (lf 12080627764) (lf 12550791339) (lf 12550791339)) (node (lf 7047028805) (lf 124809065988128) (lf 7047028805) (lf 7047028805)) (node (lf 9224444023323630321834) (lf 6789140491931134230550) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5436088337) (lf 1026919677798285319) (lf 5436088337) (lf 5436088337)) (node (lf 8781505959233624260750) (lf 1026922978078392378) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436448785) (lf 1044959920737026108) (lf 5436448785) (lf 5436448785)) (node (lf 7852564533) (lf 8191345245313766752282) (lf 7852564533) (lf 7852564533))) (node (node (lf 50031738707979) (lf 1035953267681312868) (lf 50031738707979) (lf 50031738707979)) (node (lf 105015642841239) (lf 981902374833176662) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610379350227) (lf 972854491231813644) (lf 122610379350227) (lf 122610379350227)) (node (lf 3178765) (lf 999920069864292384) (lf 3178765) (lf 3178765))) (node (node (lf 88255274414891845003001860) (lf 98967723868206) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1432213954964668462) (lf 1130500273425743892) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 134705543946405) (lf 8117540248023215046670) (lf 134705543946405) (lf 134705543946405)) (node (lf 3309881) (lf 7674701319752812838968) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1253521) (lf 3441023) (lf 1253521) (lf 1253521)) (node (lf 95119232770189) (lf 918834384776822838) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107537483) (lf 1022425978070679588) (lf 6107537483) (lf 6107537483)) (node (lf 1957999) (lf 7674674279463350894614) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 12482723845) (lf 12013707411) (lf 12013707411)) (node (lf 797232803100295312) (lf 13691240524) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14430134419) (lf 1130517868967493702) (lf 14430134419) (lf 14430134419)) (node (lf 16577650871) (lf 1044926379994693664) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698373275) (lf 6862972516317008347180) (lf 14698373275) (lf 14698373275)) (node (lf 1405154423310975000) (lf 125352647983204) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 14832845004) (lf 7674701295563557027852) (lf 14832845004) (lf 14832845004)) (node (lf 3326229) (lf 8191246171619522560036) (lf 3326229) (lf 3326229))) (node (node (lf 88859811120682653817520134) (lf 981880382318821422) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1548473) (lf 1022407285433204758) (lf 1548473) (lf 1548473)) (node (lf 131407277777063) (lf 882786895388737556) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227975) (lf 8117504244514963456060) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 286727) (lf 3359055) (lf 8560280145480326545468) (lf 286727)) (node (lf 127005875314855) (lf 119858445107246) (lf 127005875314855) (lf 127005875314855)) (node (lf 4765294659) (lf 1022420479572934678) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394310) (lf 999880487445200916) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1646761) (lf 8926396423) (lf 1646761) (lf 1646761)) (node (lf 130304812916909) (lf 100063880265782) (lf 130304812916909) (lf 130304812916909)) (node (lf 14698504387) (lf 1044959919126413348) (lf 14698504387) (lf 14698504387)) (node (lf 8523735143) (lf 8191201127926667378710) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013756563) (lf 102262098051079) (lf 12013756563) (lf 12013756563)) (node (lf 12550840499) (lf 1035940072803582028) (lf 12550840499) (lf 12550840499)) (node (lf 48934106488855) (lf 972891875365814352) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577667257) (lf 891809487940616224) (lf 16577667257) (lf 16577667257))) (node (node (lf 14832328845) (lf 6715425585324827770924) (lf 14832328845) (lf 14832328845)) (node (lf 12416639129) (lf 8456732784) (lf 12416639129) (lf 12416639129)) (node (lf 6376054863) (lf 8560172032700990390284) (lf 6376054863) (lf 6376054863)) (node (lf 3293463) (lf 8560280132286187012132) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1204363) (lf 3375457) (lf 8117504250012521594950) (lf 1204363)) (node (lf 3825541157) (lf 6863008549512073887796) (lf 3825541157) (lf 3825541157)) (node (lf 918844288368394372) (lf 1022413882771505178) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15638257833) (lf 8191183112428646236180) (lf 15638257833) (lf 15638257833))) (node (node (lf 1155085) (lf 94565516541959) (lf 1155085) (lf 1155085)) (node (lf 26941189316623) (lf 100063880544310) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323589) (lf 1022431476434206768) (lf 130306155323589) (lf 130306155323589)) (node (lf 958547) (lf 8560289131788860375062) (lf 958547) (lf 958547))) (node (node (lf 12282175639) (lf 7516831751) (lf 12282175639) (lf 12282175639)) (node (lf 101716973740181) (lf 119855223881806) (lf 101716973740181) (lf 101716973740181)) (node (lf 122609976533143) (lf 1044959922884509788) (lf 122609976533143) (lf 122609976533143)) (node (lf 68727329366109) (lf 972880879511109664) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14966841499) (lf 7896125292435443646508) (lf 14966841499) (lf 14966841499)) (node (lf 9224227824150620029082) (lf 1022425976460066828) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6241853473) (lf 738668406630514702) (lf 6241853473) (lf 6241853473)) (node (lf 3309861) (lf 8191345251910836518950) (lf 3309861) (lf 3309861)))) (node (node (node (lf 122887) (lf 3359083) (lf 122887) (lf 122887)) (node (lf 1400875) (lf 918833287546896436) (lf 1400875) (lf 1400875)) (node (lf 1035937878814244998) (lf 124807186710560) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941707) (lf 8191048005539336503318) (lf 1941707) (lf 1941707))) (node (node (lf 11745222795) (lf 95665028186119) (lf 11745222795) (lf 11745222795)) (node (lf 131403519221927) (lf 125356808634426) (lf 131403519221927) (lf 131403519221927)) (node (lf 52232104501263) (lf 1130525564609478712) (lf 52232104501263) (lf 52232104501263)) (node (lf 2023603) (lf 8191147086930162090010) (lf 2023603) (lf 2023603))) (node (node (lf 5972959257) (lf 1089660) (lf 5972959257) (lf 5972959257)) (node (lf 34638441930791) (lf 14630764634) (lf 34638441930791) (lf 34638441930791)) (node (lf 52233044189267) (lf 7674539165976971395084) (lf 52233044189267) (lf 52233044189267)) (node (lf 3326211) (lf 936857579513495584) (lf 3326211) (lf 3326211))) (node (node (lf 11476967587) (lf 963864886579478572) (lf 11476967587) (lf 11476967587)) (node (lf 1548469) (lf 1022424877082640398) (lf 1548469) (lf 1548469)) (node (lf 59930430971941) (lf 7305739393590442262542) (lf 59930430971941) (lf 59930430971941)) (node (lf 3309873) (lf 7969930285327948841008) (lf 3309873) (lf 3309873)))) (node (node (node (lf 598041) (lf 3219847) (lf 598041) (lf 598041)) (node (lf 1417261) (lf 981883683135504436) (lf 1417261) (lf 1417261)) (node (lf 14027399367) (lf 124809468690464) (lf 14027399367) (lf 14027399367)) (node (lf 7584194605) (lf 7305658333195195957270) (lf 7584194605) (lf 7584194605))) (node (node (lf 11879456909) (lf 98965107228724) (lf 11879456909) (lf 11879456909)) (node (lf 62125695672337) (lf 963882476215320652) (lf 62125695672337) (lf 62125695672337)) (node (lf 114912656949392) (lf 1022438074443595838) (lf 114912656949392) (lf 114912656949392)) (node (lf 8523800679) (lf 855774093314916384) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269907) (lf 126452159528967) (lf 1269907) (lf 1269907)) (node (lf 9076653869361651925158) (lf 1035945570361720918) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675210) (lf 7305658327697637818380) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326221) (lf 6936768495413189017636) (lf 3326221) (lf 3326221))) (node (node (lf 125905692598437) (lf 8486322024702932336686) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564855) (lf 1022431474555158548) (lf 1564855) (lf 1564855)) (node (lf 9003074083391570215076) (lf 7674521155976508391444) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162431) (lf 8117504242315940200504) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 548875) (lf 3490127) (lf 7969930293024530235454) (lf 548875)) (node (lf 127005875364007) (lf 963865986091106350) (lf 127005875364007) (lf 127005875364007)) (node (lf 14161584323) (lf 1130517865746268182) (lf 14161584323) (lf 14161584323)) (node (lf 9076870067985174806694) (lf 8191093040436098662420) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1812045835) (lf 810742499852582956) (lf 1812045835) (lf 1812045835)) (node (lf 130304812884109) (lf 126456051843126) (lf 130304812884109) (lf 130304812884109)) (node (lf 51132727140421) (lf 1022421580158320678) (lf 51132727140421) (lf 51132727140421)) (node (lf 8523735087) (lf 8191237156723686408214) (lf 8523735087) (lf 8523735087))) (node (node (lf 1243006692703223812) (lf 13691297868) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12282388643) (lf 14630469710) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151126) (lf 1130524466708447312) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443449529) (lf 999895880608120864) (lf 16443449529) (lf 16443449529))) (node (node (lf 14832607381) (lf 8043591158634331406380) (lf 14832607381) (lf 14832607381)) (node (lf 12416622761) (lf 1022398488668962828) (lf 12416622761) (lf 12416622761)) (node (lf 69825364451415) (lf 8191291194421656813580) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244315) (lf 8560081975002093977638) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597587) (lf 3375461) (lf 8191327260602071187536) (lf 1597587)) (node (lf 7046897705) (lf 819754096549871668) (lf 7046897705) (lf 7046897705)) (node (lf 1026932878649892996) (lf 1130517866014703642) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 909421) (lf 8117414150532183326740) (lf 909421) (lf 909421))) (node (node (lf 9887797121270329483268) (lf 810743599364210734) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 34637770743823) (lf 112162668904506) (lf 34637770743823) (lf 34637770743823)) (node (lf 121509793800333) (lf 1130524464560963632) (lf 121509793800333) (lf 121509793800333)) (node (lf 974931) (lf 882790193923620890) (lf 974931) (lf 974931))) (node (node (lf 118209782145171) (lf 8926511182) (lf 118209782145171) (lf 118209782145171)) (node (lf 103916265447589) (lf 8322416718) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061571222) (lf 6493893502061884063756) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14020088513050138345532) (lf 882809985133166624) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 14966841487) (lf 11543363628) (lf 14966841487) (lf 14966841487)) (node (lf 1548349) (lf 1022438071088152588) (lf 1548349) (lf 1548349)) (node (lf 1585318752055656480) (lf 846754799298019342) (lf 1585318752055656480) (lf 1585318752055656480)) (node (lf 3260711) (lf 8560118009296671146032) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1171591) (lf 3285391) (lf 1171591) (lf 1171591)) (node (lf 3959775267) (lf 98964368638004) (lf 3959775267) (lf 3959775267)) (node (lf 1646665) (lf 124807723647008) (lf 1646665) (lf 1646665)) (node (lf 1958091) (lf 828744798566613014) (lf 1958091) (lf 1958091))) (node (node (lf 2214731791) (lf 95665967710215) (lf 2214731791) (lf 2214731791)) (node (lf 105015105872015) (lf 12483280954) (lf 105015105872015) (lf 105015105872015)) (node (lf 100949364644899552838074382) (lf 1022425979681292348) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1859795) (lf 7969840201240773361690) (lf 1859795) (lf 1859795))) (node (node (lf 14563877015) (lf 1089662) (lf 14563877015) (lf 14563877015)) (node (lf 93696104730988573316399126) (lf 15435956326) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 52232909840411) (lf 792710503452639244) (lf 52232909840411) (lf 52232909840411)) (node (lf 3383707) (lf 972891874627551264) (lf 3383707) (lf 3383707))) (node (node (lf 12013887651) (lf 1026915281496997932) (lf 12013887651) (lf 12013887651)) (node (lf 34638576148527) (lf 1022435872199081998) (lf 34638576148527) (lf 34638576148527)) (node (lf 107598678076771388835266596) (lf 7674701296663068655630) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522869) (lf 8117540266714912718896) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1253511) (lf 3441021) (lf 1253511) (lf 1253511)) (node (lf 33538393350157) (lf 1035926878798266420) (lf 33538393350157) (lf 33538393350157)) (node (lf 14564270277) (lf 1022408385884373028) (lf 14564270277) (lf 14564270277)) (node (lf 8389501005) (lf 7305703369191469744150) (lf 8389501005) (lf 8389501005))) (node (node (lf 1204243) (lf 12214902838) (lf 1204243) (lf 1204243)) (node (lf 11216124826914660876304) (lf 112158642389068) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 114912656949392) (lf 1022431477776384068) (lf 114912656949392) (lf 114912656949392)) (node (lf 7986798647) (lf 1044925280483049504) (lf 7986798647) (lf 7986798647))) (node (node (lf 12550627475) (lf 126452897923174) (lf 12550627475) (lf 12550627475)) (node (lf 9076653868811560468630) (lf 8486529214475047567450) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956382669815962) (lf 7674638245168773726220) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260687) (lf 8117396144929766834212) (lf 3260687) (lf 3260687))) (node (node (lf 8412526037914533249156) (lf 102266258800686) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819292335) (lf 1022439171136667668) (lf 12819292335) (lf 12819292335)) (node (lf 65427989127239) (lf 7674539170375017906196) (lf 65427989127239) (lf 65427989127239)) (node (lf 3359043) (lf 8191345261806441168952) (lf 3359043) (lf 3359043))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211609) (lf 8191327250706466537534) (lf 77978150488493595035746308)) (node (lf 8486322024707362447494) (lf 1026916380874407982) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1613893) (lf 1022439171270885398) (lf 1613893) (lf 1613893)) (node (lf 62129454243881) (lf 7010555462912068419604) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 9597722763) (lf 837764092583575559) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488486540) (lf 8486466144289054965814) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114947140) (lf 1022435873809694758) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722695729) (lf 8560181045397803286550) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12147925139) (lf 112159112544332) (lf 12147925139) (lf 12147925139)) (node (lf 6863008549520194945170) (lf 1015886) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311441748119) (lf 1044959922079203408) (lf 119311441748119) (lf 119311441748119)) (node (lf 15638143161) (lf 972878680487821344) (lf 15638143161) (lf 15638143161))) (node (node (lf 120958896783508) (lf 819749698503360556) (lf 120958896783508) (lf 120958896783508)) (node (lf 1531963) (lf 137998104789004) (lf 1531963) (lf 1531963)) (node (lf 14967062742) (lf 8191345237617185357836) (lf 14967062742) (lf 14967062742)) (node (lf 3244321) (lf 8560118003799113007142) (lf 3244321) (lf 3244321)))) (node (node (node (lf 172037) (lf 3408231) (lf 8560289163674697580624) (lf 172037)) (node (lf 15637749927) (lf 7896044232040197341236) (lf 15637749927) (lf 15637749927)) (node (lf 56630687948871) (lf 124805575901216) (lf 56630687948871) (lf 56630687948871)) (node (lf 909387) (lf 7674728321559367811092) (lf 909387) (lf 909387))) (node (node (lf 13758505101) (lf 837765197128482862) (lf 13758505101) (lf 13758505101)) (node (lf 91277957943850287122169894) (lf 963872580610670650) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8117504253868195217548) (lf 1022420481854636088) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 111830139851395718072385586) (lf 990876586591125530) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1677910037) (lf 14630838362) (lf 1677910037) (lf 1677910037)) (node (lf 134702322458773) (lf 125358687682646) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777753) (lf 6493920523659648335884) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902398014) (lf 990896377800671264) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 122058542629006) (lf 117659287601196) (lf 122058542629006) (lf 122058542629006)) (node (lf 68723570810925) (lf 1022399588314824718) (lf 68723570810925) (lf 68723570810925)) (node (lf 843875) (lf 936826793187606542) (lf 843875) (lf 843875)) (node (lf 3522861) (lf 8560136023695180660784) (lf 3522861) (lf 3522861)))) (node (node (node (lf 57349) (lf 3457393) (lf 57349) (lf 57349)) (node (lf 12550774955) (lf 125356405981236) (lf 12550774955) (lf 12550774955)) (node (lf 7047028807) (lf 114355853721632) (lf 7047028807) (lf 7047028807)) (node (lf 2056395) (lf 990874387567869974) (lf 2056395) (lf 2056395))) (node (node (lf 3288473613) (lf 12080685108) (lf 3288473613) (lf 3288473613)) (node (lf 8781442908838841073806) (lf 981886981670387770) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62127843434573) (lf 1022438074309378108) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007157) (lf 8560226083593100328986) (lf 2007157) (lf 2007157))) (node (node (lf 972878684850667668) (lf 119855223881735) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 101717107859607) (lf 1032304) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357895706) (lf 882782497342226444) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260681) (lf 990910671452045344) (lf 3260681) (lf 3260681))) (node (node (lf 55528894341157) (lf 94566456623148) (lf 55528894341157) (lf 55528894341157)) (node (lf 1432179320012849198) (lf 137998641659924) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 134705812644005) (lf 7969930266636251168782) (lf 134705812644005) (lf 134705812644005)) (node (lf 3211577) (lf 8560289146082511536176) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1253509) (lf 3359103) (lf 1253509) (lf 1253509)) (node (lf 90673421184014633310388236) (lf 102266795671606) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15638143177) (lf 855774095798157348) (lf 15638143177) (lf 15638143177)) (node (lf 15906676909) (lf 8560081966206000955414) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812127763) (lf 100063074762759) (lf 1812127763) (lf 1812127763)) (node (lf 11879702673) (lf 126457528238156) (lf 11879702673) (lf 11879702673)) (node (lf 6107586579) (lf 1130525565414785092) (lf 6107586579) (lf 6107586579)) (node (lf 2023607) (lf 972868784883023904) (lf 2023607) (lf 2023607))) (node (node (lf 12550627475) (lf 9060728944) (lf 12550627475) (lf 12550627475)) (node (lf 1405154423445291032) (lf 119855224160346) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 68725718605901) (lf 8117396131735627300876) (lf 68725718605901) (lf 68725718605901)) (node (lf 3195157) (lf 7674701308757696561188) (lf 3195157) (lf 3195157))) (node (node (lf 56628540203047) (lf 918829986730311726) (lf 56628540203047) (lf 56628540203047)) (node (lf 1564857) (lf 1022401787874983958) (lf 1564857) (lf 1564857)) (node (lf 108202919607636519910162470) (lf 828743699054985236) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3293509) (lf 8117459208518689669180) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 8560181070686570725444) (lf 1597573)) (node (lf 3288670247) (lf 1035923580263383086) (lf 3288670247) (lf 3288670247)) (node (lf 11953940559313576148996) (lf 124804904779802) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282160193960348811304) (lf 8117360107336654782484) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 10403045515) (lf 11543830572) (lf 10403045515) (lf 10403045515)) (node (lf 26941189349415) (lf 1026920778115612726) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912724082885) (lf 1022418282294476848) (lf 114912724082885) (lf 114912724082885)) (node (lf 13577312605488510795824) (lf 8117540252421261557782) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10256632912558071889926) (lf 119852807864325) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 31339638464533) (lf 117655261069390) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415303) (lf 1130525566756962392) (lf 135804250415303) (lf 135804250415303)) (node (lf 1007707) (lf 855787287454646304) (lf 1007707) (lf 1007707))) (node (node (lf 12819062935) (lf 8043618180232095678508) (lf 12819062935) (lf 12819062935)) (node (lf 94905178115550791936065562) (lf 1022418279878557708) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6376071249) (lf 7674521152677973508110) (lf 6376071249) (lf 6376071249)) (node (lf 3178789) (lf 7674701309857208188966) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1220741) (lf 3178857) (lf 8560289170271767347292) (lf 1220741)) (node (lf 12416589993) (lf 918833285265195060) (lf 12416589993) (lf 12416589993)) (node (lf 98531217821735768226848774) (lf 124806381305888) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 109412288176133264657432618) (lf 8191327227616722354196) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9961448974183116652550) (lf 11678031918) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 97318524510375) (lf 102262903521338) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898083468) (lf 1130517868027969592) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007219) (lf 6936723453919357091866) (lf 2007219) (lf 2007219))) (node (node (lf 2214797333) (lf 15436128358) (lf 2214797333) (lf 2214797333)) (node (lf 9002839869819446395028) (lf 125358956118106) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564384969) (lf 7305586270103599759372) (lf 14564384969) (lf 14564384969)) (node (lf 3195139) (lf 936856480001851424) (lf 3195139) (lf 3195139))) (node (node (lf 1335331) (lf 11543642156) (lf 1335331) (lf 1335331)) (node (lf 103916399665325) (lf 1022408384407977998) (lf 103916399665325) (lf 103916399665325)) (node (lf 1892579) (lf 1044913185855111182) (lf 1892579) (lf 1892579)) (node (lf 3178801) (lf 7674737344151785357360) (lf 3178801) (lf 3178801)))) (node (node (node (lf 598023) (lf 3424627) (lf 598023) (lf 598023)) (node (lf 11745452171) (lf 8043744285419708792884) (lf 11745452171) (lf 11745452171)) (node (lf 5973352521) (lf 138003205521440) (lf 5973352521) (lf 5973352521)) (node (lf 1941613) (lf 7674584207470803320854) (lf 1941613) (lf 1941613))) (node (node (lf 5436219409) (lf 1035926877187244039) (lf 5436219409) (lf 5436219409)) (node (lf 1450033) (lf 102262903799866) (lf 1450033) (lf 1450033)) (node (lf 62127843418129) (lf 1022424880303865918) (lf 62127843418129) (lf 62127843418129)) (node (lf 2007269) (lf 8560280126788628873242) (lf 2007269) (lf 2007269))) (node (node (lf 1270046982567772170) (lf 125351842578439) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 105015642742935) (lf 981902374967394390) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610379350219) (lf 990868890009731084) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195149) (lf 1044956066809085984) (lf 3195149) (lf 3195149))) (node (node (lf 99517413499043) (lf 8043591159733843034158) (lf 99517413499043) (lf 99517413499043)) (node (lf 12819325111) (lf 1022418280415428628) (lf 12819325111) (lf 12819325111)) (node (lf 9003074085041039229124) (lf 8191345238716696985614) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3359035) (lf 8117423177522647384120) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1384593) (lf 3473791) (lf 1384593) (lf 1384593)) (node (lf 103915728511141) (lf 112162400469046) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107553867) (lf 1022431475628900388) (lf 6107553867) (lf 6107553867)) (node (lf 7584211047) (lf 8117396137233185439766) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161191059) (lf 12483338298) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 963882477960216652) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 1022435875957178438) (lf 14698569923) (lf 14698569923)) (node (lf 2023657) (lf 828759092217905184) (lf 2023657) (lf 2023657))) (node (node (lf 10403094669) (lf 95669054717996) (lf 10403094669) (lf 10403094669)) (node (lf 12416639157) (lf 125352782200932) (lf 12416639157) (lf 12416639157)) (node (lf 1826911) (lf 8117423153333391573004) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 8117504231320823922724) (lf 3162391) (lf 3162391))) (node (node (lf 88859811120685952419553286) (lf 95665028448302) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1548465) (lf 1022408384944848918) (lf 1548465) (lf 1548465)) (node (lf 135805324288199) (lf 891794094777696276) (lf 135805324288199) (lf 135805324288199)) (node (lf 3293511) (lf 8191291220809935880252) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p28393 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x202e41c88631015460642c8834a2ff15d42c29112a2fb0e2419f475590c21d540354811902201aa8abc06b22ae07628bdc6d90cd216d419f833d03a60ebc2e6872b22f320cc431886ea2ef053404442c38586084a8bac5190a4206e23bfc8650efd45c63919170a2e715d4885491d8986141c48e47578eae01aa5aecb5d0f051dde4338776a2e3165c8b38d02a2df26441d989a0a2db453c3a9516b81e204828b3d16722d316042c185851645459e3918b1b96362d7e5af8587164d2c6e2c4858b163545965a2857315f5458e176837b0fb21f0a85ac1bd0ebf42d43af516188a243024f9c3d513e5456e53d915b15551f4643187d090bf218c42f86b68ed321943b4481990322d76430879696672d745bb8b330b1a2db28afc3cf1555453e433875e96bb2d742c7914e96bb2d742c98b24a2bb0f448adc3d313d5223e1da83b3111d45663af88670f012c762c785911639455e3d087528eaf1d5c087884f0ef120463aa88611021455602782dc8f4721843d1496392c2258c044515381ca02228a8c1550111453e2c88b20a29b13e42098444a29744e42b6865d0a0213fc12c8255006541b60b5906ca293062479b5147862a0c4c88051458e420f44415481590c62052416c82d101d435607580888fcb1fb43f2483b90b220ea43bc16d03691cd639083d121a91ac643b87df0e3a1cd4358839ca28741e443451418d3a0b7c16a513f90da20a286fc5b721bd44f61de90faa2771b9c3438732a273194c367856c8be710dc2f9504b88e20222824c72520920eac8258313062a44123c5c8650f1544de3cc90bda17a01aa824c7250cb609841319048a26b1e5c3ecc8610fb144ce1de9128a2630ef4897c16b21f5206e40d87dd904a1f72896c4f30a1d44ae34087329097212c31f51038e4a1b4c1898315220615ba3a4c74910d543ae38f847d0cde43aa3a7c74f10d21caa87dc72504ba0f841d4481d8e3e207c40e90faa25305ac88d51258cf24492893c2570786449605c8296903b2074399874f0d4621a4394512390f2207287dc71f0aae155431b90fa8e731c7439c5121905216c2839c68d0e71201e839880690571bac39b481f8e3621dc43d874f0e9221a440f91208e971d2c41550bf80d642fc1be51218aae155431986a70e51447e34086eb0e65447616f8402a2371c9418683eb074d444e33891130e6514ce392817d21ed14b629986c50a594466347871d0dd60f5439a51178e3a1ca43de91158e3a1b9c34387348bf316dc2fc51138f7a1cba888c23704621782887c5bf0b86084a829d0530e65211e3a788470c7d443631f886910f2211a411c74b1045442e2c8871d22121ca4434874f103a21dc83251098b2211fc346871d0d461a9c39984eb0aa5441e436881ea20b1224881c487006544062428481006513ae275881ea1ff136434f50fd89b21a6a871d0e310f943ee3578732a1f317042e18032a1ef13e42ca856ea1eb1ba42c98732900b216440250f38d3a43c6435886d10a543be82788508f73199c870869d0f7221e442850ed8cf24252875c87b0e92207c43b874f10d215dc39486a70aa543a634090e78e3a1cd2872c6fd02620da23ded0cd10ed1d363a687bca1c7218c41c50e184920b8415b4849909218fa86fc4370bf1437639d90dba1960ada86cc3c90525435e05c8298a1ab0c0c1ce50d38c6a18f434f82a30999434627c86fd0b2a04c429a47338e3a1cca867c81d219b21e443447bb90b21eea865c7bb10b221fa864c2110d260852863c0f90235431602982110d264222861c6f707121c62860c37b00d642fe3ed90bd909e1d5a85dc40b088d0d0e0208231038a07ba19cc3390d7e0d0a85cc05304660b0c10850b78eee42d6433879482cb13e42b4416382ca002c0b150b381aa06f2858c0ff01fa1b52857c003000a057a856c307074942ae1828368a08b1bec82250a988ce13a2853c5130a361b52852d0a51dfe08bc78850a5845608b478e50a3807e054404450a18c0211ac847509f8b7e180c32e509d838a07b284cc0552131426e79884571e75425e119823105253d1684b8f4508b23d5284cc4110889425e230845d1e7d425639282570cb93b867708efd043a3bba770c22304523b82847c053211d424e0298235011142461158374a11f08540188448a11b119c276508b80aa11ac04447a190ce1e8200ec053003942261188053038a0852843c2c32109007610a801d011142160298233042d00060078003000201ac21c87510ff721943fd508387260e54044508188ea022283fc17d20fb0f8c837417b80fa150a0bcc17902f600ca83dc4f90e4615bc2438446a0f321e43ef50778e3a0c0c37583a120b61cd283ad0610b5941ce43c882689d71d2443d44e589ca0204275507189aa11ec24d5047a08e15ba837c72520db095c1dd83a8a0af16d436e866d20ad177e2de85dea0d7100c0e982df04e941a639184830ad9419e09881b4a0cb1c74346847f0e661abc2a9506387220cf2830d04f104d417e2118032a0bb1b6c33883b70e55416e43d87e190da1f8282cc3010739415e0eb85cea0ab1c7440e881f0e9e1d24434887b0e5218bc39950538c7e21ec424c86d10914146181839ea09f21e443b504d8e962202825c56d0da60eaa824c56d208f13fc2808032a08b16fc349820f0c1d410e208844ca083161c23d84370991) (q (ReplayFast.packedGroup 6 0x47ee37c8608a3f30edc39851f7860e0e9a8fac6110c1147ce12e90aca3e31b6c39651ef817219e412982f3052d47b606e9137a26e06f2831c6e120c547ae32d8296a3d30c1c19e51b9878646e28f3c1e923cb19dc2f351e3890647528f0c24b06020e7a8efc25707494776241857b0ad9204640884e2a3b721ec3a48728a3b319a436c8728a3af077c14951cf8de6473a856c3b9215946ce1f091b2a3ab19e405c84baa0ab41542a986330c6e1ca43de8732a3a7413c2a986370e65474629b84310a19473e31191c58c0e183432086932222471410851cd8f7a1caa8e5c6930c0d47260e481eaa38f05d41de9048a38b07142f051c3881611128e0c57922d61354889d11310e546fe11b8210a37b441c2a9406b88361fac03544258cea10942ef51bb848618b28dcc257075546de16c82db04b608528dac7b10ea546ce12e83a4a307460c2ab518781b646163a987b105d9460e8678730a2ff0bdc17a8088a2f715cc870516b8af2452e3378728909f135442751138e9616b2870c47d0aa54376120862ca1af11fc2a950d385f60be4044507b8ea61ec417750778cde15e488b506589f2159a82cc6690e6141460a290c0a08f00d48c250418e3645ea43cc723229521b634890d290cf1c7486e48658e36444a431c71b22fd1ee617087b890c31c8c82345f38dda17ca42ec05520f521662c8906490af0f4483b484f8d1241022fac5b70be92136392918690971c8482c4845809245aa161c0530585210e186918290831a1487048338cf2435a415c71d105517de2db85f68b9716d42e541db8072076a0eec03903b9076601c81d8883b00ec20e441b8076106a20fc03b083d02b601a80ac815300d405440ab806a02aa057c035015d048e02481228243012409041258092049208fc049023d044601b8110817f011c05f40c1808e0302061c047018507ee02581fa83fb012c0fe41f9809607e2089c0370225108601d842083ff012c0ff410f806e043a418c72120a110ee026843a887b013421e4439809a10e221fc04d087d1cde38e8736904b21b441846b790f21ada204c87908111d6643c87588e87213c3a147f5909e1fd23d7c84f0f5d1e9642787a48ec7213c3b147c5909e1f123b7c84f0edd1d0643087408ffb218442047f390c21fca3d6c8610f591e0e43087828fdb21843fe47d38fda1f4a3e7c7ed0f9d1ede3f687b69027216442541c390b2070a400c85910ad1f2e43187ca8ff3218c41947eb8fd61fe23f8c7eb10891fbe3f588128fd31fac40047e7904a210a3e3c8250fd11ec641287c68f5320943d847a7904a1e9a39fc8670e7d1e7643387f08f1b219c3c6473d90ca1cf23cdc8650fcd1d6e43287a88d6f217435b463f909a18fa204c7ef0811070e3ce81c28eb31e6c0e1406b8eb601aa3a9c75900d51d463a9806a8e8f1d4403540178e8e005a3a1c743002d1d163a280168e831d0400b473f8e7e005a839c71d20e50e76390839c87431c841d0439f8e420e7a394c71b0e511cc638d87308e5f1c6c397473b8e3a1cea2abc71f0aad156e38f855a8aa71c7c2a945558e3e15522acc71f0ab117362da85cc8b9f16d42e751ab80aa46aa893c679224d453602a914ca0db1c9483650c584624312864c053219144462de9110a18f00fc86350bb80aa42ea87ac68d21e943de39190f682cb1c8c0b250ad8e4a42b284ec2312139428611b90a08423014c108421380a6084a10ac05304290866029821888930154224444d80aa1132223c055088d111602a844488970154225504380aa410a10bc053042d07b602081ec8ad71c8c2b545698e4615a21d6c725075915be391856e8acf1c8c2b3456d8e4615b20e8c5c303a110562e084148193013c064460f8b7e183a099c051026502ee01e80ba823700fc08d45e18b7a17822f2c5bd0bc918362df860c8c1716fc30546098b7e1822303c5bf0c0d07ae02081ea83e701040f941ef808207ba0f8c04103e110a60218428884f010c213442d808610b2215c043085510be021842e874b1c941d243a78e4a0e9a1d4c72507510eae39283aaa0bb1c6c82e45e38b7a178a2f3c5bd0bcd2dde38d8b76a33f01048cf51398e4644e2887c053221d1cf639e8016a363028c32e410d80d604343bb8752a35f11242e084130da913f627d84fd006546b632a8653014a43e2826c367035a0daa7fbc19b032e026405d4f9b9fee17c47cd45f58d0e17d2407c71d0d1a133439d904d101d46ae2088446a35319b40eb827496ef1c7c38e8b76a34f015429651a388f613542664b678dce1ba45b3438d871a468a8d2c58b0b122c82592c58b0b0a2c928d1c38b011146867768e07063e3c6a8cfc071004607ba8cec05100a60dba8cdc6f7071a049c1b4519987220ce23a7c71b0e9d465e827882ea32b16dc34586ef2329464e126913e90731bdc41c513f87a6464a435d13f10d546560fb85f4a3271a3c358c71b0d6146460a090c0a19b1b64334872b8e361caa3dac8590f691cb638d872ca0b3093482c46b18e564334358480d90b220323efc58f0e651d3e3a787dea31f0c5c36a517d8dc245f28c6c721049a0f3c1ce4835807e01048c647cd906a21643e6518d87220f1c19c517d807e0104182917ca317075c63a5189843a32728b6d16d00d5461e16082c907594616035916d015d460e1c483df06cd20e61c483e706cd) (ReplayFast.packedGroup 6 0x41c2ff4067889e019c9338f2e893f24642c8893480cf009c781926d0086019c799845308c23cc479d82412115019e02180271e0649b42278067048202240298ef3089e127c79a80511ca249b42a186f50e2e0db4789834b11e1019e02180271e0649b4227909b00aa102c044823900ce129c93c842a80cf113c9374027804e3554293806680d303849284067889e3cec84d846108ba3ccc79784a924dd009e24f8f3524da113c6258c4d014e4a0c773804100d237ec2938f3b2136118422e80551e663cbc205842b084e177424584a5088a147c28a86d50392019c6d880270066027c0ca406780ca0234935849f1e6a019c2818521108a3942013c027004203940648089238642ec34982050a3e18223b2c0f1021d1c1620985150889175e36a8337839207ba034d2831dce127c79a926d089e312c62680691e5e11742288f3b1e621c142eb811b066e0cb436a85150a85175e11e802d21620cdc2eb81ee80d34a0c773849f1e6a49b42278c4b189a01a478f8335023600bc21585d90bba426c858851f238501a694492831dce029c936844f075e01a4789833102360664017842b084e17642528f3b08c23cca034d2891d5a023c032826f01521d943d887610fb24a0c773926d00ce01a43c7829d06fa0dec18c8345218e046c728802d06963bcc1188210a5134a0c77382df24da03ec08d81810662100a943c111001602a2941c1d3089e149c79d909b08ba3cbc205842b084e49fe33a92798dbe178292ac31902350d66281854286a30d641a886d48bf71e8c3b080a88a4f127c3888f34893f117c799928301ca36c493c845f1e664a0c0748d5501ca36c404680eb1e0601fc2938e5108b63cbc22a8f310816118c79d806700ca113c6258c4d0916127c2538445088e140c2f485fb0c021974779928724fe02b400892550ec14a1e133826d1dce17640e381eca507149c728845b1e5e1154798840b00aa118c79d926d00ce01a4227904b046e08f41218ef31dce3c4c0e0834b088a111c28185e903fa1ea43c381248a4f116c797845f1e66113c2938f37094a4a0c6d8928581ca13a2941c45b1e5e117c79985271e6e129493cc4631e76116c79784551e62102c22784290bb23b9c2e2845f1e6601a422384e90bd2180407480eb1de6355478181c1054e49e2940c0f3021d49e613681fb24f2076a93fc06500d20a9c04681fb015a453c3d5452788aa3cc4227845b1e5e102c29385991e71149e2938444a4fb1e0493bc777021d49b69368f3508b63cbc22a8f310816117c79984631e76019c0328069089e109c215848b095217142ec8445088e355477385030bd2180477981c124ee37ec0a581511ca23c4c1a581fd0f561ea48a787870246002c0555277a4da3cd422a8f3108c63cec227845b1e5e102c22386011de60704222850300ce49dc18f8f13029a3944078927b821e1dd43bf8844a4ef019c03481dd24ee044a93cc75b0f3d49de3d3877aa4eb0d2c0e081fc8bab02342ea5271a29e1daa936d26d089e49c4799927380fa13b2919c11124660482938c44f08a6116479891c31e5d49be2058426a4db49b47978503029e39440a98dfb01e20554789806700d2113c9378f3308a611847988f3b081642ec21586010b8a17647798ee70696070418f812303ba1e9c3c3526f80fa113c276526d80fa113c933c45909da3cca3c7c06500d209bc17445ff811a01942eac0c124d21daa269c0f702c204843c1878e820f113c6258c4d08a6134c22f84611e623cd479d80552176102c22285ff0a06145429085191ca23ce42628db10baa1b549338107036949ae9348780820f010c0338065013e041c064803300fa038c070830903923c0c6aa8ee704da02b43b08783108a046c6fd5267989a312c2298f3108be3cd4227840b088a14542308f3b217617fc2ea86d50a42394428185fb0c020154021806700d20a749358ead013e041c01981bf04b6499c16a87a901c609043c38089108a054c6fd45d58baa10aa935c4531e62117c79a844f0816111428c852102b206d2934d14f0155499e227845308c23cc479d90bb0bd218040fd8ef2a4cb023c054926382c21e2c3ae52618da21b0c1b5525fa1ce497682d839ca4b708e40f750f3a1e61ca292cc23b03d9495e37b8366a4ab1e0c0904bbb81ba034c5dd504b8086412a929c5d9085d494604b80baa49f15d45a0524da0063fec2d18f26a49703440678f08a49303740698daaa48f00dc01d80391c15491622f8d16a4871d4c3f38620a4833c347e785ab1f9148fe0e081d8a47b0a040f6523b8db2445a91cc043007a12e2830d0610b6148de3de872ea46b0444919c7770f0148c6347873a95ff135457f522f845242f2916c7630ef10dbe107836ea45719bc39752298d5e18dc2a95227910221cc39c87370c5e1a8c3945225957a13545595223861a1b52433c68f10cd488618683df0749487e0eb86dd0b99212e1d9884aa43b1a3c39c521b8e12181a8efc3bb23bd48661878212a42f0c141c1833aa42b094c32e521381aa02ba4d5c66f135548460f48340a41f291c26a8a4ca3ef0f048fb520d8f86482e3ec837ca4131ca43de8736a40f1be436a52058dc6177a8e7c6df239d47e636d867123f1480e04b8032a40319c439451f38de6183a50dc68f14350f861f091f2a3ff07a42f049ab8ce226aa8fed0e32329))) (q (q (ReplayFast.packedGroup 6 0x111a9e5c4b505954f26238842aa78f119c22252e383d64b8c0f753c588d61112994d32903794f0e9d68110a783102c2328426a77f11bc2a153bd81b2124405553bb811e02aa9dcc45308714ede09d822f023e0dec9acc7dd0f0d49f609b927d26b14ed60668491098a17529d9c08d276303340605135837a44d41bd53af821e4eb63bb93ab8f2a06f29d4c23d211517fe02685fea74f072418b5287a29e4a1a848c141063a42448f1d1e302254e9624a80aaa747012489b53a1895e109a277c47509dd0cce08d832706661b5204ec13f2501026e04d809d0cb94e7e239814f0a3a150a9cec4c501814e6e15880bea5b308c496c53998f2e06f29cbc4c301811d5e01b8756a72b101c2f8843aa727023424880aca4a312b4928516588e613ba165c2cb22ca15e457942cb8aea4592160c2c1059619729c8c0f31b610f5e1cc83d6a71f141c09044a181d2128404e80baa71b03cc18f8110a71709b4056534584424d129c4c46b0c0246aa9c3c7dd06e94e163d481fca707112c2268081005603220bdc08102f54e0610e81c103b94dfe05082c10191470e23291c2a10303ac840537d858a084c01480c8a6f7025405f48258b9a209441b5379a12e0b0c1b48214a6ef2ea42d58baca6eb33942d58ce2a6e7027c87c5371986216ac616536f87064be29b6c05100a649829b5c05102024da60b490f8a6cf16ac6604be197c231cc65b832117bd4d960678bcaa6c71a6462c536197aa050c62e535f89220364057535d863a0504088535b826e4d66078811ea68b0d1c1ba5341a68233e422c8d16a3134d148c48c86a6af0c8491f4beb828e04fc5f5535586ae08529a9c779021d4d46020803d05314d3e06a934d811e02a29a5c5bd0b86496a5f0d34b17c20c6c5ec534b863a0c7c63a5349991a0c745ed534799a216ac66a53458452088c6375343807600e463d534188c2117467751578382455a99fc0d501ba2ea2943c777250d4cf6257842ca6770cc497c53399a2e16ac69053378096011c5df5335812e0322989c69926254cce9998cb5043e3272999c22d0446322298ac46926294cc66898c5d18ce167c62c4d13a66234242d08d12a66316ac2d18d1ca65f2fac2d58be6a65b4c443ca532b9a1a1a646565329a1361e4a97cc5bd0b864be2993ccbd197612445cf53258b92313a991c13902414c86026804918154c7e06d907aa63b1b0c36785bf0b82111c298530ba63631849858c5ca6374c6c2d585a91a354c6e68685a71a114c662de85c3047a07ba2aac58109e6155298bc5bd0b8210aa98ac5bf0b8214642245313854e0baa988d14f01514c3e252846d08514c361a58bf8a617169462c52f3807e4bca984c6c30da216fc2e1836906d60fbc10953078c264c166438bf3063e3322981c5bd0b7e2d345ab861316a54c0663985c919754bfe8da82e8a5fb0d0c16a52fb81d2139a97cc23b03dd4bde6218c37063e2f5297ac23304254bce07d809921f14bc62de85bf25df0214041862ca5db11d4975c0eb09d947fe37191fe95a31624568481b86f6206c29e52e98c82192416c52e7839a0c5a972c34325b24b8e33b85dea5c3053c2908132a5bf102c21552dd8a4a14a436a52db846a0852863c14b218d4b660e281eaa5af0c4c13083a4a37f183c8df8606a5ab179c11e85dea5a7136c26c89f6a5a319d421185e6a59f19e414c521b8de6486c36a52cd8e061c3436a504982ea15ec82441bb80a2013c0dd52cb82fa440c0be88610759440e369910290c3196c130826310c14b2637590e6a58f08ec0f952c58ede1e42960c6e909e64b02961d1cd0e654b062ba90548be716dc2f950cf8e52433c86b52bf90e2200434d51038ade122488152bd89f214aa3efc6e90fbd15962b29048a57714cc0be865b07594ae60be83a6a4471c9491152b78fca220c87352b58dc607a4959c3c506751f0606b82e90152453c3e052b1a1ce18e41ce52af8df2181a956c23d03e54aae3118718a55310dc87a859310fe203426452a7860a1b52952c6810cca136c34d52a384960e72950c61105be1a7294fc1c504214a76363833aa53707a433b8292a533209442952978616045c19e52958cea12d425e85df01d218ac3148088a5271b1438c52918dee0e0c855528f8db60ecc395528da1de1cca945c4f923b947fe33b91fe8fa746540fb883d0fa60d3a944c9b90aea27023b9c0cf037904160998103820a040c36a40138026002c26180c108721fa43b9528384b6082c34982d4a4db426c3a351f381e2044225fc6410c9e12e225bd1f30c5912ce25f8647096d128e25984a30cb949ae18982610755499e088921586ea478e3ee877a9b631144203810f1b62106a879c5f103f5426e3bf811e9e6300d406c87469e5f192432d84ba9d2b0cc408d47898fd21e2245cc04d00923a52175c7530f620baa459c8cf11720f444594f1f88361fac3b34f1381d613ba779c0e909d93b9e08f801103f13ab62bd91e29ca3190432784ba9bf719e490a4db18fd61df26aac08700fe13b2478c61308391e3e33190f28bff115c3aa4527860a495a28fc6fb0d26083c304438f8c8e196c149436d871e100a1b2c4a1095a1972083c36d0d8e0d92033c14301e2141c0914027889e009c781806701d63ccc22984591e623cbc20584270916009c781806701d63ccc22c8f2f01ce35540718db1011a) (ReplayFast.packedGroup 6 0x23406680ac8a5b14bc29684fb088d52de99a81b2a8f316dc23f9478a84b05b4a125485890615ec8ee913909fe1404a42865ca47301ec03a84ed247152d62d48fc6a46b03c409b9234a37f512c8df54b3a8d612f21c0c30502320e0419e54b18522063419c4d539aa63c942488f20a95f054408d54ad8b6e1a2423f8812a95706dc863806903251f3e39687cf10e952a60b591f6a94f194c36a430b86120c2a35ad3fd0da918ee31d86b507394a8610592a0a94b1bdc37083830e31528e33a84b8883b172420e52938d7a4a4aa50c4610ea9527e0be83a8a93b184420b85dea937273c30989d2a9331bcc30354978d7e1b1c38c549588f6204aa49c6911025524632d8294a91f07e43d78784a91b021c109548b83ee210231bc1c50425137e26f80d50d3e18dc24d54898cea177a91ad235023d521e33a85e2a3eb16dc8fa518f805e00c48c7548584be096c01952b389ae4acaa41c489090e4ff401981df0675485e3709216a9031c0c199547f87de0dbaa3ec0c501d93cbe05c8f2f224951ee27c86d4a8f31a2442352d58062108c96a4311862200caa39c68328e551de21584b2a8eb083c1b3547389ae1a6a8fac6ed10bd1e9e08e8534856f1eec40082b70d3a07d48fa47458f4e1d12a38c61123fd50e61849438a8df03ec08d546d81620662a1cc255287151ae323865b053151a6020803d0521519e8f391ff08e2109a908c6650cc22c12371c6e32421519607380baa8c705fc14c54618ce6204aa2fc25d0751218643091030755078e37181e2a5334a6434e545d8c82193c25a545b88de10aaa2cc6850d39515e31194558de61822a29c19b01ce3fda0f1c6750bbe078c2f05443a5aa510c213440d881a109aa28c6df0c46473ca27c5e10bca11942058675084d51360a9811aa89701542218032a893184c5c2544789a212ca1b7c6fb06dd4ab6349820b03a24ab43045443a5aa021c2389442a88b4444109544383d6178282fc16b074d078e0f1905ea5ab179c96a81eaa88309741f683aca37b1f7c279858f237a21ea94ec6b92539475e12a91d6a5431a4c16a92a10c1150fe308869ca87b02e40cc510583a6173633486d90b990c2e369830b220a15ba2b3c56702f215a42b58501091200ca2b3c4ff090e159aa1dc483017219e425e543983be0742a1bc307237150d6243848902f200cc08b8196a86350c43698566a8670ce41c7829102fe15b2a18c56b0ace1af427f833b03be05e2a17c6930a3e083c3089140a85b41149e2851ea4b719e4967925b052d460e23e85772305504e342868f16ad20963308613104a504a8d4c3b704920b8482e91a928571edc43a51cda39a439aa13d28f2286212aa09c61323292c4e5a0847f16254a8e18083b12545206e0a4881aa52b1b7c94a51db8cc6476a968c66325a1205e0a1881686f304ec1bc433382a20cca90dc5bf2435499e0a09266a35f01548d752b78dd64ada419c3cb106550460a4837aa553118ca094ad18b0a2b42009c0d300251dce0a287728fa71a3495445658dde1f4a2aec55d0ac91ee634287b8a8130c0ca1352c98d024b229eec04128214e760a094088d570dfc355538d82824e329cbc0d327b94e2e06b938aa72b034c9cb539381a64e729c7c45d27294df609e938ea6af034c9c951f3843a4d5a879c0e326f9175606685d48b7704f48f945b9844643ca204c5b90811070e2dd81c28eb316ec3ac541f829e507a928c0e124a14e8623793a0a47f087491f4e9582a23a52293c3830a4d17ce34485f2a47b08e491e524b81a6492a924c0df249126ae33189aaa3df0f248f745f58dce17d2422c13710890b0e11982c290871bdc421529f84624a7a9bfc0e326fd4b7e23292dea66b038499a542988de4c5a8f3c6e323cd43160e290c4a177119485d509d8082427295bc3d1256e1cd2a13c24b07a20e728edd1db25914ff618593fca28f44048a3816f07554b468e692c890671b8c0f4883325a2096412a80330616045c1a05425890615ec2b554238c5e18d492f52b5860a0dfc95a5151847e4542a10c23903d5507e2918132a83b109c9f2842a8897119c225541b810e0204140923d005202eaa0cc6f90c1900b60438085042200b40995417809204f43aa520583d648140f651b181c603249bf91b0a82b097c16891b0a4a711c49295413845e05243aa5411a13a4b643718424a81f00ec3f98755281b002420d540b8ebe42caa04c31f0225501e8a793e689cf12ac27354058f8a1e62a01c6f50a6942061209080a803122c9e053ff81d6090417e53fd861200ca9fdc66f08fa15dc24b5095a37242549fcc17102de43e2959c47b092d43c6878869e8d570c1495942db88ce111a169c2db0ca20b4a31fc6ad0d5618fa9fbc6230a3d4fd6441873887bf0c341ef91dea7e721c48c085cea7df0c341ef93eea7e31afc1b453ef87120da29f6c663251d4fae1268856a0cb1654832527d81e249f23b2c1370ec94fa68a793ba86f30de49ac811ea7cf023406680aaa7cb19d42f0427d84fa19729dcc40727714f8e26093b8a7c307040fc401b8042006c0a9847301114f7e2348088a7bb02549cb53db806a03749d1c13927454f66383870f21614f5e24593baa7ab122c05553d3805e4f4a14dc31f06f90a46148864905354f4e2908444a7a3048c93bc7890879205e29e9277102d4f3e30093cd88d6)) (q (ReplayFast.packedGroup 6 0x43041bd80cf01b61f5415a82b90f3609341ec45cb999231ac65a85cb0bee051406d91608f9b18442de8b7f0b86275c189866d242e29cc36e8be106020ec408587ccab5f0c7418f8f74ab5b11cc27655ab81aa56a609f81bca2a711cc8a955a78cc6442aad1d13b21c617e2106c031041a111a00cc16b00310fae33b862324f100661f5830d0262510403a80192b45569630893e4ab4703240d85479a8f23bea815d0331bbe130c8155539809e0144a9c55a180de01cc2a154799ec217c47a55201849619c4a3c9200a75301049d453d388d24f4c97052b9860e4ae25adc5890b0a2d6aacfc05100aa14d23d3c6e703ee44641ea887f10fa20ec3e887a70bf153660b690f6a7bf167c7995239898a17528b1c05527bd412632d864924711cd61de90488c7308ac8b142bb90f61f8443e87cb10fe1ed48c0866d04960c041d886dd03ae487c39a82750646560419285cf08ba08b48c842b5857618e415a5207876a092c1e991158d1e1ac242ec85d240e43dc24494d88beb445487185f4ab3b119c22454ff86021b6ca7f54a78d521caa376c6ed21bd1ad637087230ca6122435a456f8e46529c2b754cb8b6a532a92ec0b3097944362da8669221a43323a7c74f073d18fe31f873a89df03a427750e7816a0a42358c6b121ce1aa492e50e7a1ce1a8c358559b876a5022accc6630e554ac637592b0a78b183c30484112789565e3319426ab2b50842014313847a07b2130c31304c20eb2ac9c1d718f1437e34490deab2313cc2c786e920a9563e1f1906ca8f70264019523b8cd248ea405c72328f5133e2fc880b099d56363708041007e0cfa5afd16916bd55a61829568a01f168c8075143a28654daac5c22505d21f0c3d18755000e07628abc04b22ad52ce33c94b2ab132b3c1da89c2ab0f09b41744265838e0992ac2c4b5032212e2a62c65b09692176a6290d108d2217255cc5851571560e2b891d8ab0309ec06b8274a70f4e1c3c351d3a246474aabfc3d3049a219aabec6810d1e2822abdc3e9080555e60c384b49063092c4185423876a508aabbc3d30e7155d612694928f4f0d3c21887a6aae7184c3c755718d021ce2ab7c0f32adb04fc9e1556b8dd6508a95cc3b907c64ae2ab4c37f29c9559e34685910e65559634186851405558e2348448aac31bd438c52278ae643ac913873710461abc8bd555f8b121ba4895555d845e051489b555b89b2198c2d6886b0e515566308921eaaaf15d48ec55558d4e1ca28abc21d22ad3b9e3c187ad1dcd554e04680beaaa311bc021804f01c64542aa7c3c3225d55360a180f30219452e411914aa8f351e4434554b8b9a45e48ec5549a2da4d3aaa3c0f10ead531e36894c6a8f31c7ca3c441d88ba107296ac67525a950461179410a5831614960401388a6004a94dc3c52535540e3749502a40f1c8c90345f98dce17e282fc3e320bd48463319210a43f19b490f526d809649b2aa2c47d0ae6126aaa1c13f0ead4636a5c80e303711f8e3f1918c8c6318c494755418762276226fc0db09bd47760b691dcaa7f20a42d650fd8d0643f2a9ec67f0d3554ee1e789e2a31b0c0c8c6553982da06ca919c0f1246554de126839caa6b16145a15533881610a2a98c4db0cca1a7aa97c6810d3554b606a9136aa57136457655298cca26b2881c68d22055016a0281bcaa4f162c57255258b0a15d4904474580721d149c04a1785c2285aa4ec69b293a1262a4ac66f29291546409855110bd548e32784bcaa431a34587551f8e42092c333881295d7136426d8aeaaa3b136c51f551b8b1641caa8cc0db226d52ee39d85912975545e3c38120aa2b0fa416a517b8b0a45eaa89c68d1499544612595108e771a342c8873aaa071a342c9873aaa030fa40da542386060f44a11872b2a02540aa88c681256d543e2008292a7d71a3c9f5550d82ce04b40da54d589fa4404a6a8032aa1702cc24284baaa0b19d48809505006509de3da8276aa1305b40cb5507829604caa82c4230969540ea1191ccaa0321a431c90790e6953de12694fea40f16fc90351e783d2479c2578290a55f1a4c9574021804253daa7fc39d22861cc2a58c11b010607baa19d4b1286553f634092d0a87b15eca1e54fba896183aa7cc6630e5153de037811aa9eb01f417e54f386923fbaa78c051009e06c294dc2f3253547162ef93c12389481e27c9206a9df092c95b54ed84960ec495b54eb878e0cf2950c25b254153a60a68132a3b71a048ed54618af6212294dc25325354aee390824b220711eca3047df82fa165488192ba89d713ac3ef54e786020c923e6c1d7243e1f34192525f87a61a3c126925ea9cb0f9c87254e3a0f220baa70c30506fe0d9aa6fc25f05b91a46348847b108d524e23f949296bb2d7409254dd8ca20a5aa6dc20906cd53663698311090e15baa6bd335036d5356a2594d3884610520b9c173091215ba833c59502da419a2fcc6870bf1417e1de905ea27f0ed41258671227d53460ba83bd2235533e126839ea99b431c0c9543b8af650eaa65c661102543ce11990f2a99308cc17e54c78d7616f484e833aa98b1bf427c81310b2a14ba188c30f062121260b681658b2a0592194c3290da918ee3f0863b1091530e020803f0681530634791cca29721cc8a554bf83ee17e2a5ec68f21cd42ae1f790aaa97713ac86b54b9837206d404f80c8815b) (ReplayFast.packedGroup 6 0x25bc4b58ac9074215923a6cc07069632322b2c5bf0b7a2dec32a86d10b8642b48ef8a6f13a607c4ac943a187e64c9215ecaa12606093418185bf0b860ad414e821912d21a2c0fb8565232a32746458c8f106e20f41fc87e10e9a322461d83a1057a036c07b8773012a1e4c3b4877f01824c8c21b930919252a8698185bf0b860ad414e82190b7a2dec5c28669284e29bc55085bf056a5722550c5bf12de25a464e8c8f07f223924f6cc6f12d2195436885bd0c861aec6468293067657024b4c2b52baa0fdc55089ed2bbe0f3c4b48c8e93db27b436883fd0caa0fdc1d285bd0b7e2b74564861315c125a655086d107fa19541fb83a50c96100415a95d505aa16fcaef95e11996577c55081f70b7e192c2008655056a57541fb82d50da20ff41d295dd13da2e0c1c8896907662d92550c9ed056a16f42df8aa1154a184c55455e1879e5772aefc9ed0c96100432a82b52baa0fdc16a95daabbb2b240fb89f493db1b441fe865507ee0e943258401056a575416a8713193a337465a8ceb054a27d44f688cd07320d3461a936b1835576e2de85bf143e288c3098a18abb357646295245a48a118c2308d08a48b4914690530f8b7a170498755d9987617c463553f38cd21b649f991d8abaf11742318cf0abab16fc2e192daaba716fc2e08446aba3574498087cd12da25e2ae8c57d05961f32ae7cced0b9231f2ae6d3f9288123ee47d896f03ee23424b4c5bd0b7e25a2ae5d2f518d54c9632a86d1264954eea9d8a3cab932d4c0fb8a94a79b1b649e6878ea37716f42df84752375538e90f94e32545571e2de85c3231557165d2849319dd570e61f826b188d570684a916f857229d284ad16f076e0ed451e48e78c96194c3688643147a239c84a8990ab7f233446893f8ab7b2e5461f826d186d22b645688a927f156ee0f6832f052d56e611b8212ab6f30dc621831b188d2c0e3298643097a2c0c6568c8504da2ebaadac227045631c2ad9c3e7080556c61018244a9d712a421454498b7e17042908448a79b194c3218571096a4c04165496d8af22bf24b0c5bd12c225b29b6c66f0af21cba995d05d251e2682992d3f907554c1e36186d10b7e170c1b482c324c14bd69928c36a1234d1c6234969a8922e0215ac2b516b12396368958d0caa16f432185c30d760f1c19d9297062643e4058829685732e040eb89d8856b0e2415a834526da0ae492e94eb11ca25a46648bf321224c14643822724ce03bc07990f902d230d2848c5bd0b864d2c0f88cb50792424466e4969856a0ae492e94eb11ca4db436186550da216f432185c30b824f345b28969269607bc0f88343010e020c1e4829706d602c4019812f0a852d962de85bf265525a615a82b9068a1b6c5f083af07fe0f24acc92f725ea21c441d896916c925b62b8857526022dc24b4c5bf0c26186430d81d712d225b46398c71028a036c86048e58b7a16fc02088e512c24c1c4b55549863e499aa75c5bd0572497498c8611056a198c52e86db17c20ebc1e4959910e2460440094eb243e43f459554eba1fa26d292ec6d10d7653aa15cc2b90b7a2d32581c5750af22c0a84bc6530c8649725b9c57516e50ae615c86c30da2431c1f3836885731aec36883c70676074c94b936d057200fc87c86d9212e5524ad893cd0b9a1fe4437916b15f956c601f87112b624c0416593031a4d4c062e185c1260156c601f86c30d9e1b4435d8183031a15f48d681ab0add55263298643016612f42b891d910e2460498185cc857350a415c549b863e320a33fc6850cfe287a995ca6d0c2629ba5b2c5bf0b7a2dec36894e510722d940fa86ed16550ae69b686c30da21aec86192f12656412c11e82370572485a84bc37f0d86195436886430b7e170c1b4926107ca0fcca63909704252cb633f868316594f3635d861121854dce67d8ced09222e9a9b1c30107660c8a995c5bd0b7e020403f862ca61316fc2e093cca60305e489c52f58b7a16fca4d427f8b7a170c13f918b847207b24bbd32b1a4d25c66359363187d1f3664285c919e517de6278ba51856035409f9548856b0d1432a82b524422b842fb87cd071216f45bf897112ea16fc5c18977196e311c6508cdd045e051406d8615218125de4bb8a7307662e1a4bbc97712e6195432186bb170e0ed44eb829722c34a5c05890f88f9b45841fc87cca2c3195415a922115c216f45bf86d10b861aec17a82f303da275c1c4833b14e60ec48c547cd8b7e1b0c36885c307124bd41b345f78caa0ad49108ae10d861b441c487cd0bee0d9c201823705e6443a2fbc5bd056a0e245bf865524422b843e68b870db2184432183f90526074c2e687f910de45ac8928b0a856b0f9c2df85bd056a0e24361864b0caa1b441b48367046e1c441ff862d221e11d416c81ab26610ad61c485cb056a021c234846f0b7a2dfc4bb89730b7e2e0c361864b0caa1b441f394e526120d9c5b5812b221e43e406382d905e62cc484e843718fa34142e48cec8b971b0c35d871887b304049b942b592ee25cc361864b0caa1b4415a83d9221e0f941b4814f011245fc06282d887b31b0c36882b987e60d9a15ac3af07ce086c2de8b7f12e225d42df8b83068a1b0c368836703ea080c118823314461a2c5c386690db2433443891810f7620ec2e5861505720ad498b9300857316f45bf8c370b924c5c62742b5828a)))) (q (q (q (ReplayFast.packedGroup 6 0x19542df85c30b8219fc10a8565180e021c03c82d9018e00cc22388cb055a0a841cb8969057a0b5c4b782b50cfe301c32583a10caa0f3416c874d0b7e170c10a80870b82111c30a8079018e00cc10d85bd03e20ae4639915518e231f461b834906e6013422b80db17fa44dc07c803717b11d361e68402857316f415082b9057a0f341d086150b82170c2df82b5055a0e5c4b7867f042a01e43258655180e0b640638033053a07c416b89690d861b3c36886bb02ce1d343b98109035604b42b7883d16e61bbc4b090cd03ae21c44da89c91076437a41ec2bd079a0e8430a85c10b8616fc15a82a1055a0e5c4b7867f042a01e43258655180e0b64063803302ce1b4435d86c30d9e16f415c896905ae07c414e874d0ee604240d5856f025a1b6c3968871107620f40eb89d3136a272437790de907b0a842de85bf16f6273c595920116e11dce1d082bd079a18542e185bf056a085403c8c07010e0ab42de82a103e2194c321818f03164c0498b84bd160657444e7474d8b7e170c10a821b180e15949828cb503162f1233fc3a1057a0f34325865511a20b521d0c5c3055a16f415081f105ae0af415a85bf043219fc63783a1072e0f3c3a6953a8cff170c15685bd054207c416b82bd12d20d1c639883d0b7e0ad447d82d7057a0f3432a86d12bc207dc1d6896b27f10e861d085bf0b860ad410c82ad0b7a0a840f882d7057a31bc1de953b11ca075c4d043a18b7e170c15a821905420ab416b82bd079a195436883a512de577464642a1855a0b5c15e83cd12d20ad436885bf0b86477c1d082192a7619fc4fa95dd19160d245ff82a10ee631bc18d88d187fe323233fc5bd057a0b5c1e686d123be0e8447285bf0b860ad410c8969079e23344688a25143246545b282df04820bec51192f1209619fc84093cc96cb0af415682d707420ad44b483cf143216fc2e18219232a4c6432a864321b128661d095da91cb2b741e78a1887430af41e682ad056a0e82465c2ad05ae0af44b485bf14de29444658cc91a0a0d2421b8c1b025a2992465c2ad16ca29ca1d0c3a10caa190c17990d8907b1d344f146158c961954027805305b90e8632586550b7e42249a582d4855b16fc2e182b5236608644b482d7057a0f3432a85bd215a30d44728349068e2ffc3b98c890542287c4658a19119e289415691b30b7e170c15a82190caa0af41e690ad05ae23941a3834917fe30d40288773054220f2156c22b0da21aec19a8bdb208230ec0a086150c26461a150cc8917120b5c15e83cd12d21b0c36786d10b7a1aec1e782a1055a0aac5718add177e06740d58c250ade326c2018ad9075e0e823b9c1d305ae0af42de85bf2b8e1dcc1e78ae315922b7457092998db22092472cc3503a6195415e83cd215a16fc2e182b5236608644b482d71916578447287732b8d23968d985bf0caa0af41e690ad05ae170c15a821912d2322caf088e52bb64652472c5bf056a46cc2e1821912d2322c47d88e4986b25a436886bb186946ce15e83cd12d20ad432586550da216fc35d91b305aa422461ac3c706752f168aa8c35178a2ed28f4c26d0f8146ce15e83cd12d20bcc1ff91b28a9f26842de8add12d2170c0f8854f147946ce32586550da21aeca63833b2b8e0b528caccc9068e32728aacc73190e0d1c2b28c6e99974dd462542d7856a2a5215ec2b5152a0b5c1ff82bc980f16fc2e182330429239e4738053180d20de41b8c42980f192c32a83ed22aa239e36895cc857b0af44b482b50b7e170c2e083e911ce32e46518c07042a4224ada808718f2111c01c8ce11896013422b81452a3130a601f85c30b82027c07d803296ff198c3348b7e980f192c32a82d50aca33aa5e2c26d011e1f0215ec2d707922f1415e85bd05ae0f1c4f1874d07e631e25e2c5bd05ae170c1e381f0970706a4084474d9432075c4c245658b7e170c11b821485af0af42b282d7199625a465b874d0da21aec6148c071706563419e80f9035243e46238bc5011605148b0c0cf212b27b405f4b8397060fa44f14c29970625a465b82b50da216f42df85c30d7601241a5813b191a085410c82cf210e422410d8237178a328419d8cdd01a2238c5368b650c2a46125c1c2b50b7e170c5c18c8d07d208625c1c969196e0dcc1a58c07033e06a46148c47178a2a96067937b13db1da43c981bc8e9b0144029874c85af0b5c15e82b50caa190c2df8aa113da0bcc149908911cd27b632a86d1144a278c1d989ed13e92a8632a86d112de46cc4f6d5bf075525be84a8ae32a8229d216bc2bd12d21b4435d833b05ae20f2456cbff183617c4605483d907a1aec4b486d10676571c45648e78c961954a8a48adaaf6283241ec6bb12d21b4419d81d30caa190c3b982970da2563435d91608ee716f42df82df05e628645128a232bb619a433f877285af0ad42df90890c9619542de85c300e2013c46881ed05e60b5a41bd30d18751dce94c85cc8acb16fc5a9454f83ae31ca1d0c54f22190af615e85bf0b860ad414e82190b7a0e840fb8c8f07f20fcc2b28add15c627b436c81d3104a2b822b2cc8d1912195436883ab0ee615945cd826f11591596646896919161b442de85c30d7615940bf833d03e226441358c6e8ee71b4432a83ab12d2322c321826726a20a5c2b286d10caa0eac4b486bb11ce05fc8f4456582fe4d221d0c2bd0b7e) (ReplayFast.packedGroup 6 0x302428292328ee3019c65d81410ee206f23d6c5bd0b7e086c1178cf908ea18b23b8c06719761e5c2fb8c7b0f5a0c643b847ad80ce32ec085867f194a08ac0a080370b7a16fc2e185c1263207bc67c80870ee717fc4e7477180ce32ec3ca87770282044a2fbc7950eee4e721a9c5bd0b860c4c1e2931880cf019c6528c4f027e20f43cb88d100ce32941168c4f01b604fc3d680370ee61d52061c08d0151019e06180670eee16f42e18353174a00f404c923d030a31ec6668321189e04fc08880ef01e243e40288c0886a7019c8a788fb06a62f1c04680a904ce571c2fb8c7a86a723ec1a9806711ca31ec627813f250e17de1398a1886a70c6497c8c7b06422862061cc4f1856030c5d28067229e04fc9a785f70a9e10d466640c3985603cc3d680c300ce1ddc627813f02220c6497c8c7b0ee20d4c11491bb19f11dc606187710e2e33e43b9c77313a51dc6074803d19e2575c3b8845519f20534676824321151eb602587ad2baa32422fbc0f300ce1ddc088831906424be463d4353985603cc0338777189e04fc088831925f231ec1908ccd06a610d61fd8ca486a7313c09f8c2b006e036c3aa876d086a2f1c9bd82a70556324466f83532ba910d6627803d02161b3c36885c30b82013c04b8033021206ac67a85a10e2a33c2061c10b006e1b3c36885c30b8233bc4b480c31922012c1ac8435194a087c627813f1196337c4b082a7178e013c56e85f7007a025c5c180328bef2b740618c91086a329410f804b12d200dc5d2854f0bed2b7621a8ca50186324401b804b06b2087c627813f19de25a44658cdf12c20a9c0d18bc692c333bc4b089692309232e10f804b054a25848c2454f8b7a170c133826d24b231ea21acc4f11962f1c2a78ba5011a019c0618c9106b2012c4b48cef229e00dc09f843518f64f9c10e87550eda1354060454f87f6170c2de923d18f6030c64880670f421ddc666832123e6099c56e80990a9d2b76329864328ca12d40c3854f9856313c079854e9197019c1ac8777009e239463d8c4f027e232c01e809721f203bc51e8ccd15430c840884a3d8ca6190c1428191096a01a2465c0c31922019c3d0835911ca31ec5d288cb14330fec66649f5ab8a239e0c48cf291cb013c11f8067229e16f42e1804125f207b491e831904ce2e94943934d026e30ac1ec8c08919709cc8f940c392d233bc11a910f0186037c0698ca5058a2f1a061c0c32baa0d5c60481370f5a0d1401b90bd0f0a4d6a061c235221e0a742de85c311961e143b788e5194a0b145e3955301862e94261923d19da31ec984822919f12396aea822526de31ea033c78100ce232e46595d480cf00dc648804b11ce302409b88e513a61d44033835982aa33ba033c8e7181203c41ac806691f7035462743598f0211cc2338cf126fa33b20aac0dd189d019e64888e7181204dc472803700961e044e987510d861b4436485bf0d760554678931d235e33b447d806682ab32444738c09026e239401b804b0f02274c3a8815506b203c409b812311f70d3466f83f511f632924e9c5bf0b82113c3b8871719f2115c4e7c44719d91dc622786c30da21b242df86bb19e2115498e877092d325a4677496b819a554a4b4c45f26821c5c67849618d322342473cc910802329410f804b006e1c4c67c877311ce1d4447dc0db189d239e09f8c4e91cb088c468c71319f1141628185bf0b8214142858cf12ac633b2465c357068a4d6c60447b18096088c3a847ad80960124648835718111dce22795d708ae1d36a248cec8cff1b4435d827f067a4d2a086c0f102190b762f88cf884332f1c10c82dd1921086606a85bf0b86086410a829d0f7e1da4aa942dd978e023402382dd0f06051406a80350b7e17041108755089e19fc3c9876927624e6c3b98cdf19ea111c0d68ced181210cc991467f828a42ca2a7c13f022110d6ae38267015108562df85c3042a08648448c0704360a742a742dd978e033404680a7008e16fc2e1801105ba1d340cf81a7181233d462780f102722f8c3b9876d0ed6453c3d684351922086414e867e8ee702342df85c127264ec467784c705b633b221ac035086a32ec0c0933b199a31ec13980a8886b1e0c36186d10d9216fc35d8221069607f43aa8125089e140c21a8771a35e33b23a6c0ef185603cc07b8be3181200fc02891ac83f308841a581f88cff2f1c06695530ee21ec42df85c3042a4224603821b0a9f31ecac38ca485bb192c32a854f05ba301c16c454f978e337c1d080ef0b7e170c10c8c910a9e302407b834d185622d445893688a9f2f1c66f808d019a153c3b4879301de029c028867f185646b4079803f17c519fe0288c4f0cfe00fcad58be28cff03bc9b443a18b7e170c14e82b10741153e2df85c3017e4e6c14e83a1843232421b9c14505af036c15ed40505d10ae606780db17810ad61c495d4855b00dc89b42a18b7a16fc2e182b5057a0b5c15682a103e20e8414e82b907b61e6c3c9874d0ee619fc10a8c0700f2239c51e8add1342153c1b981d718e230dc41ec0db03791dce1d0829d05420ab41d78aa08e9b0ae41d082a1055a0b5c15e83cd12d2192c32a86d103ea0d341a382dd0a9e30140ce83ac85730e8415082ad05ae0af41e689690c9619541cb896f057207d41a382d507fe32da15cc2a1055a0e5c4b782bd079a0e8430a82b50c96)) (q (ReplayFast.packedGroup 6 0x14c10c89250e22576230ac9210acb059c4b041558ae2194c26880430d9e190c2e185c102b202542b68b170af215d457489212a1600cc0778155272914162de85c10859134e245842c891b16fc85d438d86924eda1bcc5bd0b8211b4a75435987a60a8216ec0510202258210ccc5918ba014402a82dd17f224746294215a4e202a20aad2c502c1048ea03879480cf019c5f1803f0246085410c82dd02aa03e41ac8183031a06ac8d6435980ce2f8c0aa80f9042a086416e803f19e64c04246415598120864678815519e6169c62742dd8d861b3c02880550a61086610a8503024616fc98a851d19da4c8460482dd009e014c5e38c91189e04e4067871119f2115c2f88223110a1d1c10c877f185603dc09042dd842a048c28e8c0906b20554679806717c6140c24680ef189e0b7409c951685bb019c5f1821502461474604815519e60d646278379071a4c5467686530c8616fc3ee83a105960b7425a84bd1976062c2828ccc891b00fc87c909705950de61c6821502461474604835902aa33cc98a8ced00ce2f8c0a9803f0ca616f432185bf0b8617042468ccd07420b2c25a9097097a11cc01980e9017203bc08b808903e20de416ed5d50e2e0b74648438d8c860854091851d181205541a2848d199a0d64679806717c6054c01f86530b7a170c2e082cb096a425c25e8473006603a405c80ef022e02240f8838d06f3086c63d8cbb06360de2246c15519e60854281806717c606040c58c4f18562e9409c80d501ee023c08f84d30f0215cc93443a1a49e2d420aac06717c6060c0aa435980ce2f8c01f85c30b824c040bc81559856055462742158246019c5f1803f0ca61b3c32a821500a203e40d081ab21f20294059818d19e615b4165421580ce2f8c6048219185608540a98c4f19e205542d38cf28433048c0338be3007e1b0c36880fb053e05a40d390f9178e337c029919d0c2a32441d0834d116908560ac83590246019c5f186530caa1b443218c4f02aa33cc10a818b199a0eac10c848d2795153e0279202891b10d40aa848d19e514161a281390b7e0d2c3d68c9106fa422418d8c7a891b16fc2258ced068a04e402485a719e21c4438a8cf91976115c117834b192244dc8449342886b04e407b93288433019c5f1803f0b7e037406d80cf19de32945e3844b009e06bc676908119be43cc67c8399192217c45644215989e0554679813901ee05640918ba50332023c06a848d042a047c3c0914f0f1a02ac2b98160842b03541a2843519760d2c10c8c910f86085221ac54f086908661a28349043206bc66f448d8ca6190c0aa84bd174a33cc09c80f7269e1d842d485a70f0633bc678811f08e60d149428715043232ea0aac13900ce2f8c0c7818d199a2e9406a8155216a4d3a1acc06717c615140b68c2b227203dc0c7818d199a313c5d280d502aa4992175c0f921f107e609d834b03f20dec3d787da855306ac2984123824633cc67a859d189d048e0338be3024606345d2412399ea019c5f182a902a6313c06a87110e2a33e465d822f028a06f43c987970efe1f64091925506f90aa667a8cf10b42313a14fc04f18510a2e2df85c12b390556133827304de31ecae38ca48247019c5f180ef01f23024282932280cf048c0338cbb021608ac1138ca50cfe31ea091c77100ce32ec0a08155181203c414f8ba5051604441ac81228517019c65d85bd0b860c6418f831d18f6333414581f0853f055460480f100921dc46778067197605040858037171616f42e180d90246044418c831f063a31ec33f8343263207c46528c9124c233e49a0826706961a648238a9f05d62a9c24682a9053e4432091c0f1009233bc0338cbb028200dc2df85c10eea1de43bf90bd089e4d042298ced0892140c09183450696159464841558ee233bc0338cbb028200dc028874d0ee61de40aa88e5178e011c3a8914f0f4223ec63d831f271a044461580ef002207644b08ba527ce09ccae288e7199925862e185c1007a51ea47dc77119de055401b874d00ce32ec0a088e5178e011c3a8914f0ee61de4028810b0da2170c2e086bb008223ec18c833d022203bc0798033185602645d289f527cd23ee033810b0cfe32940238cbb028200dc2de85c306864c640f88c9119f2099c98948e58ee233bc0aa87730ef21d3402880671976050401b85bd0b86239465288fb18f601041ec8c2b01e6044418c831d06864c640f88ccd192233e4133828b0f622e948a788ca91f71dcc3bc88e5194a1dc467781550e9a01440338cbb028200dc18f938d022230ac002801107b21d4401e87a1174a09b40ec48e580ce32ec085867f18f64e340ce8c2a8ee71dc41ac877291a308cc41ec2c5221d1dce3b88cef0e9a019c65d8141006e1b0c35d90bd009a33b43b9846908d61c623b9c0370ee233bc3a680671976050485e804d2ba633b23a6c44f08be114c3a68cf08ee3313c3b88c2b01e6019c65d87730632042c36886bb067e050408887770f2a19fc41e8ca48ee7019c3b88c2b01e632ec0a0877302221dec3ee87ad06f9232e04780d701511dce3b88c2b00ce32ec3d68141021600dc2de85bf0b86170418f831d18f6333433f81ef263207c41458ca5010e33e41338ba501ae4d343b987608ee3313c0338cbb0282042c3b880db01aa033c6528ba5178e19fc01e8185009e06941ec8be119ea) (ReplayFast.packedGroup 6 0x17c45b741dd80ce1724027803d012e43e4077806100ca032c14280bb091607743f5877d021d077621080668223018403185bd02221dd43bc878b0f4a4e040ee8c251936003458e816087f706bc04b80cb01920b2414e8163009e00f487c80ef11a207ec2e185bd247a01840318c1b193a321c67582eb17e60fec08887750eb64f84200919487f72fcc2e185bd247a321c190930507f633721bcc067007616f42df81c10b921cfc0ae8b6e83f711d42144163812e032c06485c3035e16f491e8097009e00f487c80ef0d9e1b4408e8109031a0de44688063053a0b24216878702c61ea46128c2303f64f82216c0ef035e2344027806101964c8c08f8503051610b41a6834b19c232e49be823f02a2454c672442d81de323c649834926fa322c64b823f0035058e0d782c9053a025c0c5804f007a43e407788d10b8616f491e806500c6019c3c387810f521e343ce842d03f6323c646839902c6057c2b9800f083507ee2e185bd247a00f403180cb069a0d2c63c8cb9038208fc8dd815103f6022467584670be23382216c7c70f5210b41eb8c7927c2323a216cc8d27c231d21bcc1af11a2018403180cb190a32640e080c9053a0b24673834d0573523c08f41af81b6037406586cf0da20ae44958ca7009e025c01e90f906f204740d78cad030e063408441af81b624ac15c80dd194e032c1bc811d009e00f404b90f90c961b3c32a86d10b3a32c40d281af184e04241d68ca301920b5432a85bd0c86062c08b8ca106860e646388293146a2b1c0eb899a86f330040d58cb10b4216746558cad08e6139a10cd22d2775055622990bc815f115c85e406780ce50a4033821900ce1eb42de85c1267a02bc4d88229107a086c11684010caa16f432185c318e256ec97c40af80ce16f496f892106f22eb40aa80670f5a4c3c6898d0901ba491467f850509164c5c0578c3127b64eec608875d0ed24e5c0d58bce815f019c3d6930f248a0de44908bad107a0dc44b089cf0a0a122c0aa8d0901ba16f42e1808703062fac3a8914f015e099c0f68c8304e606249a34379907a019c3d6930f02aa16ac1bc80db0802329a1bcc155107a019c3d6930f248a12344e789b1028e16f42e088b5006e1d448a7842d00ce1eb498781550b56344c0a3848b095e2ea41bc93e7034a2f2a45ac1550b5620f403387ad261e491424689cf028e0dc42de85c1267a10b445a89611752122c4e9d3e90ea1258601b8039006a25845c749cf923a1dc499049b182aa019c3d6930f2671248603387ad0b7a170499e475781e61d5a41ec0670f5a20f40aa930f0b7a170421684af26ed22d65f38183185920f60aa883d00ce1eb498792450b7a4ce4490932f116a33044d892df19fd26c6117815501aa00d4033804d0bfe1d8401a87510eee16f42e185c1262e10b4043848b0156411c0058267022207b4a4d48b582aa019c3d6930f267224849978d1301aa00d441e92450b5632f41178379091a33ec02687510eee1d940d08c0c891b1234033437982aa019c3d6930f01aa16fc9b88379011e00d42de85c10bfe1d8445a492182aa035401a883d00ce1eb498785bd0b8210b496f848b03064dc404780ab0ec224842ff8cff0b5633ea490c921045e4d9a4c4c5bd0b7e18b24b4c22d044a08ac643933b199125865cc933b173d24861178229197a4cec63f42eb80a20baa3d6c0670f5a2482495c0db01aa2e72492c14702723042490d31b02a92476026804b192514162828066907b051c3d8c1451981159606e936489a72214084415582aa019c2de85c117724f243d68c6b0f6230dc1148039009e010c2df85c318b21184269942918ba247461f883d01be15943d1941717f203e487c80972b7a248411a9354924330ec91f8319218d159614f8c1f0ec215942de85c1267a10b45ca848b011e4e2a48ed42911f71b0c35d84010e3122d69ea842c89a731ac62c846117aa23ec5ca80d9116a134c0a081431886554462e44d38f6230dc4688c3b009631ac1148039008616f42e08751229e247460f84d3277524764688c3b009e170c2e0809f07b200cc5fc80ef24da0d340d18c4a916b316447d8b9501b22f5463584610f6230dc1148039009e010c32a864312e256f414a88a7116a0f645fc81370b7a17042699046916b229c5ca8bd5183e4d343b08755028622d247dc5c10b7a10b462c84af0acb50a42b28c60916b50a462e483d8d861aec29b87188f631ec436186bb28521c623d8cc6b0f5a31642de85c30b8208ec97c933b03da0c641978bd5285231740a188b5267a00dc13384610caa190c5ca829701b24a1c3d8883d187522d632991d50a09055603388b502a9239e1e882a091cb04dc91948b58b7e42ec62984c30f5a31620aac0670b7e055485d8c52910b059c9b447af965226c41da8aba86f342ec67d415580ce05541bc47ad88da4c5a3b9c1372a8d10a62de85bf21b90de62de85c118b211b41bc8429172a122c2ea477186ae57520aac06708a60554630821909a250a46358c5d01a6011c2de85c1085a122c2578b95006a023405587610ece4aa43f78c4309c610044b842198b7a17049e441558862019c0aa82188e9b0c8430aca33149e0ed44c44219983e08642b884d10ca616f432185c1097610a423785658b4a317210cc043043224ac2b2421989a2170c2e0821902f215d430a42198b7e))) (q (q (ReplayFast.packedGroup 6 0x1e0258e6b008e368460b8c19117201840258e6b008e3684162823301c60bf400384011d01001e1448d43008e3684133800300b201742fd804b1cd622e40038c19182e0184133828705063a1c730831b03b1018616290f30c0646c2008c01717f2004400b8067082e194c2de86430b8601840c6818b18c2019491e816318b212d4069848f1772018c08b8a41080256da0b1c017002201842e185bd00ca48f461b817f183e03dc368865503160eac623805900ce105c2df81fb2b96058c5dc809503ba314c2038285035e30ecaec81c115920ecc3a242858b7a16fc2e18b7903620b0caec41af980e100498341638b8616f491e8067082e07ecae586d102fe19540c583ab188e16fc468806303ba576408b8ac914d60ecc5bc4065802201840bf80170da219540c583ab187e034406f8bb918b2018c0ee8117188e19543218065052630dcae1898b13820ecc4cd40658d861b442de85bf26760d0c98c836b106e57645474061802200f400b8061030a019461f80d11772013c4424065802e311c5ea801100ce105c36885bd0b861aec91e8065186e0d040d78bb880c30184008801700ce105c36786d10b7a170c08480631772034c0688c59187e11cc91e81fb2b96032c008803d02c6005c5ea85bd127649f48a8883680c3019400b806118ba2f545dc80f101a6043c62c8775022a0a2c3bf827fa6fa314a0d7c32101a6295c62c81fb2b950196008803d0d9e1b4402784d300c700f42e185c10a9d004600b81af01ae30fc1648285022a0a2c0d780cd002e019c20b85bd0b7e07ec16d8011068a301c5fc8bb918ba31ac61d95d918a60d342838c4b16c24bd40d1827f2676064a008c1af019a005c00888d11771004616481fb050a0454145801700c20194031806706b2317461d95d918a6101c283843d27a21ffc008938486b3005c5fc42db859207ec14285ca822b1b0c36781150a610a160d7828508e6032c27642c9835e0a1606c801718b106be00b8b94822b119c98e41118efe048200bc06500ce035406781af02224cfc5c681fb11a22ed45cd81dd174e101c2f8801717220a145c980f7022a0b2421e878926450b260ee8ba70a06141c5d681db88e6054c2a141158222035400b8b9100ca4cfc0678b8d035e23445cd81fb176a07745d385f1022a019c203804f01961b442df86bb171e076c2838bad08e6454433f8b9f067e4c1c5cc831f069628b2142c06703ba2e9c203829f034a2e3c5d8850b03b749dc422401781aa04440d7933f03f62ed40678b8d11a22e6c0ee8ba70be2045402783d9002d045603385bd0b7e010408a895a802f044406a81af019e2e344688b9b267e07ec5da81dd174e17c432a86d10b7e2e4c00b8ba107562b241cc81a9174504562e48b98802f005c01f82eb022203540d780cf171a23445cd933f03f62ed40ee8ba70be2019c13f8b990b920fc432a86d10b7a16fc5d183ad1592031c1ac8a14802f03540888b93035e033c5c688d117364cfc0fd8bb503ba2e9c2f8804f00ce195436885bd0b7e064c13f8b990b92005c4ad81a921f22e8c1d68ac90256239c54e4017822203540d780cf171a23445cd8b990382019c99f81fb176a2e3c07981dd174e17c4203805900ca00ec04580170e861fa43c881ab271e10f40b0858d176104460d780dd00c2032c03384170b7a170c01e923d0222159451e8c7f009e025c4688cd121f2325407781db0b92345c16482db022a0bac0d4828517ce338c3bd83210fba4d140d58cbd0e2e344a16dc5c30b7a48f463f8067082e194c32192f317ce47cc13395790175045606e8111035e019c2e185bd247a31fc0ed85c91a2e09042b2804f007a025c87c80cb0d9e1b440848115031a022423b931a8593037408880670b8606bc2de923d18fe15944688c95009e00f404b90f901de105c51e80610f3e1e943bc8285181a426c164834b19c60fd465e428599a200f416d41db81ba170c0d785bd247a044463f856511a23254027803d012e43e40778067082e28f466880610caa1b441428ce3074a076c3cf87a50ef20b2460682db85d62a845f342c980c20d3484d41db8382018c2de938103b60edc1d88ada850b06bc1fa811101ba06bc2b288d1192a019c20b8a3d19a2170c2de923d18fe018403186d10b7e1aec65e833b063629ac9c087a10fae0dd49a281f719c60b244f04111822206bc0fd88fa8223033c08881dd1792019c0d781fb17a6170c2de923d177a172401e80cb0b7e11cc1428bb702c62efc2f8895d22a24c1c5e1834b15390a162398067019e04440ee8bc9080e06bc0fd8bd30b8616f491e8bbd0b9200f40658051029e02241198bbf0be20a143fb841d09164bea142c06500c61f9c30e416380a6301c8a8930682230444027803d012e059c87c4111809e00f404b90f9035e23440fd85c30b7a48f402c80cb0da216fc0b180c9053a0b2442683fb03ba0a140888c6f184631f463c85f115920e641ff8c74850b03bc03386530d9e1b442df8bf702122ff45ff8c0b115a06340e084070b722b242b683790f5507762df85c105b5044603383fb0b92025c0d7804f007a43e446886c30d9e1b442de85bf0d760bac0d5812d0ade0a2c150811117de2f6c1428be48223025c36182a10da21aec367856f00ce1724027803d21f203bc46885bd0b7e044419081dd19b232346678285963a) (ReplayFast.packedGroup 6 0x58c14a803f0426006443d87492b320ebc82492208033058c14a83bb057a0a5400c803e852b00fc0b182131282198c14a83a522fa123420e8894891b25040b182130d020f2433c8663007a0104021829128d60b7c25e84b90ae2134487894f8887b0ecc1fa43a5803a00fc1d2917d115d10b6a4884b8874b00744a088b727da21c44008163052a222433c86630d0200f40208043074a0b7c34f84d109720f24a3543a5879251a214ac01d117e00fc0b182131282198c3408041008644fc170917d11aa0a548d48871120a200433a943f0bc500fe0b18213128200fc1d2843d227e0b8421688e8887b0e9401f81630426007445b82c311610e9600e88bf007e23bc0b1821312821a0401e804107aa10b496882df075e0a441d2889484271b5c36c8213127110b60b189410cc61a0401e804322320f5443f91db100215c4a23869e807f0ef401f803d02d6064a210c8d7235224e21ddc03d0082095c1dd92ce87eb0f4c1fa416392821a040b184211282198c00e88bf11fe44641e983f511de509c1d7806111ad058e3318041008621fc43d88010e92243c26d916b050a1a6c36b81628843250400e955f0842230400c88b1223e162c45d4421a23244cc477441d911e464a1fdc6e90b124b0a1fac24d22290fc61da86b0875b0f4c42543a5807e01041d79199111d0de61e1946886b344ac19ac7bd29f10cbe26385d485b71b7c2f242cf8262041a164c5210a850b0e37594228427010402186750bcd06be340869c803f01040218212803b00748be807900ee01d403d801f129e235c4a381af113a417443888692302413c89d893f27ee147caac8938814301243b9401d8142253c03b80750082010c03c807b11de24e436f9451128e25042f285e7003a198c34086110c82192433b889d106a235c82e83b70db621c4a7e8801079a4502142c6d922d502864a788ef058623bc164894f1232028447f8285113a251c336803f23b243348b98571075e542449a40a1859e227405083af219a251a167c94f10f61f84acd89468593253c434904f11de0b0e37582c905861cca164c58b12310b0e3468918857b228487a889a852b417439583b511a90a3e357912a8513136c95f42878b161a34961428587760282141c6630e5d0856337918284271b7c8f241af879202820b1c6110bca24e202bc08d019a0854aa9401f80ae0224109849f0afe015c044801f07de0a0c098816321a206bc22342838426015c04489190b2624c2109c057129e02220d7c51f041e1c5c08341638dfa04c4297852d0da651fa051c6fd0dc20c1440540a185e651a2030c6e1060a530a02bc04f00a215fc1f781b8800f012c02388b91cd6368403080570146350c0b181af0cea42740508e611d4e083473a826d114e228c00385c91d36129c747420d81c653220d7c0471b4222e40d78e9b0383039485441af8146350c45c81c11d4e001c48a81af041907060e081630146350c02b8061008e36840258e6b046e17442e98e8f1cc2124444c826d1cea038c17e420d8146350c45c8915092249bc74741c182c6028c6a1804b1cd622e484e80a11cc23a9c003895f122a17240d795331d1d058e0518d4300c2012c73588b90cf219dc0508ea702c6119c0d78e9b000e24520b1c0610cee19e40238da1117254cc7478163250a3a6a0b1c8b9009639ac030867701423a9c33c80a31a86001c24889148147015c02393351b41028611b846b0c0218b202bc05702c6350a02bc0a304ce028402b8345008e36840258e6b058a39d4002805d04da398496c8319065e0cd474092671bd5058e05182670142011c6d0816300c1028e0508061008e36840e08d4301c2025c14780a3017507060238da1009639ac1628e75053a000c02e87c0835f119c2328e9b09223a3a050ce8701423962051c04b1cd6015c1078061009a19e445595a3114902860258e6b008e36841628e75014201840238da1009639ac133826b04de39846a1909d0cea01a2050c0471b42012c73582c51cea0a7402c805b00ba0af202bc0471b42012c73582cf1d160b1473a829d00ae0014001805900b6017c02e80a1211239840518267035e3a1c14882e92b161efc190878b1bd605fc723839902bd06be1e480a3809639ac05090891cc2011c6d082c51cea0184051826d04d6350c7438163a4a2064474d8ea30b523962051c0a1114a22ac025804d2b45028645c804b1cd6180475380471b4217a41628e75053a018432486410006017460c8c1701421a6474d80e508ce13a41b286790cea350c84e91e91cc1028614e805900be0174032c2ed0f861ff430f4061808e368403080c5008e368403080e51d3603846a180e31cea01fc0258e6b117201941088217253e072c3008e61052a3a9c1368007114d01961f38e8b008e368403080e51d3601fc040804b1cd622e410682130c023a9c00388c712ea0f4c899890680c3011c6d0804b1cd622e460c806100c9001e00386991ce90196064802b00520284051909f291a111a030c0471b42012c73588b91832305c16682c5059e0b44a0a8e751d1619749c48ea700c222e42088479008a221c493806502c6410ca16820b11ee00cc4ba83d1120e05dc18a944082c7011c025804d088225944ba8689099d01964438411271246ac222820b0a3e512c47b897507a206d40bb890680c322e434c908d1d35)) (q (ReplayFast.packedGroup 6 0xe324d4c081010e0bf24d3d2251333136c26c8aac931f0f444f2498984da35ea4becff907323b4a4bdca5d13860de456744e9864213a24adc97d07aa264a4a7c94f12b525e696c81f305ea0b522f3c1c90bcd25ce4d189a90be6269a4b2d1691635258e0178031062d25860d995010191257e04380830a8525762e4845d2485256e4cc83cf1309253e1e983d112f51c9e31986a70e4e154a411c4db20c11b8e371882322f5251e36d83b32ad5250618481ec8d6b121c35a486b8b6221ac397483f8c26487a0bbc31502ee0e9a345c68b297d1a8633284db0d4107f62f8861f107e1fec3ad843b002a07f229cc0db0a7614e489b493f8cca136ca9e401d879e007249cc98f076a28e219ac3352abd24d61e390629263051c89b46878d0e1a0450d492f84da4d3a238c4711257103c21540ff8ada03fc08d4441aa760f441ea89da808703ccaa4402d84660d5c0219085088200b2493c601046e038c16287f7024e085a490c00d06760c2410845658aca4e6248cc0d927751ac61d986b0922f4ef42488f1e922b014c0e285668e6f16f436f86d48573161437187370e72208c91440bf8cee49e2006c3050675002e10f8ee70eda02fc005800d0571243e0a993be92130d24092490587a648c247fc23906751b8e2c288810e72161444095710d1a2c5231bc2310c6d02ee04d80ba87df0fbc0989045041e1a4c1b784430622031ca6f43bf877e50dc12b83070dc619dc0f4946291fb0b84a2c48fb81d64bb421284ec91af02e4a3591d491a7120420a47f18e021fc2466c6750e4a1974876826325aa00ca449c035007200ec01b8e0d1a6a12bc705488d9f36401a3e7c3af077a0f1c1e48945119a22343e78892919b00d401c867111ae233446948d7a3f221bc3e588d711f91f3e36d87cf11ad23de33192372abd233612588cd0e5d235e36d88d691df36246b485f11b3123a6125827a910b00e401d866911092336a15827a8fd719a446687ea893300d401d847b0cca135c24c48e781ce0bf23f8d0b128991f263f887c88ddb0f5437648d7807200dc1d994e691ab0c1c82f48cda2f200e401d88858db2173a00cc01911090bae00c82ea919700648a943d980320f62463c01927f1230600c9324917f006498046b580321ad245dc01922c51cd600c873490bb006442e48b98032535245bc019237d22d600c94fa91630064a8248af80324b2a430c01910c10c4600c83108fbf00643ef48ad80325212454c0192905229e00c944a83c700640f148a58032514a2b3c0190acd0c2e00c830a91470064a1a48a1803250c244ec019228d20ce00c8832913700649fe48998032471a0bcc01902f1225600c9080911f00649b5488980324a522aec0190ab913f600c84fc910f00648bf487980323fda426c0192359212e00c90d2907b006443c48378032440241ac01921f11ffe00c90928fef00648454033803200ca044c01901111bb60fb86ec8fd71b6482c46ed8dda438ca8147e7803211cc86a44df8cca137a0aac04d02a915961a68564803b0c0400e41f9844207e23e3c3b329fd1efe01c91568f5b161491347ab8e3e55d203dc04d00f5134ea1484d28783135c1e047a588ea26223d0c6db26c51e7e32793c48f2303cc9ae420d858a08323c4c6812ac90e0637083808d571b84355477d8dc24a5a19dc6e106750d063708340867b1b8419e40078092001a12dc25b25591dee1e594328ee71c6ca4a47458e3a440a39fc71f29251c3e33292b2807b1244a0787610156000c007803c82ab03740aa4707892210b2358c7490fc20c04947863507391a26179957a8cdb24dc2ba894a8c0703c409b8db08bf7015402884f928051796029804f00a20f94083840105a5178e2d28f528ba3053c2dcc46905910d761ae86d48acb0a9410f8ee6867f1b8419f454f8dc2431a297c26f119514b600c908280f7115c03d450b806a274a282c1410bee42ca274c5c914ad107e2038451083d139e11a8327039a0c5c89e821089a7054c23785430e1e1c1c38b93d906663a5427d941c87170e2c92b44cf8dee1c62253c6fd026214c224fc10724320da2246c4731e2510b606a93ba88431164230901e883b00dc01a8d32878311ec34184c8877708841a5837b26b204921d2c66704920b8413a4379969a19b4133839706f2487c3fc886f26562d621bccb4d0cda099c5ac839712a24cac1d8824b0602075c36e866d10e221bc43491810f6a1f2c83c905704ea56049b18325073e117411581410ead084e09e813b1fd501ee01c922e80f30a4414b81c703dd01de0bf8eaa80eb1a4c9fb945725b25142021c01900a245da020c34926b500f601d849108b201aa00fcdab05623bc200cc8350031007636d83b329ed006646b8019003a01dc03a807900f623344bc8973125e1a1438d86db0cc613b426c803d122e11ec8b5887110021a7c17082131152242400f824d2996258a01ec01912f2198c00e88cd0d0a00f40208043096615c4a7c887110021a7c16f82e1115219e421642bd8cb612e214ac6db29f1084e00c801d119a0b7c17083791151058e1e7942680c30c7c77140198032251a01fc30124bd006600e88bf007e0a5400c83c100c1006614a803f02c6084c4a0868100320b8415e85710f1e184421080410086521a15ec663007a010c259904909a21a7c42987492b320ebc91040199282) (ReplayFast.packedGroup 6 0x3124178874c86ab114c026872310220c2e245857c855b1c8c48f85851259078e00a8c691a2a340c2d480dd009a114c69281e30802331c0a287111a5608bc89b81fd806e00d45f8818d1765078e68a8cb303c61c5466341e39a06114c02680dd0e4608ac0a2857d0916078c5f88183031a30cc2858bb283c7051411580dd0559076600a844f08de11dc29f871522e2459c0268c691a2a33dc6958cc701ba00ecaae40158d961b04295916718d234542d58d1e8027117c00a81e3033e06a47a58eb91b7a114c2618095272e1db43b587ed0f1a076428184392772004c2028f4308de109c0fe818d091617546b041fd9eba05842ba8b1683b3078c7a580f9029604cc487835f1e863bec9c7854308ee3d8200ac35d08be166c00a819f03c63d240ec819883c7052c2dc41d98b3600542ed84e308be03e40a58051033e06a475b8dbb272e1db43f681e30a06076409985670ad60d7c323864f090651340bd94390175078e26080f900a213449f193b9080a3d04237842b084e513438881e30cea542a00ac4e301f2117c1b0854f03060634a2680151a8a2e542e88d590352130469693970eda1fb40fe93e3277210146ab846f121e145c38886d5065a50720fec45f031a00542e88d590982114c07c814b0a0616240ec83550266150ca12834506be2bbc23b8b8f1a9a136c0fe8d62802b138c1ae845f002a0c2c26984910ba206a491c8db489a7174479e430b88be0d742718015031a060c268830b0922354c757808f09a61d743b481a9272a36ca269c1831d5e14bc1fc8f048617130407c845f289a06340c1854f06c201443b381a9109a134c185880b15ce162457747678af606a426944e78c86194c25c44d38982117c1ae84e3002a03640c18b6501561d843f681d9277217546d941d98a0616245af401581b203e4a2683190306153c1b080512852243c26985030a2e148436a832d061606a45b2857d091648e46da8453098202ac2ea87611b5e36b46d387ed0f46089c1398439002a0762271c0f908be0d8426886450c9a195c3918c690b36318c0c1857d031a30842458b970972023c06c890f0156140c29087610ece1c4462a87ed0fde31b43038453098210fc27185f10d3230f4620835f210d0d760c7835d18c6166c634435d829603e41ae81a9033e04cc281845f25c2063c0c584e70b3636ec6af8eb71e9213149da8453272e17547a0876d091611bc3f68427080a10e21aec45f031e176c07c836106ba06a4487818b09ce166c6dd8f41276a357a2edcc610b36319a1b0c361283d139e0c78f5d18ce052c0c581811ac23ae406c8493011e02ac3ae876909ce0d841ae81a91b7a150c9cb84691e95139e07c92e103523d2c9cb8dbc895f31a42cf8c5e88bf2b740c683f90352134456e8183031e117c2cf8db91e16357475a924d098a14bc93893b288bf12bc56e924909a24cc40c185db031e052c07c835f0266153c7ac8d6118d23c3c75c8dbd1e56117c5c980470a5e1d843ae87550ed205249cb8f4b1e36139c96e4add95ba3d5c2cf8f5c8bb7176c56e8b9f0b3e063c7ab4b9f831e3d722edc4d1173e167c6b08efb1e1e3cac2ed8dbc973f36e4785924d1aba3bdc2edc2a704de015a1aed0c70dc20d72257cba1006a00ec2578b9f1746176c6ae818d1ead176e07c803b00ce00e448785230a2e51343708ba5031a318c2ed8eea974b1b8401d8067006a00e45cb85db1a952e8e7a0818d1aad2e7e01d859b17462e7c0d68f42974706b46344b9f8b3612bc5cf81ad15b92e7e07c803b00ce00e448785230a2e1474a268eed0bbb1b842edc32d0da912be5d080371c0612bc702859b173d12be01d80371bfa11bc0a780391be22f5c20e8067095e4f04929842f0a8617746ff8e090bb6148c1ae91c5211224f42f88df2974300dc2cf85a517422e7a2eec5dd085d2e8601a8ba1035a35825d0c1ad031a3d725cfc1ad1c0d2e6e1409464973301340258ef4843f2e645cd822d043e3e5a5cdcb991f12088c7d74b99844208bc1158f8e9727167c2d581ad17260fdc5c84b9386be2e4c1fb8f1a9727089c1158eed1e1e071485c435586aa53a25c8cf1b04423bea5c7cd4d044235425c6c14f11752e2e11794a08537089c14d4b898efe4df25c1c2c516e708cc1084041826e0d249c3804096df3eb47f486991fe514c637c853080170a9c005435d8a2e0d725b2c08f011a368a432c139026e37d201ec45900791d162c5868d0cde0ed412588650e5e1ab43a2887096c3013c0348097106e10540194b1d876a092c33894a707392c6e36d90769607094c2de86770cb90fc612583f095d341e4827830307a24ac2194c6e106512b762cd85a51eb12aee338920691e3092c1da92b68fe747f488c443b880e1fb43f988f108752a861178037028217fa54fc47509d9138e23084e28fd3114420384c326ae10ec3f48766953b03c499148178a0e03c440b4921a53e08dc4904a97810653d24adc5610361253e4a7895a938b2a5c2c2858913892a5e4e6858113912a3e37586e70dd22a5a4d0c5970369256e4ad89a094d72b542c08ad894bf038c0444a3d8d02544a51cc05100a6041a4c7c3d3131d28ce5a189b92a222a2a50dc131093d179e4b19443084e179a50cd4cb10fd285683a957093eb07240f849e18b0a162452f49db94d2160453249d384e617244dd49b181e2))))) (q (q (q (ReplayFast.packedGroup 6 0x177c7748eb300863c523fdc1450ff50a8e09f81451c4509a613482a300ad0276ad490b701392f1e1e4884b08052f160988b9e80c337d40308efe9787198c3339528942f285c4dd4bc18db656625dbc14522692ae61e483bd25b2276c08385bd157124b601b803b006a34e219bd2e3066e24b2383c707176d0d7e026835e95bb38047998f151dd2394c759822b15b904de09b8de1027637da5dfc34525ce2ea25dec04d00923a425ddc4d92a392e865dd8ba093db297c4f64bbb8272051473686991d0501ae0358d6c8e0f036c3834bb78e0e037c06b8d5a976b00dc01c80351a692ece5d990370b3a40d21adc1cd06b60c5a5d9c5a30b5240fa5d8d5cb2b7a26ea5cec06705222e746508cb513a631c25d6cf3b0d323cca210c45308411e0e3c18227045e3e1a5d5ce011e7e3acc7a3813727212ea65d48fdd1d120d2c7cf4ba9975239f41a38e6897530d241a68f92974f0d241a68f94886b3a641a48434974b00dc01d8e3697471924a624ba18272051473e40c1812a0302084c10910692e7e2e0918e8ecb56a43ca87770eca02747244b979c9a1a6472d410b9e1a1a647af40a18bbe3d14852810b01411e4602487908d831b047384b9381b603747e645b981b616e22efc5df1c01119623285b88bb704fc2ed4b5d82722d740de4b8f869238525b2c2df0d32177c3fa8e5b1dde3aec79d8add8692010a55cd3a70da9119606f8464953b0f240344a5f845a0894115891f1ee11d5604690b3212a1e54170931080d7361c34c8d82801f00ec3aa8761092a4e94007806a93db247c48c49db93ea07c4496c5c30da9247e10d92e5043d2466113822f1ed9242613589ba902300ec89b45df9bea1a64704410b89a2042c34c85de8ff7385434c8e288feb3bfc34c8f1c8fdf08ac23bc31d08ed1e8e22b81d881433d140508e528f2301340258e668ed71dac78e82291dc91e0e7b782291fe11dae113822f1ddd1d9e029823301111d76023916c8227033c08947578b4616ac7e842ad845e0ab23a6cdc91b9e24246cf4137828204fc09b8e4e8e8f013c52f47078e0e035406e8d6e8e0f353c06c8f088acb15946d580cd1a9d1b2e365870701b2034c69647079ab603346db46cb81aa03740678d308d8349f432bcfa906923ee2057cfcd015e3efa2efcf091e22393423080a08bb7051409c8de48ba3013c07080888b73492c9248dc28acf159ca5a8fce8acf16ac2d38fc88acb03540678d2e8a5f388469b8d9b065e3862285c3492469138e32286570975134e26d84d913450d5609f8354895f136c9fd44778282478c1be446581a236da22fc67b017510e602a8465011110ae6a08e5f125e3912213ced71b2224bc7c0441b883616a42d5903a883740d42d39030880b05341ab813286c338f47048ded1c2638d406f856486bf011c6ce435d81a2035c6964355828604dc72a40c193da0302185c139028e37a2178c023011102be02680ae8203040409942c980760df43eb87db0f3a503485e42ad88c642fa0fec145037a482c3cb41e385564252089c13f275a044a088c34702824854089410b9c12028472d40158cee004e36f85de801304fc04e87570ef200243fa841a80031c8c0008015021604442d085a30026342c5f4818d030611a40a9857d0a862eac617848b0a0614842168c0f0ec203dc3c193228223042c00a80010e4634545f880dd0b5616a468f8d2508d2054c0c181fd031a30cc2be854317661c4438a848b0a4234ac663842d000e05145c587608217005408581111a2a16ac38a8d1e822316842d187151a15042e00a810b198e168c65f410b802a04440f185a30026042c0c881890559042e08587230d9a334c19e831d02690ab62d18bab01aa1c8c0098c2f055a0c2c9dd42ad827e42d20f1c111002a04fc01b80011a2a03742d585a91a3e349423481e3032206245d98c33055a1d842a18711029e34ac0038b8a855b1c1c48c940119ed078e06e813f006e336c18e81bd27861e5c0028b8b0e2234aa088c0150002140c0888d150b56347c2908c1901e204fc93d41118a061c8c2d085a30026342c2908c0f153a23943c0831d229e334c0c88189175630bc2be80d527ad005600087230d9a316c63484af0b36318c088801501b2037c5cb8c41030e06340c8840118422f5c624833d188a1e4418e87750efe04d42818521108a2fea09ac9e113b50446234813502220b245fd411182761c54622401598d200545fd852122cd00561aa846918b6005408884610e2231b2088c04903b22f5c0c681830a862e5c61085031e6203dc08841d9809200dc3a3877f0a86140c42240158a82459a000c1e30002004c62d859b18c5004e2d1859d1a1d00060f180150d821b2c39189650a6a053cacf81d90002316c67e82ad05e20d84202835d06be08bc00944058196036c06a80cf011232a45d58bcd05ea4cd21b0c14506bf1c5465f435d809a44da178c037006a2fa40c68baa855b115c009c7111a31000600a86c10d961c8c0f189650a6a053cacf850303b21c942d18c5509820ab4178835500021c54622814117ae004c0c78183189a3124610839915722b021aac7110e2a31b41178c4480031304229804d0b4600043a8874706aa453c3fd84db01564f8c9dc8b97080a4e8462842f18d9a1c940658bbb01b2037c0448b97188208fc11c818d03224cd461c833b17ae) (q (ReplayFast.packedGroup 6 0x5ac0c284e30daa0ba41e3896280f71504388853f22ea140c0dc8513078e0f2403d813708ca2fec16581bd0c3231043c98699092a1dfc3aa874c80f70f1c0768b650966138c36a82f100a6022410d813708ca2fec55c941d12c60d145db807a85d301c40b38169003200cc36a81cd03920912056d5a9037a0514712408d88e613442818d552b5a3bcc272806d00fa032c38587110e0202342bf939f0a2614640d381370746131c056841d02ce0f1c1e482e8883b04dc8528f111c9a37d43d18f0685d3122c1748789037a1e548a7876f083a0d141b38124883b0ebc4a786670d3e214c4288749209e10740928b5d18062ae220ec441223e2f045ac437b96ba2edc73642e985a616e496c8345024b2d7403d8e77045e2eda056c70b074614641af8137034e1c043888503075e059c0b48019078e0f242b290a5083a2ef485391c9024a1e24245850325121e041708345093e0c3c45c80ac824b42941af848b053a4ba42dc85e1068a02b617480ad024a34f41368e4a815b1e1c3ee837b1aa202b46d645658aca1e242ea834506ce14ba2eac3af0f01159616985b925b20d14297c91900f706f45ae87991cf63a0c03d8e5c898f1c4427295ad019611cc77984d10a6e131a1d1c7250746231c85344c7826e122c26389b118822ea40de822d12321e5c3ec837d0b5a20a44138749209e0a5488f8b58811b11cc77984e50a5e3554ad680cb02d60fcc04644c79ae639cc6e28e1f27ce4564422408d8e021c44385848b037245d409885b9011a0cbe2b285d4811b0cbc04684c712d70f244a782e112d6162c2c289fc92d7284c2c18a02898f374461c84c7201514be27284731de6355429783f302d61c04388870b091606e48ba81310b7225ac6d58f0f1e0e131c610452fab5a05ac38087110e16139424580cb08e63bcc6aa83f3037245d409885b90a5e25ae1d783c90f121e0694482e117b114be388852f03c700dc09f859d03c516e616991cb236e432486285b9006250723b7cd6b27ce37020f1cfc31f5a3f5c026822f08ae44da056c7810f0a453c3b780ad05c225aa046cfef1b2e40646ef8145011a078a197cd731faa37141978fc098a33d54729838d1e6531067f88ea5203608ac62045ffa03617fc80549b18302381472b91491ebe26c478c46199e1a3eac6b98fbb1ce6186406a8c4097b3279450694ef13dd2ea66e587551aed24661158bb68c33087c96c891885d326ec5ec82e90c3246d208fcfe71d322ea408f4ba79f9203745d345d59b7617546af4ba79f562e9c5db421981b20862627c4932066365c248902485471fec1514c4da1d243bc0d746c18d82386a625cc251da912566c686991b31124e2498d85091e363a249c493092a40821b3d2d923920d9a5facf611e1e1a647a94be99d523aec34c8eb28feb1fd478a4bdd97ba2fa434c8bf49893387c34c8e42819f03740678dda988b051409c8e7e98830d245db4c2f827203020e7d3a7062e073c1494c259d8a1a6476f4aeb847230ba4d3ce2f1c4a0c6c70648ed827e38923f1c23925b2472441c47219862269c57592d3184a1c842da88130fc623b261ed37b12d6351a61ccdd10baa35fa522ca430c26291260ac5df23221fd25fdc35f08ca42942ef8bfb1e2a394c799834918712fee01b90a506be11945cb87f501e22f5c5d6869906923d34229919097af3c0c1c68f10977b2fec62a8bd70f4631b25d2cc151a5233a41c68cc483cf079c62d4765977a2e9489b8bcf0eca38f20f3cc410d3231b205fc1e7017d30e67a38f150bbe3d5422b8c35806e4642619d28d0d3d30c6330866713752e9e7dd8ba71ce50bc608393a7062e09141784c2f928207ca1d2c1d3074930ae61590268acb30bc7ae435d86ba1592617cf49098e36ea615c4c71bb130a623984b2984f26ec30989d086630cc49634c25933209349694c238792066a108c7372839072e0e582109843353c2ea8daa86bb036c1ae4641816e06622dcc6412a4511962dc8464823f04ec1bd87d50efe4d6c08f80f71bdd306e1c8833a86b70d6c307400b9bb23f24068800a854f0e644cc41f99e1a395c6dd8ef91e320a9c0fc4c198c4e02225c5cf111d52353c5c587612775305e18c92d8982309b4774400b9d323f9c7d18dd90276002a606c457204d0af632482bc96cb50a4605410d8ac215f2020cc0b031a139a013c707026e177c852841d172e1fd40868041004d142e09b91ed00c342945b285df172e1fd4030850b1e0512165b28060814b12140524c0b8c86194c25a4c098c86194c25e4941867a250419c41098da21b3c0844c0181f2541a005c34b001504362ef8b97009204321afc04906bd2ff6237840c80d700ec01a806a881f11bc207941c97ef053c0804a5f979e40d24f6c9ed14be3d941148fae8217042c7a8474784821d1a155c2390e8d0a9615282ab1b512fce5de90351d323f9c5e7834921812f9e1178be5828a42fa14cc6430caa0a625f1c6430caa0a5a5edc64723d5176e32094dc826f176c09b4bd99ac6015c6df47e980ce57645dc8c5918a61fa45ca45b78b6a16dc5bd49db820e4b644ed4b2d8d022cb24edca392b62022232bc6571ce11cde4ed93a70e6d29f673c8fd9069a3e42476c4d909b629f2146c4d911d909f6146827c97a700dc09f9136979f117422b901c979b414489b813f1c451fee09f87fa9797) (ReplayFast.packedGroup 6 0x142e81985ab20710d4686386e118020d4426744e389c6178c7ac45058b3216742cd8f4e89c7169c2d4902e8183030476c8ddd185e3a7a060c1470b563b540608dd8899716642ce8f26897f3c9c2d28f2489773cac2d390028967135426544858b4616a480c43ed87da1f7a240cb550af22be2229ca2522be2b8a215cb0b09aa2cc2213c3e3036910860338417017230221c6c0db01aa35d21bdc1451c4d0d862108a5e862f11bc61442c380ce11742288d04857b29344ff8abd02c62a1215cc6fd21550a8e2b085fa84231f949fa41e78f7a0ae2013c3ff004d05ce39787270e5904de2ba91090e5a21a4891904f10b1009e1e383c9077a0ff438883f303ce0af40138211057a150429f802715be29c44ea82a302e604dc09889db09ca51f4062818501410af61d7802716ae2d545658a59137e1b6c180905d0ce2092c55d82c310d21d3c5048a91209e056428f928b169e54d489d42a3a5461f94441951b165d0a6e5578a3516362b22108caf9137e2b2c2bc87451629079e0138b56839b16142ba85ac82e72b7c1e88aa6826f2b7c1e98a20824b15d45a1412195be2df453894e313a902b605684ba81db136c26c8aee815f198c1fa40ad890251da013c3ff004d027e33190f1050501ee23992ea804f01ec0c48027013e1aec321807b28521c444b8801726820ff4033803b0d86194c36786d1015a147428c932117420f1c0469136815b15bcac2857c80d743dc24480c8804f1c440134061863207c2013c07b077a0f241f983c7031206440c7809f0e161c5437a853f075e53c4013857b09f2202c87b8595096605cc32384790cb6193c2438bfd036a54342f38033011a14849d381cd0c0e0b54596872100c1009e03d83f3031202841e3809f03221c1c0c7870b0e2a15c4281857d004e2f740f395a90f261dfc422806b03560002035cc1d181e1a64601402789160ef41e487070dea14fc01381b52a1a145c098852104221b549d3806b057a12fc0468317039a0b540308421015a1fd42ef8b99182a050485e8b8b0fb62eb434c829b068e3d8a056c7fb037a44dc3ca804d0096000c8a780ab1acd01860358707015a253c27182a3037a1e543cc914f015e109c170842b116642f2013c0a1077a1c1c37a853f0a0606ac2898519214e04dc0908893004e0d145cf941d011a03b421080610a1606f4026804900061e5469f8e8d229e4ef2076c707177e195c07780ec804f04dc3838125214a2f2c2428026824304dc1e492d91572087c3c880ef0f9e0e340de91370f261e5c3cc877f02420dec230845306c23f1204fc07b0312027a271cd5b18223c221b4c31106d1131e45f82ca807b036401e44b38b2a2172258c71f29590a6e0a0829a893f199c47e4077831601da24ac3c90d11110633190fc843b087493a442b88c22f3a185c13f0615107624094d2817f18ac05f43d9809e0f62207c66529390ade34282b6877700e4ac543a3806e553218fc3cb11410ba637c88b684031c8c45641e38dc222a20ecc6f91169071e32d889c824b14bc09241a59c1e09b469d41679592184c56d407b87fa01ea0b2ca0b0aea281a08fc04d008e374a06ec5f72b5101ee0b3818b02ce071c54e81e302ce071c070804f0a8214fc04487110e16037403d83f3036a04c428b8521025a0fcc37a9335078e0f241de811f02aa2e8c5b0820105a905560008210823f19341688737048903760b3807b02ca140c289851b0a32147438581370a7e150438883f31de6028407093350ba24abc10d83c7079201a44ed848b01ba5224a2e8ba312f2491c08f80611755047e388811f18960ba40d281bd189210843cc81d902aa3a4a08fc5a90d82036c3b240dd89620374326865917ba079c16a8231023e16a461280f31749047e6078cbf19020c7c47240dd877a0f1c10d8137173e516ca0e9111157203bc1c680dd07422e9c08f82e90d3231021c6c7f518a22e5c1dd8bd70d323bf206ec38d1726036c06e86571ce24edc7d4438d826e06f43c987970f321dfc991837b06c239dc73785f11cc50d8634c83611d2e00dc0aa437b9bce3a4473e8aa11d390ba606d80dd1f9108465cf821085b33fc434c8fe682cf0b6403d81650596078c0b3871112ee0fcc17482f1878e431a174c7110e160f1ca2687f101de2e920e3c07b038d0b660f181670966138c23793170e160f1c3f841e380f6027e04f81c787e602820d2ce99202240d47f380f70719059e03d819481db04dc56e81bd0f261e543bf914f264610aa056c0ed1e6502860d8851d036d027e07295ac80f701ec0d187010a821c4429f870b033a060404f81a5009e140c0b3818502da05ac5e38019078e0b6417486d30a2a13f487281c70e0e04dc2078bb50966023405082cb015a18643cb8c410bfe1a645f941c78e0e04dc1d792d9038e087c3068791165a078c08586190f9e310489b86991819078e10f87070596394416a8781083a078c1bd8e17171e378a174c707078e14d400086d51572513c96f84b301420b2c30c8c410d322efc48c8fe685b301ec0278d55119501ee0c0816d00f503b67198d7d1fba14147bb407b87e601ea046c91f13d901ee03d851b0a4606e203dc70b0a821c4429f808d02ce06140b580ed00f601440988517003202241788131034205ac1e382e90c9a196416582d91a4a32bc4b58ce885d305ac5e282e885e3))) (q (q (ReplayFast.packedGroup 6 0x3f547ae903f1c823a8c06d822d01e2550a18dcfd51fde1fbc72042bd833603ec326429b8126165a12dcb3304b604d41d98a6a84fb165c265425b95a22ccc1d98134842f42cc3af934e83f3166428d41cf88da12f2060c5672482030478441bf81d64ffc17e949704660e2a0d6c48309c9048647d84e481831694785409382da06640cb872509962264391809308020fdc0a883910e061c341c480ff2162041432384830ac606c436a81cf00d1024e392816d0332065c25f84cb11321c8c049957b07d20bdc24a82f501821c2437f90b10242120c83480b309fe00cc0d686750c520b04443814b036106b683486d30906184416f857f04b611c413284e30e4212d40e986250cbe06b4596869d10aa21443fc904f035e2d642e68b4c835f2a3c39941ad969e09f40fc913a824301a4a3281b10912052c07f808904ca18a4a0d40c1a526030483480690361024e0b687250332065c265857f097e226499a81bf079a0f9c0d680931d5a41a405b92930c22048431486230c56022408c896f0bf621fc43d883b100206bc2f385650cce127c87e8a00835f2d3c2f381ae8243184483486c51d5a120c23884b528ba197c0908265023224840e993a90c1e085c13e8b59169a2a54506929916a509f65c389d7076a2b8210bc5fb10fe460440081f921fa1ebc2e685d483f321fc41d9181169e1d940d7cb2f0be62da2090c0ff12de02148a6835f024255c443f887b1002179c0d790fd142e18544d98abf12520aea090c1210bce0af443d9072837f4cd40d8840301f2052c07380c104820bf4140826502350306391809ba5260d42049c16d0e4a06640cb84cb0afe12fc44c83cd07f20f9c0d680930dbe07e430886ff0c4618ac10b80c1013611e42b186b512de17ec43f880d107620043b792a50c0e25cc0df83b71775026e34a86110e4609f413285d3013509f634a872301fe25bc03e85fb017621fc43d865f101a20042f3876f254a43f457640c18d2a066499a80a70cee030441e41f98e4a024c36f84cb035a0f9c1fc83cd02da066499a80a70afe12fc39192930e3215b437986470c9e004c93c929f018202ec040840c8183191c44c85df085611e434385fb10fe21ec402880d10021dbc06081bf05361ac452041bfaa56178a060c4790c8e136c20740938e4a132c0d683e707f20f340b68199266a15fc25f88990e46024c2b192930c22030433d81bf04ca248404d867d08561ce443f85b910022f0c95290fd1346127c4fb41bf92de0e1c90889ab0241030639280932526184427f85010996158c0d683e707f20f340b68199266a065c2bf84bf11321c8c05880b5006606fc12a835b0c4a189c044811904fa19f42fe842b08ca132c2bf83870e72484443d84810e9207e40058b5523b2030426a852e84fb197413e865f070e29745ab861901da3f9c18d8f7e870f0e1cab8887f10f6200495290fd155a2bb43588a3e870f1c9c839882b15090d6e391869525de09f43aa40938e4a132c0d683e707f20f340b68199266a065c44c87230ada193c049845f010201fc84c83870e121bfc31690b10d6a0d6a1c3c56d0c9e11e4265857f097e1c8ca4b841b2436085c1c3842b8c32002c076842a870f17ec43f887b10021d242dc85350bae0ed41c38285158d16e643d874909022d548ec8b48812705b42b6865b08f2191c39284cb035a0fe41e68199266a15fc25f88990e46177c14983430e5a16e4049841a8e5b1bcc3cf45b98e5a16e430c80ed001516e690885fb0a6a17fc2dc453596a2184c29a476f969e1dbc3bf8b1b07662aca3bfca4d148e213c530476f965e2c244278b688ecb17345a4425b81fe096c977475584ca03fa1adc35b2435179e2f3898b0d62266a3a6c6db14b9175e4dd85d7050a0e1a2ebc9d1135a309c49f40938dfe175a048c0930122204a39bc6e1254d106e20d8f551ebe16947ad45d78e1208f42eb472d89022d5c5a785fb10f61d245aa91d90bfe41dc2974727890221ec3a48b550bfe1ca2392c4e502da41a40cb85010e4a05441c8811a8e4b066405b90690d8a1af454f87188e430c2408c833b04720222360c6c11ae209cc7b546c184de09ac6b244778b4e2e4478d84771c0d180e71f8ea12046180c81446899fda3d6481e90231b2a08bc0a2803b2a5913a67768e071ec213a47a1465785c228322ccc6570b42166479b4657a02a167479a464d83363a5414842ad871a169c81f8fef055a00d4477893c8c3325b45ac4607978654ba156c149055917fe36c86db14ad17ee34387388b7321ec2dc8749251e45ac55745f188da119c20a45d5962e175450545e7876a0edc51a4387870e2692132c33b253a1b4c35a856c8137197404d82648bc72c0458387d315d9177e8eb88a28bab2cec54986ed16a10e1e1da8aae839708d40e54385870e0e1404445b990f61d248b58a408acb260c4cb87f313a114d65948b0509aa2ca45b187d316f114be52183b31561148e21082ca8a17335466b85a7188d13ae34084eb0ab5138e1c19217213a4132265c4cb09c514160b6856c897f12fc28244bb8976142a28dcf39202e169c80c45198fc21d2458e4213988a084c72b4515a92e0cea285d0011e5216848024505a0023ca42d58ffc89c7138c28585a10b4640b2271cf571eba167c7a844cb8a0a138a25dc4cb097512fe25f85a70b523fea289c22912b9) (ReplayFast.packedGroup 6 0xec32a85bd0c860a5c2b38b9d09d60ad444781150a160a2c1a591368bcf179c1fe81968bcf0c6c1fe83690325178e00b8c3f01ae2e522efd18900ce00ec20b85bd1762005c89b431ba6160c6c2ebd331021a061c12d431b88020c6a2dcc067269a4d7c6164599a6ee2e5218dc5710c96195436885bd0d76037c38990c307220ad41fe83f707560b54665831b12e24cbc04e93708acf019c20b86430b8608ec90240df802e316406f8c3e8a370e44a37434b8696019a112c51b2b6a0894639413d924a04f20a4c1490f623172023c04d008e2f2222cc06708b2116c684456597d64d8220fc7510f3a107a2b1cd231a1a168c6304541986e311c5ca89d318d514d62e5852f9aaa1e921add15b06b627ca277c4ab09dd05260a481471885146eada8c9e827b317409e8bf88a17012c0248bfe89d74ccc11682252baa4dbc64344bb84da0eea10ecc3b17f20044033803b26421d4c3d495d9043904ee25d8c4302762fe225dc139028a3012228c6e10d8e0c140824369895613921a5c45108b633fa18dc36909760f541b4831b13e10d261a48a7d1d0a0d2c7cc44e9931e27ba1a4ca7d06920d1c73244e7807600e47bd442b8c0256e2205c40b028a23b2205cf1902823812185d24d0856102a10fc30b043d0aa6154852a898b30ac26084c51ba5138e072908c86ab167c785421f86aa087c09e8de0897729e418d8aa889431284a2a44b7844608b47c644ad806e00ec71c44a98a8214fc04440138c46004a250c625183111de36d91da88bf3aac2d58ece889301340238dc6885716842cf8f24884b2eec90740798cf201e220dc5891046557a207c40f15ce136c58f440f89b22bfa206c66520e1102e7ff85ab1e5508461e982112a6d0fae170809e8717195c4e143878dbe18a4212438587c606ea00ac6df0c520054237871886d32e1c5bf8ae1170e29cc511801d15510d7e27984ea86bb074cad240318062112213cc66705c2092413c435ba2ba114a080c1b9020206da1a8c2050c4e5152197c14d02090c6e1e9831a863b07d4293431b87a227a2160c6230582473a163c1e907d5085636d8214837705f40dd88ae8583470c00a42bf8de61b7c95542bd87c647da156c71508050a6e3f28875050509be51c8368843f0c2c1aa8e02806b00d4115826f043d096e033841709cd07ae11d81ea84b302149394125824a2d5212acb0304a64bf210fc0df043e136c83d4161800600140b0421f81be08ac82340a584be0292109c04d008e37520fec1bf129507e637b873683e70c1419e41bf8af22442000c4ab0002128a07ed48101fa4b32061c017053e4bcc5e880c3175d024e04988c1037e019c20b850b0032065c0cc81f903fa425c41a811704b6165c0f941fd80d2165c0d141f98a4602c46308d1b106a0bac00b931b028e06f40778c1305161e4c5c48d0083e7348c63385a71a3906fe45f8092834706dc0d983e71801055e1f383850805048e1bf81df0019044e1c4840282231bdc9f740af876602ba078c2810805035636d83010e9d025e3608f7313123eca049c093012e0a6c26580d504aa065a06ac0970126065c60083e708060dfc863409b8136377204bc09303320a6c26580e901aa025c4b040d581260a6c0d9409b9bb216ac6dd40938126068c15e848b053612ec265809b01aa044c7ae9039028e03c40bf8259033a42cc0918dde81e3066c0cf84a1095a03c42018111037d044e59989c502d60ed45688a6a822339047ae8d251fde0b0418e81131bbd03c60a683890201035626584bb091603c40bf8259022207e40ab840112ca084c0758f5d1d463fbc06a834903fa2edc139822f04423e1481f8fa708ea0cbc96c41578976122c156826f12ca3d7481c814703f9044612c83f707f2084c156826f138a07f47ae40f18996066c05b84a9022207e44b28a9f1c82409400390391d46116c078927d080253ca088c4bb07ee0fe44b2831a81370a6c26584bb0346024c088819b03e62594944835d043e09bc0ab840125da026a0f9c1110536132c25d81a3012607cc0fc8965043e001c944826f02ae100497692eb089e11b423386890b4e3c6c72c8f4b1ec20d24283822f103507ce088829b0976068c04983f912ca087c0ab826f2511055e7e885a71e1d044614d84cb09760af40d1809302fe02dc1ad81f912ca2a7c0ab8ef3010a04041c48403037e525c08882c724ad055e14d84cb057a02dc54f809312ca0d6c0d1817f095212b425d848b02ae132c6aa8ef30722004c0f98467057d055e26584a9094212ec245840302ae3554779888908ce2bac4a082bf86a213a2088c35d06ca0afc23b8fed1c7e3e9418e8221022106fe54b81bf02010d6e14d84cb057a12a40bf84bb0916024c1fb83f9033e25941ad84671de50d7668f85a718d10d6e1a88e071e361fbc78743518b3a169c301432f8232225404482390a290af614d84e509950ab67ea8fcf0b423c3213ed32d037909666cb8d930b42357a10fcd610b4e36520d1c09304fa024c27280b90336068c14d821f04ab30040a590c7112a529210fc3f901d647bca5c41fda816484a0d1c0b9033603ec33c91ef091644945ed85db05220af412c8255097a100c019846d034e068c1f3819f0846102c1af835d253e52c44b28d55096e087c305831903fa0d44156832e86a30e842d3947883fb3fb40fe8f5881e3)) (q (ReplayFast.packedGroup 6 0x18c50a8a5880c71b0c367857f026a567c00c4041804200d403384170da2018c06f80410679037e031802104b6002438b80df0172159a06fc03500ce105c36880410681018e010825b0b7a170c03180b903e1018e00780350042037c5f0806281bf019c20b804080c7019c20b800f0d760024388808d006a15c420183cd0542018c52c8067082e4d0406f803b12e22f9409e40638b7a16fc47088dd2476237a023c6550c860a4c03384170b7a335c6568d27190a1f34484402189ca00d4321804700121c5438880670076105c36885c301be4d04031802106320cec08a94c7240a4ccc0388185117e0664165829f18c2330c99b8be4830b019c01d8069117e4cdc1658c6117ca330a08ac0df04ce2f8c0bf9139059631846568cc312ee25a417781452419008603180090e22019c20b934101be011c38a803b0d7602348638021117e0b2c63093a31825018e0048711006a011c38a86d10b7a170c19e806303e207bc8cf823104ce2f8c03384170d761b4419e808d2682037c01d8197117e0b74165813b0a1632b44bb907a80c700d400487150c86011c32a85c30b820a4c43c8403032e01b40bc82cb034e158a023c4e500121c440338417006a1c5432986550c86170c0238183031a15f414b8063240a43dc4af40638da21aec36786c30ade4c5403384172682037c01d833b044a07f4863813b264244da023c0350da2002438a833d0d861b3c2de85c30b821aec2be804703e207bc8cf8be30162257c0bc81090a3a15ba023c009006a1c5403384170e221aec368833d011a4d0432180df0caa0a4c08a853f030a00f40318046830b15f401a81850546064a023c0df00ce00ec2df85c100d2111c0234115ab420614034803d00c604520c4d5c3186d06162e185c10afa05e40c941498032065a066d0c7180206a4293403587fe061401a4061802e04ec06640358012009c01a84730292150c0a795a102f601848b241858012009c0ed803480c3019c20b8c09030a425c0844035806a05240048067082e302c01395a1098d00d601a8067082e4d0406f81490b7e170400480272ac600ec2de85c318c2340465689771a4e013411687151986051485e8513263e1f6c642826700c20df20a4c18f07fe06442f185bf0b8200240a480272ac61c441618473001e019c20b85bd0b861aec92e83c9011a07c45d880630a86053c99080cc807b1b4419f803c82930ffc03384170ca6190cac2819101be00d42df85c100121aec00780272ac616f42e1925d079202340f88bb10292013468293732b9e244a0a4c063027f019c20b9341102104f665e8c9f0d32332208ac5bf0b82558c033803b008f011c89b4063827e05145ef40358e220022007c7150013003c2e58035001e14d42eb8008806b14bc98540098012003c29a4009a616003c0a485cb00ce00ec368800900c600d43d281fb09de020c10d8237047a178c19d90c70236045428580ef05160d2c85e8785019a2fe413f8c5c819b204403340358caa1b4403183ab001e172c0a48067082e194c2de86430b8600d4214846b212204f425c859903120c4c19d83f91996033462c8c1f2b6e12441cc8a30819b005c06641898b32019c22c818918b2307c629808f080e245a0c4c2670b32052400b90b50b71054602388d1123900d622c86550da2018c00781490b9616f432185c301be424409e82970b320c4c19d80cd18b2310cadb8c372b8630fc4488034819b4dc4066808f04e609f209ec18d0011018e0c78009801e172c004806309de064a031c063001e172c368833d26322f8432a83ab07f2332c848813d183e0e6451a413d802e04f2031c459001e172c368833d26322f8406f822502a231745ea8063183d054606f813da65e55bc9b84009801e14d4004406391b20e8a004c00f0b9606441a983ff001100f662c92f708490026007814900ce037c1128599001200f462c400980ce105c004932f26e203349938491271a329c3bc8763125d0026112845900ce4cbc0049370801f003c0a8851b0532018c1fe819880c7003c99d8067082e16f40c58713055210040318c372b96570c4dd40638b7e170c14c800f03161c4c0c4838325b6045c03193372676462489c80670076105c00b84eb2bae04f41759097059624c468d413d80ce105caeb8017266e00ec09e91368313003c0c48021218e045404942a98caa062c99d86432a1d0a660078189031a4cec0c782990e26100415a8389055204f418d42a981f20aa218dc1150a160a2c1a585de85531b0c3678051180221340ee82a883134c2c0c4800f2676019c2de87130b32063c848829903fa4ce44e980cc83fb0a6403385bd0a810626985818d001d033664185ab18fd003e03385650636179c0c4871303fa31745ea8c6118d6116c19b82dd0ee20f645ca8c3b17724cdc11180cd001d0cde0338c5d08b604545fc828b102e314a0fec18907fa066c0c485650636179c00b871300ce00ec20b86c30d9e1b242de85bf0b861aec16e81150516273c1a585f304760cdc9b7923d0ace0c6496d842126661d443bb85bb03fa22fc29145f38636179c2b282dd022a0a2c1a58713139e005c033803b056a462489b45bb9a362fb42dd8c1289d7349c2d38d208313100438984eb0bce061c03384170caa16f43218189052e159c5d844eb8802159418d85e7002e0624389818700ce) (ReplayFast.packedGroup 6 0x9401182210d02014c02780510cda002c146890111e2227a011c06f004601c403987230af63ab4241906502da47740df85430d7a1b4c36283f307ee1c64a8480ff183607b40c28675096900962bf81b3056e0094ab883cd037f05b4a784025837e21ec3a48025052a4764141893b11b62404a3382b9876a227a15bc57f126e00d448842b58d02198c02780512ae21ccc1e686eb0362056440e88f30bca256448183d3118908861e48f2e83670f8c0b594f080ab013c028891b056a11fc02a858d0366254a02ac95312660ad448d894b0b220154029805104420adc2b891090e221bd438a94192b3e13c4369905506d61bac37388f4856f013c02a891b056a151433682a0836743d4279887b220e156c0ac81b2856b54e449b42afa2261cba154c68321fd0a962c190d685471bbc34542a1898a40aa14fc3c7242d0a6e2d1835485331b8444d80cc8527092c1da829b07390a3e341847b09ae133202bc66f0d1a1c6c2bc858b22d621c44348805101a413c83891a320e61ccc02b82af0d5a1a42145c987076a28ba12fc585104221fc147855283e7450c39541d987720c1c60d412f878e07ca059c6fd285e083c82286932542097c22181d9062204bc1b740a5816602920c2c5d908e2061213fc54f03250046008876c84fb1e349d5427586560332018c46b085618040184257804e257a12ac2910bb62f6c12a40aba4c602aa121d41f0a2e03320e3c2430fed05c62d58fec82df168c2d08fe4824304841e1816b24d5048689383c3017219e40b7825724b6071c83e82fb02e200cc21184b902421af4846841c8243108c33c8121097105be18a816f2371096e12482e1056d09163759524847b19bc2ff87308457046c0cb4227804e5582112d089038a4324a4c4223844624e41db83b3133d088e56b89cb0762299a0fdc67103f650ac13a422180a2469a09ac6f5026908761e4849505e6094c33b83710526074c3d0421b89f21ad487b421187aa1baca6041fd8b521a7a0f7c30903dd07ee338872a803f0a9400f41f98db22d220f9c5270c6e485a0f8d4cd036907be0ef833a83bb1b7c31186772389076e0b58427077a0f8c83e82bd295506be600833c834f2a0447889ae831f476c54441898d0a0faa004c00908a1061e004832e800300240004185801217720a8c00903f10526004873681fb002407e41058012041209fc009065102ee00480ba827b00243f8413b80122332051c009014504d6004880a8247002419941038012040a08ac009244504260048dfa81df002425140df80120d9206ac0092161033600486d48187198ca97408d8d4653e2033c22d25fd018e1bf81f280c3163c1af404787660352022c68f0421010e23d84b2808304c415c403d878a048a01dc69306a100d62bb90eb22561a8c23e86af2296154a010c22b06e5006e06d8918803315e43a240178ce20fc2008c45d0875003e11380428013002400b806d2b5a006c00786d1006a004419d95c704ce16f42e1923d00121c4400b805300420154161804500a2013c03087e88023006c00780090e22005c029802100aa014409d934b00220b0c010813b1886087461b401180aa0b0c033803b008a01440089136802f0024388800f003600d4033803b082e194c36885bd0c86170c00b8153003200f419d923d0472571c25e87e704ce4d0445f819905960a7c6308d2719862f4406186cb028a08bc3ae403d8012006c03d801b0032005c00488bf26961c440078067082e302c9a0803b218e0b2c0088c6118261e0c9d140198012005c0a98711001e006c01a853700ce00ec20b86c30d9e1b442df86bb0ae2060c0c6801906761df411c95c7109a1f9c46880e32682096c25488bb0afa03340a8856f002204ec983857f05e60a8434381af11021d2c2d791370043008411782231915008666482211939006600b8009218e006c0c6807b0036003c9838c070a164d2c0048711231204ec0088035027e07f200bc0350292006c0048035002e123425580190325005e007801b0cfe00d45f086d100121c4403384170d86195432185bf0b864d0400b8c0b117e065c452819b0a460b741339379190a102c64c80110f7d005e03384170ca6190c01e84b9001e006c33f803517c21b4419f80b30af6008441a80ef025a0a844f0859718ce2fbc00b956c807b00243888067082e4d04007801b0cfe00d45f086c30d9e1b442e185c10d7615f40bc856f262a0544368833f00ce00ec212803d197a31fc00b822717c9008605981870211006e01a86d100420104007801b067a0cec03384170b7a170c2109097022e07b403888348037008402085bd0b86037c0208067082e0084604806302fe44e40048711006a190c32a8293008e4a240c4800f00c601040108067082e302c60480e9001200d484b82eb0e22011c0bf91390d7602342df944d0742006c12281f508060f3415085f508ba0452031c041004216f42e1806301bf10840f84063806a01040078be1032e236c00c4041804200d40048067082e195436886430b8601042558297001e1c44031833b1aaa4812031c0090e2200d400786550c86008402084ab052e019c20b85bd0b861aec0f8808d03fa018c86380df022b01840ee932081bf07741614063804201042558035001e00242e186550c860a5c2de81f117c2064c2bd84d10ae214dc20183cd0542)))) (q (q (q (ReplayFast.packedGroup 6 0x2974891830102f2184436e85c50aee0ecc11e85590fd621c4437815b02ba46043e585cf064a0c8c4a88b530832050408786090eea07d40e1873c83b317144bd8a5d0b8a151457e83bd0ae615f44e181d716b20edc7ba89f520bd05e657e8b570cc2297436e8b590aee53e4438880128e62c620b7c16f1bae16a46dc417389aa213c40385ac829315d40b941158dea086a088c6b927e103563578552815f404c2428f3880df01bc78b8f150b3e3c6a051cb5b16ea16045b5404181aa046a01ecafd00772be43408afb0cc600ec2b882cb065e2abc01e8a410db60ecc1fd884915e100f657d803b059615c457c8663001a27e41c883c7109255ec57882df0dd2162457284d9009d00ee57d803b15ee1b9c02086db0db2290401e8af480832bec57c952706b100f657d800d13f22be434083e125360e4455789a511e20ed453f88f700822bc201dcafb15f200ec308862315ea4764438880108822b9201dcafb001a27e457c851f14fe1bac01d8af50db2476c19a835907a22bc42c28aaf05d6011201dc00d13f21a4c3798609041652649e0851f14fe00ec57d8af90d021b7ca2881dd25c626941f088f1155d003657c81d9001a184457d86630de600f4520821d0db610f455780a315ea1b7c19791db066a29fc578811502220e2428b84ce81472be457d8663007a290421e8aaf0db608748d489a507be29fc19791da807b07643798af915f6198c340839111aa2abc1e9801707ea26941d782c715ea1df42da86d9015e29fc01e81e30e46028c0a48af109fe0cd401981790ae251b20f1c0450596079caab40af8cc60fd41d783d30e3a1bac88c830327d6476c43e885f02b215c416584f103c615b2006caf90d0202bc18e8aaf07a600341e28afb002e2692006c0af063629fc1bf831d155e09341e9800d03a62bec1bf8af90d021c743318017134a4ad457a85b50b9a552c4178571209e211c39c84790afe152414d804486370c74557824d07a602bc0ec8af90d021c74375911927d64adc43f887b075e0e44400874915f6127c331831b134a31340e982c705be306c57a86d3299647643bd854b00890c7646a80ae86372be433186f3068a1bac1ea9119189a21fc1709181134a17340ee8af4815f2be452080af14fe446443d874915f60a549f6857106522aba057c21d14822be418d8aaf015e2bea18dcaf907be26943dc81f5108508761ea83d3043a29fa0eccaf706362abc0ec87f30639076618d8aaf15f22bec3318af703b2290436d831f076e26941ef8a7f07aa445c197c57106530a0c165431f95f6076452086db15ee2be418d8aaf0cc61b9c34091cd07aa0c768998a7e83b32bdc57c861315ea0c6c557829d0d020efc0ec89a50c6e0924170884314fe07dc1ea90db22310c6e57c8afb0cc62bdc34083d3087a005c52089a5063a1844309831a863b2be457d8af70dce0f4ca5e887f23021a0400b89a50cc610f452087f314fe4ad4355910515e9086e0b6821a863747fc57a421da2662aba108c3b5049607ea022cb47042201145624211968a2d0c46a8663168e01145628a550db60f8c1de906d226644bc4dc8a8b140e0edc1084045968a01141f383e9043a2a2c503887f10f61bac181894715764fac400874924be29544dc8159075e2d0c18d82cb15e647649529471167d0c6e05c828d0332560c59f4045968a0c7c503831b008a0fd218dcb45063e281c12683d306360ebc1d98a5506fe55a459a84030dd2162416f831d10cd0c7e18d8b45063e0ed41d989b914aa0dfc24a431f86362d14022832f063e1b9c5a04045968a19c433489b9008a2cfa18fc31b168a0ca436d831f14a90ca6a90832925850cbea9086fb041e0c44a708b3514aa1b6c1fd431faad22cd42c48305107207d41078b412b4610dc587431b968a2a2c4a38a5507220c6c24a89b9076a28ca18dca8b128e29541c883030dd6281c88c925f10fe0ebc400840316860b7c33182a9161d08761f383e9151644645034045808a21a4827907910de1f2c5a2831b14aa0c7c56283ad043a281a194c58b161d0c7eaa783c3140e44a488c8a8a8637011443483bf158a2ba495a8a8a808b2d1418d90cd167e0a3452a8121158a0c04587858b008a47bc503431b968a0b2c9158af281af0e3478780d71ac10c4e3479576821306cc084429981aa52ba005c00b053102ce00580b28623002c1f741218016048210dc00b04350c1e00584a085df002c25442eb80160fb2049c00b0125055e005815684cb002c13242dd80162f1a09dc00b02750b0e00587348573002c45842b78016218215ac00b0fbd0806005820083c7002c0f1429b80160c7a146c00b10650a0e005889882f3002c0bc4221801615720f6c00b09f907360058886837f002c42541b3801620da0c2c00b214500ce00580328113002c0444171801614b20b7c5a70b4a36da000c00101be132a039c7571f8d01c63ab8fca80df05bc0b88fe880db01b480b85ab202501b62d0900e80ab40442428f3680a70c0c14940519e1e0a6c784404f8d0230ca005c06d001601cc27640258a6e0732011d0750e65002e4a9894b00aa250c01280230afe002ca7881590cda06cc15a881f126d002e0d980551296250c01286810afe0f341f983f90e7221ec3a4800b0ae20a548ec82831276236c48091e70571002e02a894b12860f9c1fb83f90366) (ReplayFast.packedGroup 6 0x24ac0a840198db2171489982851596006458a428587ce1a041bf83c70efa0a7c1c0830524ae071484e8285007606cc012857102f20b72012c679017219a436c829f03a61ca49f9954b10e6105c308874b287612e4a52804509a20092142c37f050a21c4400911d2a610bae14f909d05d30c1441c40138026470c8e7429989b2027a14bc53702190a26144916a85231acc357905284570f8c0bb816b11aa08aa0ffc3e302d6535c0ff422186fe0f1c835829e8293441c3a48148843f1acc06c41b9a26e2edc22441878dbe0a4209ac72b219a1b6c51d410f8b0a15d41ac410d806e1c6207ec26128be0ea41d3865104c60c5418682e8815f1b6c960407f888614c2033c90f015d015e391807f001500de1c883fd026a0e4c1ca838908020fdc39187030e1a1c543898595030e024c0dc8561006e43ec99a80fc806f1c8c2ca8187012606e405e85610ae215fc2a2857b0532043410f80a70ba201a499a844f04ce0a7401b806700ae294c52e86e9147a1ccc43f880d007a29241478a5880cf043c578840f15322db45908ad30dd6019a087cb5916aa557c43f8805007a103458b40578db60ecc02b8acf066a2b2a02bcaf115aa015c55b406788f60f44407403789ca0a5c03380370079019e6fc8e2d0b5638aa01bc03701e6043c3ba878b02c208847808f251e5a13740334221813a036c26e8fb0826b10041fb87030e1a05b40dd83890e4606d40db8103030e04d487b928b274e0e3c03481f08373256c0dc40fd856e088439180fd03250b1e8d28b6c85670c0438d887d10f6217c3a486308417082c4d3429b8aea53e44388801101a198c2c184d9219e21b4359873e852f117c7664073980206c2028c05100e216840394291857e5112024c04d00921442145c7470a29034634680d085031b9c41f9197225509d61e8940920b620aa128c68d04a109a63748593009d09560b480c7014907b62c881ec831b063470e42538cc61ca4439874b10e2200426c8587055243f4aad85b1045a118c29d951884a3092c23f871d254618ec3f2887b0c7d093e1bf83050df60f94a3a42438502239a11fc1970332431ca5b40d382d251b2067c0cf1ea6034c6de418181f2060211ec6e104e906061218c00815f0604057407180e23c3a0adc42302b508964c784e907aa29da03cc9bb00f227320f6c4b110fe44ea0d7c1ed0a55002600481ae8033006402b421d847e23fa0a9c1530125086e2e4862084330c3ca6d421584a60a5c3228254841756bc7b783211fb507fe0b5819883cf29245408b15162e11dc58c40af8306024a02ac055015e166c2ce8f3283c706fc8c5406d80da3cd49ef8f3883bb0734201416f825600ca04dc16f0135011e1258046812b02540a3916083b31ba427991d310d21cbc3178633237900362bc800d0c31075627f8414839f0d6c2294179817205e2078c3c501e10726118822480131b34004413b836604ea09ec70b027904360c9810d0335070e0e481c3076e0ecc4c941c9932e29ec1d88a2e83870a2c51341798cf206cc0e791d482c7278c51283b71309057605c829111ae52cc23681be81e3485c1bf80f082b706cca51415784324a0207dc0fb03310506346858b0999048603c8b4c81eb09343e040d18b1615e401186a32381030e33285930dd2013c87a887f1002030c116847b0d06203426680d1099210cc0268805093221ec3a4857900460a14387853b083d0236438887f011a44aa06cc47b0d061994402880d1002204c24d91a304d20aa2043c6e7009d01fe280803280f32d645ab866901ea2b3c2e2897b14ba036405c83c923de2834a09812105be01e4043807f02ae056a090c5c501ea25ec090865b0ca2036405c8acf14ba0ecc33c86dd0281056e0b18a94828317142ba878f013e184430984d116a612e496f94988243171407a897b01b247bc50683c901722b3c52e8669259e496c1a181c910722a542ba801c81eb29745ac80f513862d5c8d49131141903d609080d981b22b3cac781d881b32bf406c886914ba17140f140d982f203d42e48a5d03aa171c01c81d904ce17148918afd08fa25440a08b590aee0ecc0ee821521c221c40ad815d09ea03620a0c95114ba05e40ec80f515fa41e42e481d50b8e00e418082670dba17142da871f0386050435b84f509ee15342a38b5908fa0c041d981dd073e21c412880d9900a1d0424b849d0ec20364054414192a211f489186af16b215dc0ee855910e2056c0ae8805092e127423080d902824d320e1c95114ba05e40ec80f515fa11f489185c903aa171c01c830104ce1b742e285b50e3e13cc5ac86b70aee0774284855910e210240ad815d100a1d0424b849d0ec203649a641418ec21fb43a08409098217bc21f40f595fa079c89181c3049e094431e863514ba0c0436e85c512a225345ac857707660774438886f23021f2c2e78325064610640a081ff01ea03cc2ac41ff8e864d4a0e1ca5d0b8a00f40e1886903c5070e0e1803d0cd611f44a6895109ee13d452e830102f21b742da871f20f2211c5ac857707661f1c398839f10de05743e587a1064a08bc0a0810f0eea1d6c39e87590bda0d1c15981fe8387297418086dd0b6a1c7c0f381c30d6d079e52e85c510d22bf40f1cb5903bb15dc1d9823c83872bf437281790b6a1c7c23e866b108e17ac5ac866b0e3e16d423e88470cfa)) (q (ReplayFast.packedGroup 6 0x41fca4f817d26fe097488d81b1152e04ca016c18300e500ae59d956914b500a60b6806b036d009637485891209006e3748a98801f05b4424950902a603fa003c239048500162ba9572800711a4382400185e2001c02c804d033a06a40148003001e000400283190dc2006c600802b27a614942948d1f019a08f4012402b8052001c001804d00b2067400782f103520004002831900361b84681902903020cac012c3270049006e00d93d31da655bc71d401b9db655bc71f40058002006c1788007035200a4001800f053a067402c805b00ba06f416b826725b2001401593d31db63e0c71f956f064217dc80183fd1fd900ae0268ed3201a38ec7be827d0bee25f41fe8fe2800b431c0034001800e000486380290036003c14e805b00ba0b5c1e38007000600046008319005614a429282f10052031c29b80f9000a006c0d4800f033a00b41358f791d7a0e6413e402d8052001c07c82f10352336c091802480570bc401480c7000614dc003800101f23004002801b053a016402d805f009a3df41dd826d04d6362c0c58ff8800b42240e286f9114e06ba000c2f1000e06a40148003018e01340028bf11c760004370802d211207143028103114e00cc0158413027e0092016c319003600a414e805900b6017c70783bb04d60f1c7184001800a2fc429b801b05e200a400782d1059a0a7402d805d05ae099c96c81a500020cda015c007029a1014017844d0c0a1c340824005800a003a012c2c508050016002805900b64eba00dc2f1000e06a401482c50006003c062819d00b201347e18cb31d8e4f4c00d802b0a4a14a42018025047a431a015cc01004b0274710401b829a1ffc2338070801f001c001804d1e960bc401482c51e1e031414e801b046a05343ff81c70872119c7b08f4317ea016402e82ed0f861ff402f8025001e187a00dc007000601347a582f100520b14787829d0352067402c805f00ba006c04280830252423c85085e91ec2019400180070036020c0268f4b05e202140d4819d0252423c01482cd18d21114208909f2142052c16282d1053a2fd40e080df0cf219d484e83308037000c0268f4b05e200a416280c500b2017c02e84e30035009602c805d0049006e787829d0036081411b823121763d845fa8eed1e86009617687c90049006e78787f708723d845fa8f4305da1f0c3fe861f004a003e2f490891dd9000e01480c505e20b1414e800700b2016c026834506ae049c0988203041e000c7a58f0f1e361fdc2258bf50c71000e00382f100520b141ab820f040604c409380c5053a000c3fb844b068a016402d805d037a1e643e2800f176e3eb2007c05900ba0bb400d8b6e8007000c00381a905e200a41628357041204ac1a280c705a20b3414e819d009a340c769900d1f860cdc077810901be0ae484e827d001e062c4be4003800e0bc401482c506ae0d1414e805900b6017402680031b163f8c7e181bd05ae1e5c133826d0fb23df460b83748007001c0ce81a900520d1417883570056083c098829d2386112c0168ecb000635e2016c34500b201745db40038006016402d804b009a42cc3c987950f161e6c8a7816107ba10b405495a30ce6124c491910b12cd00ae02c805d005900a6003802b033a06a499a802905e24a7c001805900b606f43ca914f006235247688ebd01520ccc136826117063b1a018c05900b606f43ca914f0f261e2c002800302be0e5c1998d811ef200ec4978ff507fe3ef2015c029266a001c0ce82f100b60134098802b270618dc8798ed31b163df47e190b30ebe24ba015c00705e20d5c1a280290352016402e802b005b2edc7f0402b85e2081c003836306ae0d1401481a9033a01340158ed304fa25f41e483c706ce431c007402b85e200a401580e50102001c09881270a86001c1ab834500b201745db806e8057001c17883570056081c0938029171a0224233806f00a2006e1a2801a805704c40188207266a06740718b8d07fe09fc8614029a66a001c0ce82f100b201347a58eb91ac209c411980e3124e00b40648b8d1ec23c6c01580291eb22e0c1a281270262504421c93c70fae3d0c7a9914f09224eea138c00705e206a479c93351ac206747878271253e3bb4199826d20de222c45583d5132909c60038f0f05e201347a581a91e724cd46b08c6500b2016c02f805d06ae04c42018f1b23860ebc1e48f43077a0cec46489ef118622f4467888b21ea1ba4346827110fe4b0c95d86db05910cee787833b11560b844ba433b9e1e0f4c44b82e1120d0bc6025800703523e8477d819d1d8209f41cc8f9d0096001c002805900b60bc49d78e10866f016c02e806904ce0b5a007ced31fc638ec0078f7c84fb016402d827d215d0cce459833311d60f4c47c433391660f541e7890a8663016402d805f1ac23c3c8d084bb1dd90cbe0268455226e16c212dc6670ca2096a194c6fd14350c8e3388286863f136ca95431d8db2075c1084129825206d218dcad90aea2b8a186c9c7133a0ecc4c6428595a6271c1d88a628477099c13991c91dc5086e0e286230c52174ca2281cd0225034e0b6943d033209940698b9a842f15d402241df8aea441c3a4955505490616198823b070e061201dc273042d009622e821a80331714175801900761714142837f078e1df414f81df017219e40d980250ae204940bc84bd0e46) (ReplayFast.packedGroup 6 0x8a423191ed226e3ec406585f10111018e1fe822680af1b9c08740558cc615d40ef858309b254fa01fc14302ad00460f082b8801b053c38a87010e2200342a1846f08e611a401f90c718020c6446a8345242e0ba41f381d3038a044c16f80550afe06ac0d08597033201bc069923d000e015c9ee8bc327ee0a7404580630c3201ac00885a9009e1ba45b3857915e10046053807b00ee3c847968f231e4a36bc24784e126f6130c008407b978601ec1cc839b2ae23ccc43f827709a501ee7598da31d5e3ac426984c3091e0ed4576406b95922664043406380c601ac7948f371d6e0a9c7a8406b828a0ddc8b087d51b9a37446d2879b07ad018e7ed8fdf1d920a9c7f3405598020f9c08990c7242e24544b280550332068c078820c80ab053c2a1846900d6431c18c847308de113c0ce817f0d960c5c62782cb05423d747f7903f121a2f9a01fc14f0a8611a4239846f089e065ca8481a1033e2fdc0ce896502260d1406784ad007e102c7ae8fef207e08bc0dc403f895a01ac03183452a12066c16580b928ba1f8ca4c83a1007e381c78d876b186900fe2d48bb30c2e2f32006c7150e021c44385800d007e067c0cc403f8e2a053c29f809908060b7c03d81310a3a00fc4248055039e02941128b1881330fa40ee400d8262148429f814f014200340e4809907d2073416940998a3a001c201819f047e000c0f280b505dd00360a7853f01423bcc09681310a2e147400680990806067c1f4823f000647fc039842e813306fc1fc822b036e05fc19c8154801b053c29f80a11de6029c09681310a2e147429082db001a05640cf817f0132100c19c82df037e039c4528767039a08ac42488d328ba2e8c8fd87890066074417f80a90542082c5258615111902a6618816525120e8405482790f661ed43db907910e2216ca67869d026a059a054c96f0f4e070a006c569001902860d481dd2669003605083f907d200341658073000608fa006c465023e139c3c18361021644dc0a282d91f55000e1e683e907c60f9c0578003001a02a433180c7259221fc40080c915760aa44d740c9818e4b2443f88010cc60aa455a40c78d02265400b8a7681530f341f380af000602a44ca8667150e546c87782a881530f3405792c910fe200400189c10cce0aa458b400d93de00344c189eb0cce4b2443f880105522802001c0af07c60fa41e6800313de282c006c681002e25fa001c3e305c2266c1e680af07ce0b844ca83e927d60c0c0ac89c105c2198c0018115008a45cc4d7400385c20e444db800d00064a22006c5890cc60b844ca92c910f61d2443e88150dd61ca48ec80a90d4e26ec4de82bf23a2473a001c9b7072226541e38571001a024c83482650e021c444d78003253e1bb430689bc815f0fa4506838b015d030e14d89b4815f0f341f183e7078e2b3c1fc8b590d0a198c05786a92b12270c78085190526214c0fe40af8cc65624acc81f310e20bfc18187b518360e944ca40a98b124b2443e87d110fe20ec37587f303ee0a8c34c834f0a0e2852052c6630552214c0ef80448147105c257409d80820652040c3e329520f8c1de808302d60f8c1d4824720de009404e80fd010228944f181631426287c33186db2b3221c42588a0281030f8c0b583a9048e03f4012906f0102260c5088a1d0cce07b4500408181021b6c4ee4081804a198c1f1808102d641bc08789df13020edc14389fc81031bac3738080813b01145068a0b13ba02bc5024083856a00ba040d13302d603f44f3407f8b06077c890407d8db60aca039c3c902b901c627d807e80df121c0ea406b8002084a032c4d5018500fe1de81fe804b00fc0128b5516ae01ac0328acb22662a4437580250b0a01bcab38b1480df0ebc5aa83e325ae05dc0128545024a21ec40f90eb0e92056457c9557057a0ea41d38b490ca21afc09d4065804a16145aa8065137e01bc1d98a592ad22a448a2887b21d61d2457c9557051a2d22037c02516aa01ae09b8b1480cb00945aa867122e62c5202fc58523e20524434887b22460354399403f96ae00945aa8575007e564459c403f804a15140518b550aea1b6c01f8a5911aa2ce40fc8acb15f207641da828d137d00fe351802516aa15d435391d310d21b6c9b690eb0f5a44ec3998b4f147a1a8c399868f079a0ebc46a83910806282412782f3007e4514565403f96aa29e41da8994804b0094022805f005d009602f803f16aa00940328b3915962d5c37883030b1255ac92f827503f2282494d89be80cb009401f8b5514b21b6c565956b16ad00965aa802514b20ecc5654025808a0e441d7805f007e2d540b68b3916ae2b2c37883b507a226fc24a943d141255f401e824d0cde15e42c48025241221fc35287731629017e022803f0b2a0e145aa8b571596251c08a8a58807f00fc0228595152204c41f38876807f01143918b55007e1b8495c8a9107ce0dfc5658b3916ae1ba42c4816d078e0a7c1c0840305be1bdc0a882e9003213fc0fa81c51692015cabf81e90436282410694a50a3e029429b8b4f162a00f42408172807f2a44a688b55071229645658b3916ae1b6c1d986e9007e282424a89bf06462c5202ec3e720cd016e1c4849480b30f9c083812705b900be1f183bd005e013601b84028077188c8e794570582470c96c82da8063020403e80eb02b6078a017c3f902ee))) (q (q (ReplayFast.packedGroup 6 0x6400a8681005e00d401c805f28c20b0c1638ad3003600ac02f91dd09fe1b14369802f28c20b0c56982c700720f9c1c4925703ea0184507821904aa004a030c31307a6432c420405f805e017c59d401b80362a6402794ef05be027400180be80bf00f401c802b0d02017408a88490b2a15c427281db00be2afc52794ed150d017e00c871d0b16344406c887f223e2a4a01cc02f0056006438e89c700ba2124a308595132a15c401e84e513661bac2c5912b1a22036443f40358cce02445e1402f805605b400c8035005e197c31986671786260c10089b30d261f4c4e8402f8d02005400c802b0a0600bcaaf887f10021a6c2c486e9009e270416f8611006a20344a48945159a282c1f4804d017e2c5c1e3951114b62a4c15d83890dee08640478b4b078202ac01c4035806a0b844e04035aabe21fc40080190d021a7c33389c080570054022401989b22c5a00ac05f226600d401586630a8a1a048b989fb156a0f4c00b9597135e292400a80191621017e01a802b0cc61a048b98575150227ec1ea824500be1b6446a8b11156a02240d3405fab4e079a01ac05f005644c4331868122e616145408ab5006a23c401e91ef135d017e1f491310056198c2a28681071212548b985850aea02343da8801135e2ad412583b511ee08844318b0d14921b9c0598b1300bd00ae0339133159a019c1c485450056125405780150d021c745058b1716960f4c126921d08fe2862015c06700c200ac58b8b3b13820c44333824b03da2d42015cb170056282c4e083d30cce0ec4128402b80ce00ac030d55f110220b4033850300de0f9c2c786e90a8a1a042cb955f237a018443e8159102a06dc4d080bd023a44b42d28141162d01be23f8b1680cf019c039913100de2b32039c3e9079212548f782f3072200f418f82150cca11f42b980a72a8a201412f406f93822c5c2a28b2500ce2a4c12586670d021c7423f829109b20fa437583d1223e4adc42b804f29761b8c43f83af02b20b7c1358571007a547c0cb957b0c82061463b406780ce282a00dc6eb0035019e0028a93162e1bac39d887f0f7601bc566958f07c605ac82f83bd0752270403386c704b501be58b800515261bac39d887f101a11fc2c886810e3a0934a658b4b09b2132421891cf16a207b43f981f70d2e55fa033ca931382522c5a84005800a073a009c16f04dd004600885790079003e1e48571033202d40cb8011007a019c16585790c32003c42485d50c8e193c1c7815300260d0c183401181720f242b8801101f6066a008c0b9079215c40cd80670236021412c8679017202b446b950b0021019e0378571059602e461183cb072207bc3be8179011219e405c81b3097a24ac370811900e606fc19691250cb203340cc86f500cd01be1e58571018221240b68093022e04641e5890f0a861c540cc846903de02c40378032818315c41e59508817f0ebc201804d0722088a05bc3e50225016e16f82a9004901660ba83bd056e0a0c2af8533005d005602d86770dee0e2400a80bf07920f9c02c95b305ba0bec8cd8127061e061c1778597231902261c883c703d247fc05f83390c52046404481bf21cd00e636f90c30dee0e2493c803904ae0d9a057d1a500ba2c92055c675007902a6201820d0691028626f81bc813b0a1418683b7076a28da04cc199032a0f1c09e40978dbe5582048d461138d023e2188437208a2d42040c08113dd022e2be84e51ff9021e756943b08da02e42bd872302da477435e86c512560964146809c8107136c1528583043d01ee23d86830cc61c6ca8f8773012203d2035c6df00d501e6192827b2b0203cc04780aa80ef0fdc38c406b8de6043202bc21d06d9014623a8ef280970bcc1f4804c803f136c01e4005a2660ef401283cd25ae05ac83791f7007244c40408005003e26541ea89d8807307acaca401f803e00141e692d7226205ac83791f7074e020c04083a90ca2192436386bf0bc2012c5b9860900722aac5c28a75170245bc36e882480970f340b583a90c920e9c35f801f0bc244c48fb8081000a020c32886c70806072c3048b5900730f545518a2f15362a342c28280803f44c40b583cd20de47dc00f87130805007e54b89a9009500161e692d7226205ac83791f7074e020c04083a90ca2192412386c705fe1afc00f82df16e62a5c4d4942100720014025c747048206c447394cc800b18242f0800507aa2a3436c91a91456015c51640058cc61a1402586d9235229a40028a6e809716dc5bb8a6d16e22a345bd86db076e41740fb86ef1d7e21c42a8886e807326541ea8991139a1b6c061401f879a4b5c898816b20de47dc1d3808301020ea432486bf08060e4c1ca81eb0e261c542f0801f132a0f5403c401f879a0e9c36383a90396194430486490d7e4b5c0f585e10cc602043428263062a00cc32d86d3072e0b8403583b70072007c025869f10a620043a480510b4e168404691d914d901467e380e9012d012e26d85ab0095007e00f823b01c2353a025cfd3012e02dc5224039872e0f341d386d30752196c96b8263062a00cc0f5808105c201ac044844f0be201dc02880c109c200e42d58f8d1fa612dc04b804b17a6063201cc01f17d23b847718ef1035600e472694af01ee0d34432926c80ef3da47c58273056235bc99a8dc280d73c047d98ec31ece3edc13e81470072) (ReplayFast.packedGroup 6 0x4400a8579007a15c44b7871b0db62f04437821720d213c45678379167a0c0403a91f516a500562ba815902da0c6c534804713990046898800f000a00344b786630e5e21a48919079002a005c0ac80110aaa29a456c91e113990066331872f10e2200440680050d06136422082a9099a0abc116846308fe051c4aa9136802f00542cb83e912ca2684898800f000a00344b786630e5e21c43da800107fe0a7486380170032064400e89c300362b3a00ec6630e5e21cc3a5886b0b5e3ae46b0803f1c0d006e00083ff002a0fa44b28663053a44c40078005001a25bc39788710f6a268486380190322035c1fe824b10d241e443887b507d244c40078005001a25bc14e8663003600743c987950f36453c9dd8ed110620f7200ec1bd2b560dea00dcd3b1af2037413d4019800a3f5472090191dba3d740ca80db2b520ff405387930f2a3fbc3cd877700424e3447483da802f122c26d84e50afa40ca00ac005002a006c2c38b18802b000400a819107fe05b42bd84e50e0e0014076803d2262003c006896f0cc61cbc438880d053a21ac1578147037a1e4c3b48c3d051e2c6200ac16d2262003c002800d12de198c00a84d1035a0964282856b01fe1af4362857f032a0abc0288296802b05b439183e9001e0054a1284cb036e01a404c401582da0fa400083ff2262003c002800d12de0a74331857f002a3b547e48f5120220abc06d8147154a0ff429b809b1fce06ac21a4015800a136458c401192de272456a91e114c900060089131001e0014006896f0cc6000430887130e2255ec04982df0ae21cbc43888010d42005c01e4001a262003c002800d12de00443318001007a15e426d872f10e2200400a82df00b6027c33e800d2262003c0028ac114a226d4596831d0a3e00ec595401587d244c4002896f009a0ab4272859706150006898800f000a00344b780110cc600043a680152b31005e00280930af6029458c400187d2001402680b708060ab45af8597072a1c3438180931e563ed48018cdb0616402408080db028e01041b484a5045a118c000892d226d0046006800f00220bdc00b957b05ee0fdc38980c505a64ba496c9278802f003c002800d226225ea008c011042e00140069131001e25bc00b957b02e200641c3897a80330014076808a802f0014006874d2262003c4b7959910e22004331805b00450046007800d0e4600dc27c957b07d247740b694d90b2a0bdc323864f017607c2006c3c7000a44c40088acf001e270c1da82170ae20e44abd83c70dc20fe417b82f5001a1bd4177810d153e12fa006c3c707220014049816d001a06c494880a9152900460089131001e198c00295890e5e00564388801002d004e007800513862a540298ace80230e441e3957a801f003c1c483c907ce56cc24a82fb05f20044194813129ca0b3c177811100e21b4c25393cf2185004600a800f071212543c483c9226656cc16f80110026001456a8a6516460ecc14c4015801e004c00295691679003eac780110792001400e800f005200f426d8019002a2b3c52e83b30115006600e800f2b1e00443318005003100a600e800f2b1e0044331800523de006200ed58f0022198c00285b523b221c400e803d23de021c5678a0d008a1eac58c401d800a00743418b18803b0074011c0051631007600891d910e22004a9882df0db2198c144861b10d2448c40285b52b1e004c1e4871b000a020c83880a700f62f6c56a94d915b1006e0028b3c802700440098005129a25441298b18803329745678a95003a283200bc05b1631004e36c80050e9a003e00280891699001601580130586003c002868123ba021c362850109fe006456189b71576005c4788a05079a2a2412a8389043200ca00cc013284a15fc8ee86c509e21af404382c3000a198c34086e92abe21fc43e88812302200440a874b0092006426c8269088208b4308810d0a6e143c28685b3027210dc22b80db037a44dc3cb88850ffa187200cc87f0f6a2ad44d7824b034e01f41da83e704422922009c03d002600142bc800f0d02006c02682df2a622144400904f011a557c00c401b89b600142bc800f075e23dc9b6887110e62014400874b254a00642d885ad028e118c29e8819014100662c58b0c80270f340028579001e0f9c00980030112006436c8b3700ca2c4200cc00f000a0cd40c7401387c60f9c1f483cd000a15e40078663002601940f3401394a6281421e8ac2801f001437a800f079a004c964887f10f620043a4802b003200f42bc84db254a45ac14a86110dae01dc29b80d1022a292200cd4610055004e00780050cc60fa41f383e3005604544f28a77087a28a2007c02b0dea00143318681001e44c4a30803d0af205b402e811529b2165400a865b0c9e122424381b5036e543401990c7017a01a40c983af07fe009c397928305aa4af443881f52712018c218880d107617e436b8043159255ac541400f82da017408a94d90b2a06ec0d681b5036e431c99a8193004e089403640058056004c00a800f1676165400283f905f600a2002c02b02da003c59d90f708f221242b88013002a01740028087007a19941e4801917b6029c24d8803209e4b24549400f8056004c00a8087007a19941e4816d00321a043748589009e25244a28a0b05be0b8c02683e7001e106c29c8022802b0f2402540138056)) (q (ReplayFast.packedGroup 4 0xaac17e802d036224d40b486cd0d8e1b4c18480310015005e19c85150e8e00b200ac001001e005c022816d002a0e441e381150006013454b89a90012150c0d882ab0515005600c801510e100660078005008a01644b78bc114b900564008001001e198c0028014802f01141f383890002003c02e80170dc20f1c182829f07020ba409782eb2b66015c10d806b02f60bf200bc0012266003c002896f0e9a566443888010cc600561c582a9163100460078005138500360028ace80030054898800f000a00344b78663002e1b6c5e0887110de21a43da88010f9641e400d89cd15b22c9c8f0824b060211043088001091601e40e981d724fe2dc2000c00f000a005400d89cd0cc644c4006896f002e2f044388801164e0aa417384d90d0621a483c8ad923c2085c4ab80010022009c14e803d09ca4aec6838c570b42025400c401b802e44c4002829d001e00344b78bc110e220344349123163215d4331868309b201fc23f80550b06133404a8556802f0054898800f000a00344b786631322238c5348a510aea1a0c26c807f08fe077c02a8583013e036c4048829028e0b9419784c8802b004400083ff09f2009c37a9131001e001400683e929b2165432d864f0a560ff416a9389012e25ea008c00d001e001452e89c3000a198c0079131001a) (ReplayFast.packedGroup 3 0x128001000a2d62000c005002a000c090800100120e5c0408011000a000c52e83b70e9a0b841248685002a15d43c7959903f6184443881d3100a001a004c00f000a270c0008005141a0034001800f000a25bc00a868505c21d342ba8009003e0622004c6df002a15d43c7835d0421001e36f801527ca0b6c051803c8007000cab488d5002a15d400080050026283456783cf1529000e1e383910dc20004007800308062a5c4d48543000e0a7c17482eb0436430a003c0150a8a0f1c00780010722000c20189a9152e150c049857d0efa002400b8239000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28393 : (runProg 6 (evenMask 217) (s28393,get4 s28393 0) p28393).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4123 := (m.poolC true [21, 22] [2] 0 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 30] [48] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h42 h48 h64 h78 h79 h96 h103 h106 h124 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u112 := (R u48 Z2454 48)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u126 := (R u128 (R u124 (R u96 Z3303 96) 124) 128)
  have u120 := (R u128 (R u124 (R u96 Z3308 96) 124) 128)
  have good : Claims4 f s28393 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3651,Z7759,(R u1 Z4 1)⟩,⟨Z944,(R (R Z5266 u103 103) u126 126),Z944,Z944⟩,⟨(R u128 (R u96 Z1650 96) 128),Z6186,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2649,(R Z7076 u80 80),Z2649,Z2649⟩⟩,⟨⟨(R u68 Z170 68),Z3885,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1114,(R (R (R Z5454 u42 42) u103 103) u106 106),Z1114,Z1114⟩,⟨(R u117 Z1903 117),Z6380,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2808 53),Z7245,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4384 u42 42) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),(R Z5678 u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2128 121),Z6638,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u128 (R u124 Z3084 124) 128),(R Z7424 u80 80),(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨(R u78 Z684 78),Z5065,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1423,(R (R Z5862 u126 126) u127 127),Z1423,Z1423⟩,⟨(R u48 Z2402 48),Z6853,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3424,Z7555,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3738,Z7805,(R u65 Z25 65)⟩,⟨(R u4 Z978 4),(R (R Z5308 u120 120) u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1738 u42 42),(R Z6236 u80 80),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R Z2692 u60 60),Z7115,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u65 Z213 65),Z4154,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1131,(R Z5498 u127 127),Z1131,Z1131⟩,⟨Z1954,Z6454,Z1954,Z1954⟩,⟨(R Z2885 u64 64),Z7284,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4524 u103 103),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1305,(R (R Z5723 u103 103) u126 126),Z1305,Z1305⟩,⟨Z2224,Z6682,Z2224,Z2224⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7445 u80 80),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z744 79),(R Z5114 u127 127),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1473,Z5990,Z1473,Z1473⟩,⟨(R u48 Z2461 48),Z6914,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3489,Z7602,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3795,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z5353 u42 42) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1799,(R Z6304 u80 80),Z1799,Z1799⟩,⟨(R u117 Z2737 117),Z7167,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z303 u15 15),Z4218,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1158,(R (R Z5541 u103 103) u127 127),Z1158,Z1158⟩,⟨Z1982,Z6514,Z1982,Z1982⟩,⟨(R u121 Z2935 121),Z7329,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4574 u42 42) u106 106) u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1339,(R (R Z5763 u42 42) u106 106),Z1339,Z1339⟩,⟨(R u124 Z2278 124),Z6758,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3321,(R Z7464 u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5155 u42 42) u106 106) u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u78 Z1532 78),Z6054,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6973,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3546,Z7669,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3854,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1067 117),(R Z5386 u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1837 4),(R Z6334 u80 80),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2754 53),Z7212,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4307 u126 126),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1186,(R (R Z5583 u120 120) u127 127),Z1186,Z1186⟩,⟨(R u48 Z2050 48),Z6574,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7398 u80 80),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4690 u127 127),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1386,Z5802,Z1386,Z1386⟩,⟨Z2325,(R Z6790 u80 80),Z2325,Z2325⟩,⟨Z3375,(R Z7486 u80 80),Z3375,Z3375⟩⟩,⟨⟨Z897,Z5202,Z897,Z897⟩,⟨(R u96 Z1581 96),Z6130,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2608,(R Z7038 u80 80),Z2608,Z2608⟩,⟨Z3591,Z7702,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3682,Z7766,(R u1 Z11 1)⟩,⟨Z954,(R (R (R Z5273 u42 42) u106 106) u120 120),Z954,Z954⟩,⟨Z1680,Z6202,Z1680,Z1680⟩,⟨Z2661,(R Z7080 u80 80),Z2661,Z2661⟩⟩,⟨⟨(R u68 Z174 68),Z4122,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1118,(R (R Z5464 u42 42) u106 106),Z1118,Z1118⟩,⟨(R u117 Z1917 117),Z6402,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2818 53),Z7259,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z436,(R Z4418 u127 127),Z436,Z436⟩,⟨(R u121 Z1270 121),(R (R Z5703 u120 120) u126 126),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2206,Z6654,Z2206,Z2206⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z7428 u80 80),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u78 Z688 78),(R Z5077 u103 103),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u124 (R u96 Z1427 96) 124),Z5903,(R u124 (R u96 Z1427 96) 124),(R u124 (R u96 Z1427 96) 124)⟩,⟨(R u48 Z2407 48),Z6865,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3430,Z7567,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3759,Z7824,(R u65 Z29 65)⟩,⟨(R u4 Z986 4),(R (R Z5317 u42 42) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1761,Z6254,Z1761,Z1761⟩,⟨(R u124 Z2706 124),Z7126,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4186 u127 127),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1136,(R (R Z5505 u120 120) u127 127),Z1136,Z1136⟩,⟨Z1963,Z6472,Z1963,Z1963⟩,⟨(R u57 Z2918 57),(R Z7295 u80 80),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u79 Z526 79),(R (R Z4545 u103 103) u126 126),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1319,(R (R Z5741 u103 103) u126 126),Z1319,Z1319⟩,⟨Z2235,Z6696,Z2235,Z2235⟩,⟨(R Z3179 u64 64),(R Z7449 u80 80),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u79 Z748 79),Z5133,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1497,Z6006,Z1497,Z1497⟩,⟨(R u48 Z2469 48),(R Z6933 u80 80),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3498,Z7637,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3803,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1027 53),(R (R (R Z5363 u42 42) u103 103) u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1815,(R Z6312 u80 80),Z1815,Z1815⟩,⟨(R u117 Z2741 117),Z7186,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z330 u103 103),(R Z4247 u126 126),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1163,(R (R Z5546 u42 42) u106 106),Z1163,Z1163⟩,⟨Z1998,Z6526,Z1998,Z1998⟩,⟨(R u121 Z2939 121),Z7349,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4583 u42 42) u106 106) u126 126),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1347,(R (R (R Z5775 u42 42) u106 106) u120 120),Z1347,Z1347⟩,⟨Z2297,Z6776,Z2297,Z2297⟩,⟨Z3331,(R Z7470 u80 80),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z845 65),(R Z5164 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 (R u78 Z1540 78) 96),Z6074,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨Z2576,Z6986,Z2576,Z2576⟩,⟨Z3551,Z7674,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3873,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1079,(R Z5396 u127 127),Z1079,Z1079⟩,⟨(R u68 Z1853 68),(R Z6340 u80 80),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2758 53),Z7221,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4314,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1203 u32 32),(R Z5655 u103 103),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R Z2079 u103 103) u120 120),Z6588,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u57 Z3011 57),(R Z7405 u80 80),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R Z4705 u127 127),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1390,(R (R Z5812 u120 120) u126 126),Z1390,Z1390⟩,⟨Z2344,Z6814,Z2344,Z2344⟩,⟨Z3382,Z7506,Z3382,Z3382⟩⟩,⟨⟨Z908,(R Z5218 u120 120),Z908,Z908⟩,⟨(R u96 (R u79 Z1587 79) 96),Z6148,(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨Z2613,Z7048,Z2613,Z2613⟩,⟨Z3611,Z7720,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3691,Z7783,(R u1 Z15 1)⟩,⟨Z964,(R Z5290 u126 126),Z964,Z964⟩,⟨(R u65 Z1698 65),Z6214,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2666,Z7104,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z181 1),Z4127,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1123,(R (R (R Z5469 u42 42) u106 106) u120 120),Z1123,Z1123⟩,⟨Z1937,Z6418,Z1937,Z1937⟩,⟨(R u53 Z2822 53),Z7272,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4476 u42 42) u106 106),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u121 Z1277 121),(R (R (R Z5711 u42 42) u103 103) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2215,Z6661,Z2215,Z2215⟩,⟨(R u128 (R u124 Z3095 124) 128),(R Z7432 u80 80),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R u78 Z698 78),(R Z5087 u127 127),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u124 (R u96 Z1433 96) 124),Z5962,(R u124 (R u96 Z1433 96) 124),(R u124 (R u96 Z1433 96) 124)⟩,⟨Z2415,Z6872,Z2415,Z2415⟩,⟨Z3446,Z7578,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3776,Z7835,(R u65 Z33 65)⟩,⟨(R u68 Z999 68),Z5328,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1765,Z6274,Z1765,Z1765⟩,⟨(R u53 Z2722 53),Z7134,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u78 Z262 78),Z4194,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1146,Z5526,Z1146,Z1146⟩,⟨Z1969,Z6482,Z1969,Z1969⟩,⟨(R u57 Z2922 57),(R Z7300 u80 80),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u79 Z538 79),(R (R Z4554 u42 42) u106 106),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1328,(R (R (R Z5749 u103 103) u120 120) u127 127),Z1328,Z1328⟩,⟨Z2239,Z6725,Z2239,Z2239⟩,⟨Z3183,(R Z7454 u80 80),Z3183,Z3183⟩⟩,⟨⟨(R (R u79 Z752 79) u80 80),(R Z5142 u103 103),(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨Z1505,Z6018,Z1505,Z1505⟩,⟨(R (R u48 Z2478 48) u64 64),(R Z6937 u80 80),(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,⟨Z3505,Z7646,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3826,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1043 53),(R (R Z5372 u103 103) u127 127),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1822 4),(R Z6320 u80 80),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2745 117),(R Z7193 u80 80),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4252 u127 127),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1174,Z5551,Z1174,Z1174⟩,⟨Z2030,Z6546,Z2030,Z2030⟩,⟨(R u121 Z2943 121),Z7367,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4587 u42 42) u106 106) u127 127),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1370,(R (R (R Z5781 u42 42) u106 106) u126 126),Z1370,Z1370⟩,⟨Z2313,(R Z6782 u80 80),Z2313,Z2313⟩,⟨Z3351,(R Z7475 u80 80),Z3351,Z3351⟩⟩,⟨⟨Z859,(R Z5185 u126 126),Z859,Z859⟩,⟨Z1566,Z6086,Z1566,Z1566⟩,⟨Z2598,Z7005,Z2598,Z2598⟩,⟨Z3575,Z7679,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3877,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1092,(R (R Z5413 u120 120) u126 126),Z1092,Z1092⟩,⟨(R u68 Z1860 68),Z6354,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2762 53),Z7232,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4332 u42 42) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1209,(R (R Z5663 u42 42) u106 106),Z1209,Z1209⟩,⟨Z2083,Z6610,Z2083,Z2083⟩,⟨(R u57 Z3015 57),(R Z7411 u80 80),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4717 u120 120) u127 127),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1394,(R Z5827 u127 127),Z1394,Z1394⟩,⟨Z2348,Z6824,Z2348,Z2348⟩,⟨Z3388,Z7520,Z3388,Z3388⟩⟩,⟨⟨Z915,(R Z5231 u120 120),Z915,Z915⟩,⟨(R u96 Z1634 96),Z6160,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2623,(R Z7068 u80 80),Z2623,Z2623⟩,⟨Z3633,Z7728,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3727,Z7791,(R u65 Z20 65)⟩,⟨Z969,(R Z5302 u127 127),Z969,Z969⟩,⟨Z1718,Z6224,Z1718,Z1718⟩,⟨Z2678,Z7111,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z206 65),Z4143,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1127,(R Z5479 u126 126),Z1127,Z1127⟩,⟨Z1947,Z6434,Z1947,Z1947⟩,⟨Z2878,Z7279,Z2878,Z2878⟩⟩,⟨⟨(R u78 Z478 78),(R (R (R Z4514 u42 42) u103 103) u106 106),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1288,(R (R (R (R Z5716 u42 42) u103 103) u106 106) u127 127),Z1288,Z1288⟩,⟨Z2220,Z6668,Z2220,Z2220⟩,⟨(R u124 Z3102 124),(R Z7440 u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R Z5101 u127 127),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨Z1450,Z5974,Z1450,Z1450⟩,⟨(R u48 Z2455 48),Z6879,(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3472,Z7588,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3787,Z7843,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1008 68),Z5332,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1787,(R Z6296 u80 80),Z1787,Z1787⟩,⟨(R u53 Z2729 53),Z7149,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z274 78),Z4199,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1152,(R Z5534 u103 103),Z1152,Z1152⟩,⟨Z1973,Z6498,Z1973,Z1973⟩,⟨(R u121 Z2930 121),(R Z7304 u80 80),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4566 u42 42) u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1335,(R (R (R Z5757 u42 42) u106 106) u120 120),Z1335,Z1335⟩,⟨(R u48 Z2247 48),Z6740,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3235 u64 64),(R Z7458 u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R u79 Z756 79) u80 80),(R (R Z5149 u42 42) u106 106),(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨(R u96 Z1527 96),(R Z6042 u80 80),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6941 u80 80),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3536,Z7654,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3830,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1059 117),(R (R (R Z5378 u42 42) u106 106) u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1831 4),(R Z6326 u80 80),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2750 117),(R Z7199 u80 80),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4275 u42 42) u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1179,(R Z5565 u127 127),Z1179,Z1179⟩,⟨(R u48 Z2038 48),Z6558,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u57 Z2951 57),Z7388,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z599,(R Z4648 u127 127),Z599,Z599⟩,⟨Z1377,(R (R (R (R Z5788 u42 42) u106 106) u126 126) u127 127),Z1377,Z1377⟩,⟨Z2320,(R Z6786 u80 80),Z2320,Z2320⟩,⟨Z3357,(R Z7480 u80 80),Z3357,Z3357⟩⟩,⟨⟨Z885,(R (R Z5192 u126 126) u127 127),Z885,Z885⟩,⟨(R (R Z1576 u15 15) u32 32),Z6114,(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨Z2602,Z7023,Z2602,Z2602⟩,⟨Z3583,Z7688,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3881,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1100,(R Z5427 u120 120),Z1100,Z1100⟩,⟨Z1871,Z6366,Z1871,Z1871⟩,⟨(R u117 Z2789 117),Z7238,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4367 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1219 96),(R (R (R Z5668 u42 42) u106 106) u120 120),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u121 Z2121 121),Z6622,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3039 121),(R Z7419 u80 80),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z4730 u126 126) u127 127),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R Z1418 u60 60),(R Z5855 u126 126),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u48 Z2362 48),Z6836,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3417,Z7536,Z3417,Z3417⟩⟩,⟨⟨Z938,(R (R Z5248 u42 42) u106 106),Z938,Z938⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z6174 u80 80),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2639,(R Z7072 u80 80),Z2639,Z2639⟩,⟨Z3641,Z7751,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3671,Z7760,(R u1 Z8 1)⟩,⟨Z948,(R (R Z5267 u103 103) u127 127),Z948,Z948⟩,⟨(R u96 (R Z1653 u80 80) 96),Z6188,(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩,⟨Z2658,(R Z7077 u80 80),Z2658,Z2658⟩⟩,⟨⟨(R u68 Z171 68),Z3886,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1115,(R Z5459 u103 103),Z1115,Z1115⟩,⟨(R u117 Z1905 117),Z6382,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2809 53),Z7246,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z427 65),Z4392,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),(R Z5686 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2189,Z6644,Z2189,Z2189⟩,⟨(R u128 (R u124 Z3085 124) 128),(R Z7425 u80 80),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R u78 Z685 78),(R Z5071 u126 126),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u124 Z1424 124),(R (R Z5865 u120 120) u127 127),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u48 Z2403 48),Z6857,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3425,Z7558,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3739,Z7809,(R u65 Z26 65)⟩,⟨(R u4 Z980 4),(R (R Z5309 u120 120) u127 127),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1744,Z6238,Z1744,Z1744⟩,⟨(R u124 Z2694 124),Z7122,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u65 Z214 65),Z4167,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1132,(R Z5501 u126 126),Z1132,Z1132⟩,⟨Z1959,Z6458,Z1959,Z1959⟩,⟨(R u57 Z2914 57),Z7287,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z517,(R Z4535 u103 103),Z517,Z517⟩,⟨Z1310,(R (R Z5724 u103 103) u127 127),Z1310,Z1310⟩,⟨Z2225,Z6690,Z2225,Z2225⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7446 u80 80),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 Z745 79),(R Z5127 u103 103),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1479,Z5994,Z1479,Z1479⟩,⟨(R u48 Z2463 48),(R Z6917 u80 80),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3491,Z7619,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3799,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1016 68),Z5357,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1805,(R Z6306 u80 80),Z1805,Z1805⟩,⟨(R u117 Z2738 117),Z7168,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z306 u15 15),Z4219,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1160,(R (R Z5542 u42 42) u106 106),Z1160,Z1160⟩,⟨Z1984,Z6518,Z1984,Z1984⟩,⟨(R u121 Z2936 121),Z7333,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4576 u42 42) u106 106) u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1340,(R (R (R Z5764 u42 42) u106 106) u120 120),Z1340,Z1340⟩,⟨(R (R Z2290 u106 106) u112 112),Z6761,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3323,(R Z7465 u80 80),Z3323,Z3323⟩⟩,⟨⟨Z833,(R (R (R Z5156 u42 42) u106 106) u127 127),Z833,Z833⟩,⟨(R u78 Z1534 78),Z6058,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6976,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3547,Z7670,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3861,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1069 117),(R Z5388 u126 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1838 4),(R Z6336 u80 80),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2755 53),Z7215,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4309 u127 127),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1189,(R (R Z5586 u126 126) u127 127),Z1189,Z1189⟩,⟨Z2053,Z6578,Z2053,Z2053⟩,⟨(R u121 Z2981 121),(R Z7399 u80 80),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4692 u127 127),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1387,(R Z5805 u126 126),Z1387,Z1387⟩,⟨Z2332,(R Z6791 u80 80),Z2332,Z2332⟩,⟨Z3376,Z7499,Z3376,Z3376⟩⟩,⟨⟨Z899,(R Z5207 u127 127),Z899,Z899⟩,⟨(R u96 (R u79 Z1582 79) 96),Z6138,(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨Z2609,Z7041,Z2609,Z2609⟩,⟨Z3594,Z7715,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3683,Z7778,(R u1 Z12 1)⟩,⟨Z956,(R (R (R Z5275 u42 42) u106 106) u126 126),Z956,Z956⟩,⟨(R u65 Z1689 65),Z6206,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2662,Z7087,Z2662,Z2662⟩⟩,⟨⟨Z175,Z4123,Z175,Z175⟩,⟨Z1119,(R (R Z5465 u42 42) u106 106),Z1119,Z1119⟩,⟨Z1924,Z6406,Z1924,Z1924⟩,⟨(R u53 Z2819 53),Z7262,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z440,(R Z4419 u127 127),Z440,Z440⟩,⟨(R u121 Z1271 121),(R (R Z5704 u120 120) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2207,Z6656,Z2207,Z2207⟩,⟨(R u128 (R u124 Z3090 124) 128),(R Z7429 u80 80),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z5078 u42 42) u106 106),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u124 Z1429 124),Z5923,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u48 Z2409 48),Z6866,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3441,Z7572,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3762,Z7827,(R u65 Z30 65)⟩,⟨(R u4 Z987 4),Z5319,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1762 u106 106),Z6262,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u124 Z2707 124),Z7131,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4187 u127 127),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1137,(R (R Z5508 u126 126) u127 127),Z1137,Z1137⟩,⟨Z1965,Z6474,Z1965,Z1965⟩,⟨(R u57 Z2919 57),(R Z7297 u80 80),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u79 Z531 79),(R (R Z4548 u103 103) u126 126),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1320,(R (R Z5742 u103 103) u127 127),Z1320,Z1320⟩,⟨Z2236,Z6704,Z2236,Z2236⟩,⟨(R Z3180 u64 64),(R Z7450 u80 80),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u79 Z749 79),(R Z5134 u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1498,Z6008,Z1498,Z1498⟩,⟨(R u48 Z2472 48),(R Z6934 u80 80),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3500,Z7639,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3806,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1032 53),(R Z5368 u103 103),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1816 u103 103),(R Z6314 u80 80),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2742 117),(R Z7188 u80 80),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z334,(R Z4249 u127 127),Z334,Z334⟩,⟨Z1165,(R (R (R Z5547 u42 42) u106 106) u120 120),Z1165,Z1165⟩,⟨Z2000,Z6534,Z2000,Z2000⟩,⟨(R u121 Z2940 121),Z7350,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4584 u42 42) u106 106) u126 126),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1349,(R (R (R Z5777 u42 42) u106 106) u126 126),Z1349,Z1349⟩,⟨Z2304,(R Z6779 u80 80),Z2304,Z2304⟩,⟨Z3337,(R Z7471 u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z849 65),(R Z5170 u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u78 Z1543 78),Z6078,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2581,Z6988,Z2581,Z2581⟩,⟨Z3566,Z7675,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3874,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1087,Z5403,Z1087,Z1087⟩,⟨(R u68 Z1854 68),(R Z6342 u80 80),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2759 53),Z7224,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z379 68),Z4315,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1205,(R Z5657 u103 103),Z1205,Z1205⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),Z6594,(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,⟨(R u57 Z3012 57),(R Z7407 u80 80),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R Z4706 u127 127),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1391,(R (R Z5813 u120 120) u127 127),Z1391,Z1391⟩,⟨Z2345,Z6820,Z2345,Z2345⟩,⟨Z3384,Z7507,Z3384,Z3384⟩⟩,⟨⟨Z911,(R Z5220 u126 126),Z911,Z911⟩,⟨(R u79 Z1591 79),Z6150,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2618,Z7050,Z2618,Z2618⟩,⟨Z3613,Z7723,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3696,Z7784,(R u1 Z16 1)⟩,⟨Z966,(R Z5291 u127 127),Z966,Z966⟩,⟨(R u65 Z1700 65),Z6218,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2667,Z7105,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z182 1),Z4133,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1124,(R (R (R Z5471 u42 42) u106 106) u126 126),Z1124,Z1124⟩,⟨Z1939,Z6422,Z1939,Z1939⟩,⟨(R u117 Z2845 117),Z7274,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4491,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u121 Z1279 121),(R (R (R Z5712 u42 42) u103 103) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2216,Z6662,Z2216,Z2216⟩,⟨(R u128 (R u124 Z3096 124) 128),(R Z7435 u80 80),(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z5088,(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R u124 (R u96 Z1438 96) 124),Z5966,(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨Z2418,Z6874,Z2418,Z2418⟩,⟨Z3469,Z7582,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3778,Z7837,(R u65 Z34 65)⟩,⟨(R u68 Z1002 68),(R Z5329 u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1770,Z6284,Z1770,Z1770⟩,⟨(R u53 Z2724 53),Z7139,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u78 Z263 78),Z4195,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1147,(R Z5528 u120 120),Z1147,Z1147⟩,⟨Z1970,Z6484,Z1970,Z1970⟩,⟨(R u57 Z2926 57),(R Z7301 u80 80),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z543,(R (R Z4556 u42 42) u106 106),Z543,Z543⟩,⟨Z1330,(R (R (R Z5752 u103 103) u126 126) u127 127),Z1330,Z1330⟩,⟨Z2240,(R Z6733 u80 80),Z2240,Z2240⟩,⟨(R Z3232 u64 64),(R Z7455 u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),(R (R Z5146 u103 103) u126 126),(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨Z1507,Z6020,Z1507,Z1507⟩,⟨(R (R u48 Z2479 48) u64 64),(R Z6938 u80 80),(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,⟨Z3527,Z7647,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3827,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1053 117),(R (R Z5373 u42 42) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1825 4),(R Z6322 u80 80),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2747 117),(R Z7196 u80 80),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4257,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1176,(R Z5557 u126 126),Z1176,Z1176⟩,⟨Z2031,Z6548,Z2031,Z2031⟩,⟨(R u121 Z2944 121),Z7380,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4588 u42 42) u106 106) u127 127),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1372,(R (R (R Z5782 u42 42) u106 106) u127 127),Z1372,Z1372⟩,⟨Z2316,(R Z6783 u80 80),Z2316,Z2316⟩,⟨Z3352,(R Z7476 u80 80),Z3352,Z3352⟩⟩,⟨⟨Z864,(R Z5186 u127 127),Z864,Z864⟩,⟨Z1568,Z6094,Z1568,Z1568⟩,⟨Z2599,Z7018,Z2599,Z2599⟩,⟨Z3579,Z7680,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3878,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1093,(R (R Z5414 u120 120) u127 127),Z1093,Z1093⟩,⟨(R u68 Z1862 68),Z6358,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2763 53),Z7234,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z392 1),Z4340,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1210 96),(R (R Z5664 u42 42) u106 106),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u57 Z2095 57),Z6614,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7414 u80 80),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4718 u120 120) u127 127),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1397,(R Z5831 u127 127),Z1397,Z1397⟩,⟨(R u48 Z2350 48),Z6825,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3390,Z7526,Z3390,Z3390⟩⟩,⟨⟨Z916,(R Z5233 u126 126),Z916,Z916⟩,⟨(R u128 (R u96 Z1636 96) 128),Z6162,(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2634,(R Z7069 u80 80),Z2634,Z2634⟩,⟨Z3635,Z7730,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3730,Z7792,(R u65 Z21 65)⟩,⟨Z970,(R Z5303 u120 120),Z970,Z970⟩,⟨(R Z1734 u42 42),Z6226,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2679,Z7112,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z207 65),(R Z4146 u103 103),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1128,(R Z5486 u126 126),Z1128,Z1128⟩,⟨Z1948,Z6438,Z1948,Z1948⟩,⟨(R Z2880 u64 64),Z7280,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z490 u106 106),(R (R (R Z4516 u42 42) u103 103) u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1299,(R Z5717 u103 103),Z1299,Z1299⟩,⟨Z2221,Z6674,Z2221,Z2221⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7441 u80 80),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R (R Z5105 u42 42) u106 106),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨Z1455,Z5978,Z1455,Z1455⟩,⟨(R u48 Z2456 48),Z6889,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3477,Z7593,Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3789,Z7844,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1010 68),Z5334,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1788,(R Z6298 u80 80),Z1788,Z1788⟩,⟨(R u53 Z2732 53),Z7155,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z277,(R Z4210 u103 103),Z277,Z277⟩,⟨Z1154,(R Z5536 u103 103),Z1154,Z1154⟩,⟨Z1974,Z6502,Z1974,Z1974⟩,⟨(R u121 Z2932 121),(R Z7305 u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4568 u42 42) u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1336,(R (R (R Z5759 u42 42) u106 106) u126 126),Z1336,Z1336⟩,⟨(R u48 Z2249 48),Z6745,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3237,(R Z7459 u80 80),Z3237,Z3237⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5151 u42 42) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u96 Z1528 96),(R Z6044 u80 80),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6942 u80 80),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3540,Z7656,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3832,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1062 117),(R (R (R Z5380 u42 42) u106 106) u126 126),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1833 4),(R Z6328 u80 80),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2751 117),(R Z7200 u80 80),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4276 u42 42) u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1180,(R Z5575 u126 126),Z1180,Z1180⟩,⟨(R u48 Z2044 48),Z6560,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 Z2953 57),Z7389,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z618,Z4674,Z618,Z618⟩,⟨Z1378,(R Z5792 u120 120),Z1378,Z1378⟩,⟨Z2321,(R Z6787 u80 80),Z2321,Z2321⟩,⟨Z3359,(R Z7481 u80 80),Z3359,Z3359⟩⟩,⟨⟨Z887,Z5194,Z887,Z887⟩,⟨(R (R Z1577 u15 15) u32 32),Z6118,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2605,Z7024,Z2605,Z2605⟩,⟨Z3585,Z7693,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3882,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1101,(R Z5429 u126 126),Z1101,Z1101⟩,⟨(R u53 Z1874 53),Z6370,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R (R Z2805 u120 120) u126 126),Z7241,(R (R Z2805 u120 120) u126 126),(R (R Z2805 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4368 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1222 96),(R (R (R Z5670 u42 42) u106 106) u126 126),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2123 121),Z6630,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3040 121),(R Z7420 u80 80),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u79 Z640 79),Z5058,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R (R Z1419 u32 32) u60 60),(R Z5856 u127 127),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R u78 Z2383 78),Z6843,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3418,Z7542,Z3418,Z3418⟩⟩,⟨⟨Z940,(R (R (R Z5258 u42 42) u103 103) u106 106),Z940,Z940⟩,⟨(R u96 Z1643 96),(R Z6176 u80 80),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2645,(R Z7073 u80 80),Z2645,Z2645⟩,⟨Z3642,Z7754,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3675,Z7763,(R u1 Z9 1)⟩,⟨Z950,(R (R Z5268 u42 42) u106 106),Z950,Z950⟩,⟨Z1659,Z6190,Z1659,Z1659⟩,⟨Z2659,(R Z7078 u80 80),Z2659,Z2659⟩⟩,⟨⟨(R u68 Z172 68),Z3954,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1116,(R (R Z5460 u103 103) u120 120),Z1116,Z1116⟩,⟨(R u117 Z1907 117),Z6386,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2810 53),Z7248,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4398,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1265 121),(R Z5696 u126 126),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2196,Z6646,Z2196,Z2196⟩,⟨(R u124 Z3086 124),(R Z7426 u80 80),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u78 Z686 78),(R Z5072 u127 127),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u96 Z1425 96),(R (R Z5868 u126 126) u127 127),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u48 Z2404 48),Z6860,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3427,Z7561,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3756,Z7812,(R u65 Z27 65)⟩,⟨(R u4 Z982 4),(R (R Z5312 u126 126) u127 127),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1750,Z6242,Z1750,Z1750⟩,⟨(R u124 Z2700 124),Z7124,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨Z225,Z4171,Z225,Z225⟩,⟨Z1134,(R Z5502 u127 127),Z1134,Z1134⟩,⟨Z1961,Z6462,Z1961,Z1961⟩,⟨(R u57 Z2916 57),Z7288,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4536 u103 103),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1313,(R (R Z5730 u103 103) u126 126),Z1313,Z1313⟩,⟨Z2230,Z6692,Z2230,Z2230⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7447 u80 80),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5128 u42 42) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1495,Z5998,Z1495,Z1495⟩,⟨(R u48 Z2465 48),Z6928,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3493,Z7624,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z88,Z3800,Z88,Z88⟩,⟨Z1018,Z5358,Z1018,Z1018⟩,⟨(R Z1813 u103 103),(R Z6308 u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2739 117),Z7182,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u79 Z315 79),Z4224,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1161,(R (R Z5543 u42 42) u106 106),Z1161,Z1161⟩,⟨Z1986,Z6520,Z1986,Z1986⟩,⟨(R u121 Z2937 121),Z7339,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4581 u42 42) u106 106) u126 126),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1341,(R (R (R Z5766 u42 42) u106 106) u126 126),Z1341,Z1341⟩,⟨Z2295,(R Z6764 u80 80),Z2295,Z2295⟩,⟨Z3325,(R Z7466 u80 80),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z840 65),Z5157,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1537 96),Z6062,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2560,Z6978,Z2560,Z2560⟩,⟨Z3548,Z7671,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3866,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1070,(R Z5389 u127 127),Z1070,Z1070⟩,⟨(R u68 Z1848 68),(R Z6337 u80 80),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2756 53),Z7217,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4310 u127 127),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1195,(R (R (R Z5653 u42 42) u103 103) u106 106),Z1195,Z1195⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),Z6582,(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨Z2999,(R Z7400 u80 80),Z2999,Z2999⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4695 u120 120),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1388,(R Z5806 u127 127),Z1388,Z1388⟩,⟨Z2334,Z6801,Z2334,Z2334⟩,⟨Z3378,Z7501,Z3378,Z3378⟩⟩,⟨⟨Z901,(R (R Z5212 u42 42) u106 106),Z901,Z901⟩,⟨(R u96 Z1584 96),Z6142,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2610,Z7042,Z2610,Z2610⟩,⟨Z3596,Z7718,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3684,Z7779,(R u1 Z13 1)⟩,⟨Z958,(R (R (R Z5276 u42 42) u106 106) u127 127),Z958,Z958⟩,⟨(R u65 Z1692 65),Z6210,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2663,Z7091,Z2663,Z2663⟩⟩,⟨⟨(R u1 Z176 1),Z4125,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1121,(R (R Z5467 u42 42) u106 106),Z1121,Z1121⟩,⟨Z1928,Z6410,Z1928,Z1928⟩,⟨(R u53 Z2820 53),Z7265,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4469 u103 103),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u121 Z1274 121),(R (R (R Z5708 u42 42) u103 103) u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2210,Z6658,Z2210,Z2210⟩,⟨(R u128 (R u124 Z3091 124) 128),(R Z7430 u80 80),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R u78 Z696 78),Z5079,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u124 Z1430 124),Z5954,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2412,Z6870,Z2412,Z2412⟩,⟨Z3443,Z7573,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,Z7833,(R u65 Z31 65)⟩,⟨(R u4 Z989 4),Z5322,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1763 u106 106),Z6270,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2715 u120 120),Z7132,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨Z251,(R Z4188 u127 127),Z251,Z251⟩,⟨Z1138,(R Z5521 u103 103),Z1138,Z1138⟩,⟨Z1966,Z6478,Z1966,Z1966⟩,⟨(R u57 Z2920 57),(R Z7298 u80 80),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4549 u103 103) u127 127),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1322,(R (R Z5746 u103 103) u127 127),Z1322,Z1322⟩,⟨Z2237,(R Z6716 u80 80),Z2237,Z2237⟩,⟨(R Z3181 u64 64),(R Z7451 u80 80),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u79 Z750 79),(R Z5136 u126 126),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1499,Z6010,Z1499,Z1499⟩,⟨(R (R u48 Z2475 48) u64 64),(R Z6935 u80 80),(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,⟨Z3501,Z7640,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3809,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z5369 u103 103) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1817 u103 103),(R Z6316 u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2743 117),(R Z7190 u80 80),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4250 u127 127),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1167,(R (R (R Z5549 u42 42) u106 106) u126 126),Z1167,Z1167⟩,⟨Z2001,Z6538,Z2001,Z2001⟩,⟨(R u121 Z2941 121),Z7356,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4585 u42 42) u106 106) u127 127),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1358,(R (R (R Z5778 u42 42) u106 106) u127 127),Z1358,Z1358⟩,⟨Z2308,(R Z6780 u80 80),Z2308,Z2308⟩,⟨Z3339,(R Z7472 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z851 65),(R Z5171 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1553,Z6080,Z1553,Z1553⟩,⟨Z2582,Z6997,Z2582,Z2582⟩,⟨Z3568,Z7676,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3875,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1088,(R Z5407 u127 127),Z1088,Z1088⟩,⟨(R u68 Z1857 68),(R Z6344 u80 80),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2760 53),Z7227,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z384 u80 80),(R Z4328 u103 103),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R Z1207 u32 32),(R (R Z5661 u103 103) u126 126),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),Z6602,(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,⟨(R u57 Z3013 57),(R Z7408 u80 80),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R Z4707 u127 127),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1392,(R (R Z5816 u126 126) u127 127),Z1392,Z1392⟩,⟨Z2346,Z6821,Z2346,Z2346⟩,⟨Z3385,Z7510,Z3385,Z3385⟩⟩,⟨⟨Z913,(R Z5221 u127 127),Z913,Z913⟩,⟨(R u79 Z1593 79),Z6154,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2620,Z7051,Z2620,Z2620⟩,⟨Z3620,Z7724,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3719,Z7787,(R u1 Z17 1)⟩,⟨Z967,Z5298,Z967,Z967⟩,⟨Z1706,Z6220,Z1706,Z1706⟩,⟨Z2669,Z7107,Z2669,Z2669⟩⟩,⟨⟨(R u1 Z186 1),Z4134,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1125,(R (R (R Z5472 u42 42) u106 106) u127 127),Z1125,Z1125⟩,⟨Z1942,Z6426,Z1942,Z1942⟩,⟨(R (R (R Z2857 u103 103) u120 120) u127 127),Z7275,(R (R (R Z2857 u103 103) u120 120) u127 127),(R (R (R Z2857 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4499 u120 120),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u121 Z1280 121),(R (R (R (R Z5713 u42 42) u103 103) u106 106) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2217,Z6664,Z2217,Z2217⟩,⟨(R u128 (R u124 Z3097 124) 128),(R Z7438 u80 80),(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R (R Z5092 u42 42) u106 106),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R u124 (R u96 Z1439 96) 124),(R Z5970 u80 80),(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,⟨(R u79 Z2440 79),Z6875,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3470,Z7584,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3780,Z7838,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z5330 u42 42) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1773,Z6286,Z1773,Z1773⟩,⟨(R u53 Z2725 53),Z7143,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z268 78),Z4196,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1150,(R (R (R Z5532 u42 42) u103 103) u106 106),Z1150,Z1150⟩,⟨Z1971,Z6486,Z1971,Z1971⟩,⟨(R u57 Z2927 57),(R Z7302 u80 80),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z546,(R (R Z4558 u42 42) u106 106),Z546,Z546⟩,⟨Z1331,(R (R Z5753 u42 42) u106 106),Z1331,Z1331⟩,⟨Z2241,Z6734,Z2241,Z2241⟩,⟨(R Z3233 u64 64),(R Z7456 u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),(R (R Z5147 u103 103) u127 127),(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨Z1509,Z6022,Z1509,Z1509⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6939 u80 80),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3531,Z7649,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3828,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1056 117),(R (R Z5374 u42 42) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1827 4),(R Z6324 u80 80),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2748 117),(R Z7197 u80 80),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4258,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1177,(R Z5558 u127 127),Z1177,Z1177⟩,⟨(R u48 Z2032 48),Z6550,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u121 Z2945 121),Z7384,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4645 u127 127),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1373,(R (R (R (R Z5784 u42 42) u106 106) u120 120) u126 126),Z1373,Z1373⟩,⟨Z2318,(R Z6784 u80 80),Z2318,Z2318⟩,⟨Z3353,(R Z7477 u80 80),Z3353,Z3353⟩⟩,⟨⟨Z873,(R (R Z5188 u120 120) u126 126),Z873,Z873⟩,⟨Z1571,(R Z6110 u80 80),Z1571,Z1571⟩,⟨Z2600,Z7019,Z2600,Z2600⟩,⟨Z3581,Z7682,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3879,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1098,(R (R Z5417 u126 126) u127 127),Z1098,Z1098⟩,⟨(R u68 Z1863 68),Z6362,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2785 117),Z7235,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z396 1),Z4352,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u96 Z1213 96),(R (R Z5666 u42 42) u106 106),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u57 Z2100 57),Z6618,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7416 u80 80),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4719 u120 120) u127 127),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1415 u32 32),(R (R Z5834 u120 120) u127 127),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u48 Z2351 48),Z6826,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3412,Z7527,Z3412,Z3412⟩⟩,⟨⟨Z917,(R Z5234 u127 127),Z917,Z917⟩,⟨(R u96 Z1637 96),Z6164,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2635,(R Z7070 u80 80),Z2635,Z2635⟩,⟨Z3637,Z7738,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,Z7797,(R u65 Z22 65)⟩,⟨(R u4 Z973 4),(R Z5305 u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1735,Z6228,Z1735,Z1735⟩,⟨(R Z2690 u60 60),Z7113,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4150 u42 42) u106 106),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1129,Z5494,Z1129,Z1129⟩,⟨Z1949,Z6442,Z1949,Z1949⟩,⟨(R Z2881 u64 64),Z7281,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z493,(R Z4520 u103 103),Z493,Z493⟩,⟨Z1300,(R Z5719 u103 103),Z1300,Z1300⟩,⟨Z2222,Z6678,Z2222,Z2222⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7442 u80 80),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z742 79),Z5106,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1469,Z5982,Z1469,Z1469⟩,⟨(R u48 Z2458 48),Z6910,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3483,Z7594,Z3483,Z3483⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3792,Z7846,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1012 68),(R Z5339 u127 127),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1789,(R Z6300 u80 80),Z1789,Z1789⟩,⟨(R u53 Z2735 53),Z7161,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z281,(R Z4211 u103 103),Z281,Z281⟩,⟨Z1155,(R (R Z5538 u103 103) u120 120),Z1155,Z1155⟩,⟨Z1975,Z6510,Z1975,Z1975⟩,⟨(R u121 Z2933 121),Z7317,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4569 u42 42) u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1337,(R (R (R Z5760 u42 42) u106 106) u127 127),Z1337,Z1337⟩,⟨(R (R Z2266 u42 42) u60 60),(R Z6749 u80 80),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨Z3317,(R Z7461 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z5152 u42 42) u106 106),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z6046,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6943 u80 80),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3543,Z7657,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3833,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u117 Z1064 117),(R (R (R Z5381 u42 42) u106 106) u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1834 4),(R Z6330 u80 80),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2752 117),Z7204,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4291,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1181,(R Z5576 u127 127),Z1181,Z1181⟩,⟨(R u48 Z2045 48),Z6562,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u57 Z2955 57),Z7392,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z619,Z4676,Z619,Z619⟩,⟨Z1379,(R Z5794 u126 126),Z1379,Z1379⟩,⟨Z2322,(R Z6788 u80 80),Z2322,Z2322⟩,⟨Z3372,(R Z7483 u80 80),Z3372,Z3372⟩⟩,⟨⟨Z888,(R (R Z5198 u42 42) u106 106),Z888,Z888⟩,⟨(R (R Z1578 u15 15) u32 32),Z6124,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2606,Z7027,Z2606,Z2606⟩,⟨Z3586,Z7699,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3883,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1108,(R Z5443 u103 103),Z1108,Z1108⟩,⟨(R u53 Z1879 53),Z6374,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2806,Z7242,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4381 u42 42) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1231 u120 120),(R (R (R Z5671 u42 42) u106 106) u127 127),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u121 Z2125 121),Z6632,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3041 121),(R Z7421 u80 80),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u79 Z641 79),Z5059,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R (R Z1420 u32 32) u60 60),(R (R Z5858 u120 120) u126 126),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R (R (R Z2395 u106 106) u112 112) u126 126),Z6850,(R (R (R Z2395 u106 106) u112 112) u126 126),(R (R (R Z2395 u106 106) u112 112) u126 126)⟩,⟨Z3420,Z7549,Z3420,Z3420⟩⟩,⟨⟨Z941,(R Z5260 u103 103),Z941,Z941⟩,⟨(R u128 (R u96 Z1645 96) 128),Z6178,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2646,(R Z7074 u80 80),Z2646,Z2646⟩,⟨Z3645,Z7755,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3680,Z7764,(R u1 Z10 1)⟩,⟨Z952,(R (R Z5269 u42 42) u106 106),Z952,Z952⟩,⟨(R u1 Z1663 1),Z6194,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2660,(R Z7079 u80 80),Z2660,Z2660⟩⟩,⟨⟨(R u68 Z173 68),(R Z3959 u120 120),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1117,(R (R Z5462 u103 103) u126 126),Z1117,Z1117⟩,⟨(R u117 Z1914 117),Z6394,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2817 53),Z7254,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4407 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1268 121),(R Z5700 u126 126),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2198,Z6653,Z2198,Z2198⟩,⟨(R u124 Z3088 124),(R Z7427 u80 80),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u78 Z687 78),Z5073,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u96 Z1426 96),(R (R (R Z5871 u120 120) u126 126) u127 127),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u48 Z2406 48),Z6861,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3428,Z7562,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3758,Z7819,(R u65 Z28 65)⟩,⟨(R u4 Z984 4),Z5313,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1760 u106 106),Z6246,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u124 Z2701 124),Z7125,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨Z228,(R Z4175 u120 120),Z228,Z228⟩,⟨Z1135,(R (R Z5504 u120 120) u126 126),Z1135,Z1135⟩,⟨Z1962,Z6470,Z1962,Z1962⟩,⟨(R u57 Z2917 57),Z7290,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u79 Z525 79),(R (R Z4539 u103 103) u120 120),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1317,(R (R Z5731 u103 103) u127 127),Z1317,Z1317⟩,⟨Z2233,Z6694,Z2233,Z2233⟩,⟨Z3175,(R Z7448 u80 80),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z747 79),Z5129,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1496,Z6002,Z1496,Z1496⟩,⟨(R u48 Z2467 48),(R Z6932 u80 80),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3495,Z7627,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3801,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1023,(R Z5359 u120 120),Z1023,Z1023⟩,⟨(R Z1814 u103 103),(R Z6310 u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2740 117),Z7185,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u79 Z321 79),(R Z4239 u120 120),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1162,(R (R Z5545 u42 42) u106 106),Z1162,Z1162⟩,⟨Z1995,Z6524,Z1995,Z1995⟩,⟨(R u121 Z2938 121),Z7340,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4582 u42 42) u106 106) u126 126),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1346,(R (R (R Z5767 u42 42) u106 106) u127 127),Z1346,Z1346⟩,⟨Z2296,Z6773,Z2296,Z2296⟩,⟨Z3327,(R Z7468 u80 80),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z843 65),(R Z5163 u126 126),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 (R u78 Z1538 78) 96),Z6070,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨Z2573,Z6985,Z2573,Z2573⟩,⟨Z3550,Z7673,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3868,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1076,(R Z5395 u126 126),Z1076,Z1076⟩,⟨(R u68 Z1851 68),(R Z6338 u80 80),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2757 53),Z7220,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4312 u127 127),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1198,(R Z5654 u103 103),Z1198,Z1198⟩,⟨(R (R Z2078 u103 103) u112 112),Z6586,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u57 Z3010 57),(R Z7402 u80 80),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R Z4703 u126 126),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1389,(R Z5809 u126 126),Z1389,Z1389⟩,⟨Z2342,Z6811,Z2342,Z2342⟩,⟨Z3380,Z7502,Z3380,Z3380⟩⟩,⟨⟨Z903,Z5217,Z903,Z903⟩,⟨(R u96 (R u79 Z1585 79) 96),Z6146,(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨Z2611,Z7047,Z2611,Z2611⟩,⟨Z3606,Z7719,Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3686,Z7782,(R u1 Z14 1)⟩,⟨Z961,(R Z5283 u126 126),Z961,Z961⟩,⟨(R u65 Z1694 65),Z6212,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2665,Z7092,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z180 1),Z4126,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1122,(R (R Z5468 u42 42) u106 106),Z1122,Z1122⟩,⟨Z1935,Z6414,Z1935,Z1935⟩,⟨(R u53 Z2821 53),Z7269,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z4474 u42 42) u106 106),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u121 Z1276 121),(R (R (R Z5709 u42 42) u103 103) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2212,Z6660,Z2212,Z2212⟩,⟨(R u124 Z3094 124),(R Z7431 u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u78 Z697 78),Z5080,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u96 Z1431 96),Z5958,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2413,Z6871,Z2413,Z2413⟩,⟨Z3445,Z7576,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3775,Z7834,(R u65 Z32 65)⟩,⟨(R u4 Z990 4),(R Z5325 u126 126),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1764 u106 106),Z6272,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2721 53),Z7133,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z254 u14 14),Z4190,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1143,(R (R Z5522 u42 42) u106 106),Z1143,Z1143⟩,⟨Z1968,Z6480,Z1968,Z1968⟩,⟨(R u57 Z2921 57),(R Z7299 u80 80),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z535,(R (R Z4550 u103 103) u127 127),Z535,Z535⟩,⟨Z1325,(R (R (R Z5748 u103 103) u120 120) u126 126),Z1325,Z1325⟩,⟨Z2238,Z6719,Z2238,Z2238⟩,⟨(R Z3182 u64 64),(R Z7453 u80 80),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5138 u42 42) u103 103) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1500,Z6014,Z1500,Z1500⟩,⟨(R (R u48 Z2477 48) u64 64),(R Z6936 u80 80),(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,⟨Z3503,Z7641,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3823,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1041 53),(R (R Z5371 u103 103) u126 126),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1818,(R Z6318 u80 80),Z1818,Z1818⟩,⟨(R u117 Z2744 117),(R Z7191 u80 80),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4251 u127 127),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1172,(R (R (R Z5550 u42 42) u106 106) u127 127),Z1172,Z1172⟩,⟨Z2003,Z6542,Z2003,Z2003⟩,⟨(R u121 Z2942 121),Z7357,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4586 u42 42) u106 106) u127 127),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1367,(R (R (R Z5779 u42 42) u106 106) u120 120),Z1367,Z1367⟩,⟨Z2310,(R Z6781 u80 80),Z2310,Z2310⟩,⟨Z3341,(R Z7474 u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z854 65),(R Z5182 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1564,Z6082,Z1564,Z1564⟩,⟨Z2585,Z7003,Z2585,Z2585⟩,⟨Z3570,Z7678,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3876,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1090,(R Z5411 u127 127),Z1090,Z1090⟩,⟨(R u68 Z1859 68),Z6350,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2761 53),Z7231,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z387,(R (R Z4330 u42 42) u106 106),Z387,Z387⟩,⟨(R Z1208 u32 32),(R (R Z5662 u103 103) u127 127),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R Z2082 u112 112) u120 120),Z6606,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u57 Z3014 57),(R Z7409 u80 80),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4708 u127 127),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1393,Z5823,Z1393,Z1393⟩,⟨Z2347,Z6823,Z2347,Z2347⟩,⟨Z3386,Z7518,Z3386,Z3386⟩⟩,⟨⟨Z914,(R (R Z5225 u42 42) u106 106),Z914,Z914⟩,⟨(R u79 Z1596 79),Z6158,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨Z2621,Z7062,Z2621,Z2621⟩,⟨Z3621,Z7727,Z3621,Z3621⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3726,Z7788,(R u1 Z18 1)⟩,⟨Z968,(R Z5301 u126 126),Z968,Z968⟩,⟨Z1712,Z6222,Z1712,Z1712⟩,⟨Z2673,Z7109,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z202 65),Z4135,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1126,Z5476,Z1126,Z1126⟩,⟨Z1945,Z6430,Z1945,Z1945⟩,⟨Z2872,Z7276,Z2872,Z2872⟩⟩,⟨⟨(R u78 Z472 78),(R Z4510 u127 127),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1282,(R (R (R (R Z5715 u42 42) u103 103) u106 106) u126 126),Z1282,Z1282⟩,⟨Z2219,Z6666,Z2219,Z2219⟩,⟨(R u124 Z3098 124),(R Z7439 u80 80),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R Z5100 u126 126),(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨Z1447,(R Z5972 u80 80),Z1447,Z1447⟩,⟨(R (R (R Z2448 u103 103) u112 112) u127 127),Z6878,(R (R (R Z2448 u103 103) u112 112) u127 127),(R (R (R Z2448 u103 103) u112 112) u127 127)⟩,⟨Z3471,Z7586,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3786,Z7840,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1006 68),Z5331,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1782,(R Z6294 u80 80),Z1782,Z1782⟩,⟨(R u53 Z2728 53),Z7146,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u78 Z269 78),Z4198,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1151,(R Z5533 u103 103),Z1151,Z1151⟩,⟨Z1972,Z6494,Z1972,Z1972⟩,⟨(R u57 Z2929 57),(R Z7303 u80 80),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4560 u42 42) u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1334,(R (R Z5755 u42 42) u106 106),Z1334,Z1334⟩,⟨Z2242,Z6736,Z2242,Z2242⟩,⟨(R Z3234 u64 64),(R Z7457 u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R u79 Z755 79) u80 80),(R (R Z5148 u42 42) u106 106),(R (R u79 Z755 79) u80 80),(R (R u79 Z755 79) u80 80)⟩,⟨Z1518,Z6034,Z1518,Z1518⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6940 u80 80),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3534,Z7650,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3829,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R u117 Z1058 117),(R (R Z5376 u42 42) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1828 4),(R Z6325 u80 80),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2749 117),(R Z7198 u80 80),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4274 u42 42) u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1178,(R Z5564 u126 126),Z1178,Z1178⟩,⟨Z2033,Z6554,Z2033,Z2033⟩,⟨Z2946,Z7386,Z2946,Z2946⟩⟩,⟨⟨(R Z595 u80 80),(R Z4647 u127 127),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1375,(R (R (R (R Z5785 u42 42) u106 106) u120 120) u127 127),Z1375,Z1375⟩,⟨Z2319,(R Z6785 u80 80),Z2319,Z2319⟩,⟨Z3355,(R Z7479 u80 80),Z3355,Z3355⟩⟩,⟨⟨Z882,(R (R Z5189 u120 120) u127 127),Z882,Z882⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z6112 u80 80),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2601,Z7022,Z2601,Z2601⟩,⟨Z3582,Z7685,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3880,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1099,(R (R Z5421 u42 42) u106 106),Z1099,Z1099⟩,⟨(R u68 Z1864 68),Z6365,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2786 117),Z7236,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4355 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1216 96),(R (R Z5667 u42 42) u106 106),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u57 Z2102 57),Z6620,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z7418 u80 80),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4720 u120 120) u127 127),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R (R Z1417 u32 32) u60 60),(R (R Z5837 u126 126) u127 127),(R (R Z1417 u32 32) u60 60),(R (R Z1417 u32 32) u60 60)⟩,⟨Z2356,Z6835,Z2356,Z2356⟩,⟨Z3413,Z7533,Z3413,Z3413⟩⟩,⟨⟨Z935,(R Z5247 u103 103),Z935,Z935⟩,⟨(R u128 (R u96 Z1639 96) 128),Z6170,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2636,(R Z7071 u80 80),Z2636,Z2636⟩,⟨Z3639,Z7750,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,Z7801,(R u65 Z23 65)⟩,⟨(R u4 Z976 4),(R Z5306 u127 127),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1736 u42 42),(R Z6234 u80 80),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2691 u60 60),Z7114,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4152 u42 42) u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1130,(R Z5495 u120 120),Z1130,Z1130⟩,⟨Z1951,Z6450,Z1951,Z1951⟩,⟨(R Z2883 u64 64),Z7283,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4521 u103 103),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1302,(R (R Z5721 u103 103) u120 120),Z1302,Z1302⟩,⟨Z2223,Z6680,Z2223,Z2223⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7444 u80 80),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z743 79),Z5107,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1472,Z5986,Z1472,Z1472⟩,⟨(R u48 Z2459 48),Z6911,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3488,Z7599,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3793,Z7849,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1013 68),(R Z5352 u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1790,(R Z6302 u80 80),Z1790,Z1790⟩,⟨(R u53 Z2736 53),Z7164,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4214 u42 42) u106 106),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1156,(R (R Z5540 u103 103) u126 126),Z1156,Z1156⟩,⟨Z1976,Z6512,Z1976,Z1976⟩,⟨(R u121 Z2934 121),Z7322,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4570 u42 42) u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1338,(R (R Z5762 u42 42) u106 106),Z1338,Z1338⟩,⟨(R u124 Z2276 124),Z6757,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3319,(R Z7462 u80 80),Z3319,Z3319⟩⟩,⟨⟨Z811,(R (R (R Z5153 u42 42) u106 106) u120 120),Z811,Z811⟩,⟨Z1531,Z6050,Z1531,Z1531⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6944 u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3545,Z7667,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3837,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u117 Z1065 117),Z5382,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1836 4),(R Z6332 u80 80),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2753,Z7209,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z353 4),Z4295,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1182,(R (R Z5582 u120 120) u126 126),Z1182,Z1182⟩,⟨Z2046,Z6570,Z2046,Z2046⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7393,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4679 u120 120),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1384,(R Z5795 u127 127),Z1384,Z1384⟩,⟨Z2323,(R Z6789 u80 80),Z2323,Z2323⟩,⟨Z3373,(R Z7484 u80 80),Z3373,Z3373⟩⟩,⟨⟨Z895,Z5200,Z895,Z895⟩,⟨(R u96 Z1580 96),Z6126,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2607,Z7031,Z2607,Z2607⟩,⟨Z3589,Z7701,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3884,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1113,(R (R Z5444 u42 42) u106 106),Z1113,Z1113⟩,⟨(R u53 Z1885 53),Z6378,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2807 53),Z7244,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4382 u42 42) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1235,(R Z5676 u120 120),Z1235,Z1235⟩,⟨(R u121 Z2126 121),Z6634,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z7423 u80 80),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z5063 u42 42) u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 Z1421 96),(R (R Z5859 u120 120) u127 127),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2401,Z6852,Z2401,Z2401⟩,⟨Z3422,Z7553,Z3422,Z3422⟩⟩,⟨⟨Z942,(R (R Z5264 u103 103) u120 120),Z942,Z942⟩,⟨(R u128 (R u96 Z1647 96) 128),Z6182,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2647,(R Z7075 u80 80),Z2647,Z2647⟩,⟨Z3649,Z7756,Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28393 ok28393)
