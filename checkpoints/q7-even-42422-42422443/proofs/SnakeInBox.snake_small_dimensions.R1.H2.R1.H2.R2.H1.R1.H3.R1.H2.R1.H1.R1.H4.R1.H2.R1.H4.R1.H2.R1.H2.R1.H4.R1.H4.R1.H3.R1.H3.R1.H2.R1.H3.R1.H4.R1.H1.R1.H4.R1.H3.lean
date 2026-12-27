import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
private def s31989 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3375473) (lf 90170691190816) (lf 286725)) (node (lf 1384489) (lf 1117019160351539302) (lf 1384489) (lf 1384489)) (node (lf 8117504253868195217548) (lf 9372062994310682837068) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584211023) (lf 7674485122781442850828) (lf 7584211023) (lf 7584211023))) (node (node (lf 1384593) (lf 139646432804871) (lf 127554355527716) (lf 1384593)) (node (lf 62125695688749) (lf 136347495546924) (lf 62125695688749) (lf 62125695688749)) (node (lf 16577716423) (lf 1144039658134405220) (lf 16577716423) (lf 16577716423)) (node (lf 2040053) (lf 5682272792713718054926) (lf 2040053) (lf 2040053))) (node (node (lf 5570207763) (lf 139646903238708) (lf 999913479639531588) (lf 5570207763)) (node (lf 16711622839) (lf 8855446057362144362542) (lf 16711622839) (lf 16711622839)) (node (lf 53332555800609) (lf 1022407285433204758) (lf 53332555800609) (lf 53332555800609)) (node (lf 3227913) (lf 7674539170375017906196) (lf 3227913) (lf 3227913))) (node (node (lf 14832279693) (lf 126452763508814) (lf 14832279693) (lf 14832279693)) (node (lf 12027736542807803314182) (lf 139646433460276) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66528037642341) (lf 15235072038) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473723) (lf 104463671476246) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1335431) (lf 3375485) (lf 7231979448788838760480) (lf 1335431)) (node (lf 12416524453) (lf 136347764326407) (lf 12416524453) (lf 12416524453)) (node (lf 53331750412361) (lf 126452159529038) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722499121) (lf 6051252709085342334988) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 13624254603) (lf 1026916381612605486) (lf 8117396151526836600880) (lf 13624254603)) (node (lf 434227) (lf 1080989262411497516) (lf 434227) (lf 434227)) (node (lf 1777817) (lf 1022407284762116108) (lf 1777817) (lf 1777817)) (node (lf 16577781943) (lf 84671925010446) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256632912558071889926) (lf 1080963975053443126) (lf 999920077514702928) (lf 10256632912558071889926)) (node (lf 516143) (lf 1116988373421981742) (lf 516143) (lf 516143)) (node (lf 1013431976446263456) (lf 1022413882771505178) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3227925) (lf 101165002326036) (lf 3227925) (lf 3227925))) (node (node (lf 1288063580033433614) (lf 1008926172358901850) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 13490512069) (lf 981884782647132214) (lf 13490512069) (lf 13490512069)) (node (lf 136905372803241) (lf 1022431476971077688) (lf 136905372803241) (lf 136905372803241)) (node (lf 3457357) (lf 6789122479731647971354) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1351813) (lf 136348368306183) (lf 999920074293477408) (lf 1351813)) (node (lf 11068532859376786292772) (lf 1116988373152940076) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 132505178579145) (lf 9150612001129799385178) (lf 132505178579145) (lf 132505178579145)) (node (lf 1085498367650955440) (lf 8117360102938608271372) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5301739535) (lf 100064484048948) (lf 8560280138883256778800) (lf 5301739535)) (node (lf 93696104703966975552176150) (lf 1008901980485484590) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1558296054712647706) (lf 1022405085873045518) (lf 1558296054712647706) (lf 1558296054712647706)) (node (lf 1121531563521802424) (lf 90169483231246) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10805780631) (lf 1008918475643289676) (lf 10805780631) (lf 10805780631)) (node (lf 12819308705) (lf 112158508154932) (lf 12819308705) (lf 12819308705)) (node (lf 130307766132933) (lf 1022424878290599968) (lf 130307766132933) (lf 130307766132933)) (node (lf 3162407) (lf 7010456384819777716246) (lf 3162407) (lf 3162407))) (node (node (lf 11476967587) (lf 1026943867054456837) (lf 11476967587) (lf 11476967587)) (node (lf 13758980291) (lf 1080963974449463350) (lf 13758980291) (lf 13758980291)) (node (lf 1941731) (lf 15235317828) (lf 1941731) (lf 1941731)) (node (lf 3277145) (lf 7674674281662374150170) (lf 3277145) (lf 3277145)))) (node (node (node (lf 335877) (lf 123154362794028) (lf 104464611000356) (lf 335877)) (node (lf 97318524477583) (lf 981884780365135916) (lf 97318524477583) (lf 97318524477583)) (node (lf 16443449541) (lf 8855473106447699329120) (lf 16443449541) (lf 16443449541)) (node (lf 2007219) (lf 999913475881435148) (lf 2007219) (lf 2007219))) (node (node (lf 3288604689) (lf 125351036878853) (lf 14899675192) (lf 3288604689)) (node (lf 9076653869361651925158) (lf 8265060175009817395246) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709890977997) (lf 1022401787740766228) (lf 123709890977997) (lf 123709890977997)) (node (lf 210015244632126) (lf 107761669537806) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 10805797005) (lf 112158508154887) (lf 10805797005) (lf 10805797005)) (node (lf 11953832472922519257092) (lf 1117015860944044084) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131407277777095) (lf 1022431475628900388) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391797) (lf 87970996813846) (lf 3391797) (lf 3391797))) (node (node (lf 56628540203047) (lf 1035953267681312868) (lf 56628540203047) (lf 56628540203047)) (node (lf 59929625468941) (lf 8486511192379956658252) (lf 59929625468941) (lf 59929625468941)) (node (lf 8389533805) (lf 16846028880) (lf 8389533805) (lf 8389533805)) (node (lf 3424613) (lf 999913476820959258) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 286727) (lf 3482023) (lf 7674638256163890004000) (lf 286727)) (node (lf 7046766631) (lf 1144040758115811430) (lf 7046766631) (lf 7046766631)) (node (lf 8707854109071898083468) (lf 1117012562409111630) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449927727) (lf 7674512144379207122956) (lf 7449927727) (lf 7449927727))) (node (node (lf 1646761) (lf 819750793317302279) (lf 7010591501604692099110) (lf 1646761)) (node (lf 11216124826914795126824) (lf 1026940568519524396) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 135254830153926) (lf 1117019159747559526) (lf 135254830153926) (lf 135254830153926)) (node (lf 8121147447) (lf 7231799294908138962958) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 100064484245558) (lf 999920076709396548) (lf 12013707411)) (node (lf 16711622809) (lf 8486529190285791756334) (lf 16711622809) (lf 16711622809)) (node (lf 1585320401323098144) (lf 1022425977131155478) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3178765) (lf 6789122476433113088020) (lf 3178765) (lf 3178765))) (node (node (lf 2214813719) (lf 136347495546885) (lf 2214813719) (lf 2214813719)) (node (lf 1035937878814244998) (lf 918834387863830582) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132506789404901) (lf 936845486160740400) (lf 132506789404901) (lf 132506789404901)) (node (lf 3547567) (lf 999907978994302998) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597579) (lf 3473789) (lf 8560145022098342395936) (lf 1597579)) (node (lf 15637881001) (lf 1144050653854679160) (lf 15637881001) (lf 15637881001)) (node (lf 62127843434513) (lf 1144046255204073550) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577312605488510795824) (lf 8117288045344570212364) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11476885643) (lf 1080959577141149742) (lf 999903582692556848) (lf 11476885643)) (node (lf 100067571941522) (lf 1080990361923141676) (lf 100067571941522) (lf 100067571941522)) (node (lf 16711885001) (lf 1022421578413490188) (lf 16711885001) (lf 16711885001)) (node (lf 66527500640313) (lf 7010483402019495477262) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1253401) (lf 100063880069125) (lf 999920078051573848) (lf 1253401)) (node (lf 69823216672815) (lf 100060793061428) (lf 69823216672815) (lf 69823216672815)) (node (lf 843875) (lf 1022431474957811738) (lf 843875) (lf 843875)) (node (lf 3162391) (lf 8117459186528457113620) (lf 3162391) (lf 3162391))) (node (node (lf 1297089471455625232) (lf 1080983766262743130) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14027399365) (lf 9150593966940080570422) (lf 14027399365) (lf 14027399365)) (node (lf 9150634525732254580904) (lf 15235219512) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3440975) (lf 7969714100451206758426) (lf 3440975) (lf 3440975)))) (node (node (node (lf 188423) (lf 95666437472300) (lf 127554087092256) (lf 188423)) (node (lf 26941189349415) (lf 112155286732844) (lf 26941189349415) (lf 26941189349415)) (node (lf 132506252353737) (lf 1035947769384976474) (lf 132506252353737) (lf 132506252353737)) (node (lf 958547) (lf 8560117989505461846028) (lf 958547) (lf 958547))) (node (node (lf 79174434898054) (lf 112155286732807) (lf 999903583229427768) (lf 79174434898054)) (node (lf 105015777091751) (lf 1144009971319865390) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610379350171) (lf 1022418280012775438) (lf 122610379350171) (lf 122610379350171)) (node (lf 2089211) (lf 91268994875406) (lf 2089211) (lf 2089211))) (node (node (lf 12416393365) (lf 1026932871938015239) (lf 12416393365) (lf 12416393365)) (node (lf 1450145) (lf 126450682937396) (lf 1450145) (lf 1450145)) (node (lf 130307497435301) (lf 124809469231136) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375405) (lf 8117261029244364079126) (lf 3375405) (lf 3375405))) (node (node (lf 8338730055520019054755) (lf 1035951068658057312) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698504331) (lf 1144014369366966326) (lf 14698504331) (lf 14698504331)) (node (lf 1958115) (lf 1022438074980466758) (lf 1958115) (lf 1958115)) (node (lf 3440987) (lf 7231979445490303877146) (lf 3440987) (lf 3440987)))) (node (node (node (lf 598057) (lf 126452763508780) (lf 8117459195324550135844) (lf 598057)) (node (lf 105015105904783) (lf 1116992771199516716) (lf 105015105904783) (lf 105015105904783)) (node (lf 16443482261) (lf 9150666047623862812768) (lf 16443482261) (lf 16443482261)) (node (lf 2056419) (lf 8560262104693537964044) (lf 2056419) (lf 2056419))) (node (node (lf 10805715087) (lf 126452763508788) (lf 999907981678657598) (lf 10805715087)) (node (lf 9076653868811560468630) (lf 1008901980485697582) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853197) (lf 1022413882368851988) (lf 14832853197) (lf 14832853197)) (node (lf 1148555360443678910) (lf 999913476015652878) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1269909) (lf 1144026463994478599) (lf 1269909) (lf 1269909)) (node (lf 13758931139) (lf 1080989262411497524) (lf 13758931139) (lf 13758931139)) (node (lf 135805189808295) (lf 16845668388) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359031) (lf 7305658333195195957270) (lf 3359031) (lf 3359031))) (node (node (lf 88859811120685952419553286) (lf 1080989263955099748) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 100344827939109294114947084) (lf 9371954907919625748556) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315693645) (lf 1044959922616074328) (lf 7315693645) (lf 7315693645)) (node (lf 3359079) (lf 999920073890824218) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 548883) (lf 3252619) (lf 8560081971703559094304) (lf 548883)) (node (lf 3825606697) (lf 131949717749767) (lf 3825606697) (lf 3825606697)) (node (lf 100949364581849158054887438) (lf 1080987063388209230) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16175194343) (lf 7010438364923710062604) (lf 16175194343) (lf 16175194343))) (node (node (lf 1812045835) (lf 95666437734446) (lf 104464745218086) (lf 1812045835)) (node (lf 11879702673) (lf 1144034160575987756) (lf 11879702673) (lf 11879702673)) (node (lf 135254830006422) (lf 9372063014101892137072) (lf 135254830006422) (lf 135254830006422)) (node (lf 17114800375) (lf 999881590177972238) (lf 17114800375) (lf 17114800375))) (node (node (lf 801725406134829203) (lf 981884783385329718) (lf 114362497499206) (lf 801725406134829203)) (node (lf 172627486720026) (lf 9371972905825460846638) (lf 172627486720026) (lf 172627486720026)) (node (lf 123710025179345) (lf 124809469149206) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293453) (lf 999887088138846228) (lf 3293453) (lf 3293453))) (node (node (lf 4228128791) (lf 8926494798) (lf 4228128791) (lf 4228128791)) (node (lf 5973286983) (lf 1026920777310126134) (lf 5973286983) (lf 5973286983)) (node (lf 132506789404841) (lf 124809469362224) (lf 132506789404841) (lf 132506789404841)) (node (lf 3342661) (lf 999917874599100438) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 7969885240535582031904) (lf 7158066364012550996100)) (node (lf 368683) (lf 139647037456508) (lf 368683) (lf 368683)) (node (lf 62128917192777) (lf 8412724223781565628506) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057856721) (lf 7231862344203410636812) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 9887652990688889487364) (lf 95665833492485) (lf 107763951239216) (lf 9887652990688889487364)) (node (lf 11363716797751741530132) (lf 1117024657037197356) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 15101272217) (lf 1022438071088152588) (lf 15101272217) (lf 15101272217)) (node (lf 13872496543862660726840) (lf 999887087736193038) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 5972893719) (lf 1144014369366392837) (lf 14899970140) (lf 5972893719)) (node (lf 17114325175) (lf 1080963973643681844) (lf 17114325175) (lf 17114325175)) (node (lf 1859779) (lf 1044959918455324698) (lf 1859779) (lf 1859779)) (node (lf 3178785) (lf 999913476418306068) (lf 3178785) (lf 3178785))) (node (node (lf 15100813457) (lf 1117012562409111559) (lf 15100813457) (lf 15100813457)) (node (lf 15638077641) (lf 8855464076158700388406) (lf 15638077641) (lf 15638077641)) (node (lf 893003) (lf 1022431477373730878) (lf 893003) (lf 893003)) (node (lf 3178833) (lf 87971265249306) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1237127) (lf 112159112134700) (lf 8117360116132747804708) (lf 1237127)) (node (lf 26941189316623) (lf 125351036878892) (lf 26941189316623) (lf 26941189316623)) (node (lf 1080978823225868432) (lf 9372026973210245202010) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 974899) (lf 104463000387596) (lf 974899) (lf 974899))) (node (node (lf 1187857) (lf 9060335668) (lf 108863999754296) (lf 1187857)) (node (lf 135802102669463) (lf 8412535048407959912494) (lf 135802102669463) (lf 135802102669463)) (node (lf 1126020867820175514) (lf 1022431474152505358) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 208915598835820) (lf 96766553096206) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 14564139161) (lf 1080976069681348684) (lf 14564139161) (lf 14564139161)) (node (lf 5570601027) (lf 139646433083444) (lf 5570601027) (lf 5570601027)) (node (lf 9003056068993060733092) (lf 1022408385884373028) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3408175) (lf 7010483406417541988374) (lf 3408175) (lf 3408175))) (node (node (lf 88255274378863047984037892) (lf 123153624596485) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535388921869) (lf 112158508171340) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859787) (lf 15235334214) (lf 1859787) (lf 1859787)) (node (lf 3318163) (lf 104463939911706) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1253511) (lf 136347495268357) (lf 114360215797796) (lf 1253511)) (node (lf 7010555477762724118670) (lf 1008918473160097836) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 134155184308372) (lf 9372063005305799114848) (lf 134155184308372) (lf 134155184308372)) (node (lf 2007157) (lf 14899314700) (lf 2007157) (lf 2007157))) (node (node (lf 14026940557) (lf 136347495333893) (lf 114361960628286) (lf 14026940557)) (node (lf 66524279136309) (lf 95665833754670) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810637) (lf 936830092997951508) (lf 1810637) (lf 1810637)) (node (lf 3195139) (lf 120955809267726) (lf 3195139) (lf 3195139))) (node (node (lf 1810587) (lf 119852807864327) (lf 1810587) (lf 1810587)) (node (lf 125907840344261) (lf 1117019159478976564) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076843046387410583718) (lf 1130507971215212582) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3522871) (lf 96767089967126) (lf 3522871) (lf 3522871))) (node (node (lf 127005338427555) (lf 1117018060974129252) (lf 127005338427555) (lf 127005338427555)) (node (lf 121510062301387) (lf 1026932873548824652) (lf 121510062301387) (lf 121510062301387)) (node (lf 7315497005) (lf 15235514460) (lf 7315497005) (lf 7315497005)) (node (lf 3260777) (lf 14899429402) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 7969822190140798730272) (lf 1335429)) (node (lf 11879653543) (lf 1144046255204073479) (lf 11879653543) (lf 11879653543)) (node (lf 1712209) (lf 1117018059967332430) (lf 1712209) (lf 1712209)) (node (lf 16040911023) (lf 7010456379322219577356) (lf 16040911023) (lf 16040911023))) (node (node (lf 5033385995) (lf 1008901980485435399) (lf 120957419880486) (lf 5033385995)) (node (lf 16174686353) (lf 1117015860944044076) (lf 16174686353) (lf 16174686353)) (node (lf 12691900407449987383320) (lf 1022398488668962828) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 17114783975) (lf 6493947546356924235790) (lf 17114783975) (lf 17114783975))) (node (node (lf 1243022086067363844) (lf 1026920779524898870) (lf 14899789894) (lf 1243022086067363844)) (node (lf 1564735) (lf 9371981913024715604014) (lf 1564735) (lf 1564735)) (node (lf 1013431976714764496) (lf 16845553686) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3244303) (lf 90169885884436) (lf 3244303) (lf 3244303))) (node (node (lf 4228079631) (lf 139646433083399) (lf 4228079631) (lf 4228079631)) (node (lf 7047028805) (lf 8265123229802647207990) (lf 7047028805) (lf 7047028805)) (node (lf 132506789388489) (lf 16845766704) (lf 132506789388489) (lf 132506789388489)) (node (lf 3260743) (lf 1044957169407819798) (lf 3260743) (lf 3260743)))) (node (node (node (lf 303109) (lf 3506559) (lf 114359947362336) (lf 303109)) (node (lf 11745452171) (lf 981880382318559276) (lf 11745452171) (lf 11745452171)) (node (lf 101553901350691461298487312) (lf 1008926171620704346) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1085498367919587536) (lf 90169349013516) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 13758472331) (lf 1144009971790233646) (lf 114361021104176) (lf 13758472331)) (node (lf 34638441930791) (lf 1144050653250650156) (lf 34638441930791) (lf 34638441930791)) (node (lf 1794139) (lf 16845471756) (lf 1794139) (lf 1794139)) (node (lf 136905641238713) (lf 7305649321597894688782) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3825475609) (lf 112159112151116) (lf 3825475609) (lf 3825475609)) (node (lf 1564857) (lf 112155421147188) (lf 1564857) (lf 1564857)) (node (lf 107598678076773038304280644) (lf 1022408385615937568) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293473) (lf 14899380244) (lf 3293473) (lf 3293473))) (node (node (lf 1335331) (lf 1144034160575987717) (lf 1335331) (lf 1335331)) (node (lf 5302231115) (lf 8855473083357955145782) (lf 5302231115) (lf 5302231115)) (node (lf 811051) (lf 15235268670) (lf 811051) (lf 811051)) (node (lf 3342673) (lf 91269800181786) (lf 3342673) (lf 3342673)))) (node (node (node (lf 204807) (lf 119855693643820) (lf 8117396144929766834212) (lf 204807)) (node (lf 91277957943850287122169870) (lf 8321925164) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6107586579) (lf 8486529217773582450784) (lf 6107586579) (lf 6107586579)) (node (lf 13651122103079349665842) (lf 107761535320076) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 5435957263) (lf 119855827861556) (lf 999917876880801848) (lf 5435957263)) (node (lf 105015642742935) (lf 819750798014988334) (lf 105015642742935) (lf 105015642742935)) (node (lf 68725987057755) (lf 1044959917650018318) (lf 68725987057755) (lf 68725987057755)) (node (lf 2089087) (lf 101164599672846) (lf 2089087) (lf 2089087))) (node (node (lf 14698111123) (lf 1117004866700378188) (lf 14698111123) (lf 14698111123)) (node (lf 13624729795) (lf 119855089664052) (lf 13624729795) (lf 13624729795)) (node (lf 65427854647335) (lf 1130507971080994852) (lf 65427854647335) (lf 65427854647335)) (node (lf 3244337) (lf 7969714098252183502870) (lf 3244337) (lf 3244337))) (node (node (lf 1026913085091496068) (lf 1144037459580928096) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 44535388872717) (lf 9150566957436944203852) (lf 44535388872717) (lf 44535388872717)) (node (lf 1663147) (lf 124809469624400) (lf 1663147) (lf 1663147)) (node (lf 3490145) (lf 8117459189826991996954) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1253509) (lf 8926494764) (lf 999920074561912868) (lf 1253509)) (node (lf 8781505959783715618958) (lf 1144026463994478636) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16577716441) (lf 1080989263216902244) (lf 16577716441) (lf 16577716441)) (node (lf 8389566565) (lf 7674512145478718750734) (lf 8389566565) (lf 8389566565))) (node (node (lf 7674638256168252850316) (lf 8926494772) (lf 1044957172092174398) (lf 7674638256168252850316)) (node (lf 11511308765289750265880) (lf 981880384600621102) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 17114587355) (lf 15234924564) (lf 17114587355) (lf 17114587355)) (node (lf 3547567) (lf 6789077440436839301140) (lf 3547567) (lf 3547567))) (node (node (lf 1319053) (lf 123151745400839) (lf 1319053) (lf 1319053)) (node (lf 1630279) (lf 131949717749812) (lf 1630279) (lf 1630279)) (node (lf 66527500755045) (lf 1022435873809694758) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309881) (lf 7674701301061115166742) (lf 3309881) (lf 3309881))) (node (node (lf 8486285992611741450374) (lf 1144039658134208517) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 130306960662733) (lf 9150666036628746534988) (lf 130306960662733) (lf 130306960662733)) (node (lf 131957302001868) (lf 2056414) (lf 131957302001868) (lf 131957302001868)) (node (lf 3457387) (lf 7305649331493499338784) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 548869) (lf 3408241) (lf 6789149504627947126816) (lf 548869)) (node (lf 2751782949) (lf 126452159528965) (lf 2751782949) (lf 2751782949)) (node (lf 8707800064226900869260) (lf 1144026463994871884) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584210991) (lf 78074720927756) (lf 7584210991) (lf 7584210991))) (node (node (lf 1646737) (lf 139647037456428) (lf 6789194543922755797030) (lf 1646737)) (node (lf 62125695672361) (lf 8322138156) (lf 62125695672361) (lf 62125695672361)) (node (lf 14966907031) (lf 9150666050922397696102) (lf 14966907031) (lf 14966907031)) (node (lf 2007269) (lf 5903633721598635327502) (lf 2007269) (lf 2007269))) (node (node (lf 1812127763) (lf 139646432870407) (lf 8560226106682844512324) (lf 1812127763)) (node (lf 136901614297257) (lf 9150593962542034059310) (lf 136901614297257) (lf 136901614297257)) (node (lf 53332555735073) (lf 1022408384944848918) (lf 53332555735073) (lf 53332555735073)) (node (lf 3260681) (lf 84672327663636) (lf 3260681) (lf 3260681))) (node (node (lf 1810581) (lf 126452897726542) (lf 1810581) (lf 1810581)) (node (lf 12027736546106405347334) (lf 8043699250522946633782) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 66527500738601) (lf 16845684774) (lf 66527500738601) (lf 66527500738601)) (node (lf 3506491) (lf 999906879482658838) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597575) (lf 3391869) (lf 7674701306558673305632) (lf 1597575)) (node (lf 15637749925) (lf 136348502556792) (lf 15637749925) (lf 15637749925)) (node (lf 62127843434569) (lf 1144040757645852750) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129454063665) (lf 6493974566855176880140) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10403045515) (lf 1035923580733145134) (lf 8560118009296671146032) (lf 10403045515)) (node (lf 450611) (lf 1117018059967332396) (lf 450611) (lf 450611)) (node (lf 15101272265) (lf 1022408384273760268) (lf 15101272265) (lf 15101272265)) (node (lf 2023607) (lf 6051252710184853962766) (lf 2023607) (lf 2023607))) (node (node (lf 12282175639) (lf 1080963973643681799) (lf 120960238452816) (lf 12282175639)) (node (lf 8523341871) (lf 9372062977818008420398) (lf 8523341871) (lf 8523341871)) (node (lf 1013430876934635680) (lf 1022418280818081818) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3277077) (lf 999903580813508628) (lf 3277077) (lf 3277077))) (node (node (lf 1318945) (lf 1026940570734198874) (lf 1318945) (lf 1318945)) (node (lf 14027399367) (lf 9371927874227233570870) (lf 14027399367) (lf 14027399367)) (node (lf 9150666052579048063176) (lf 1022435875017654328) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3490125) (lf 7010483408616565243930) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1613957) (lf 9060712453) (lf 8560280130087163756576) (lf 1613957)) (node (lf 90673421184014633310388236) (lf 95665833492524) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 132506252353741) (lf 1026940570130219098) (lf 132506252353741) (lf 132506252353741)) (node (lf 1085497268139327664) (lf 96766418878476) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 5301985295) (lf 100064618266676) (lf 120958090969136) (lf 5301985295)) (node (lf 93696104730988573316399126) (lf 1026916379263402030) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1558296054712582170) (lf 1022407284896333838) (lf 1558296054712582170) (lf 1558296054712582170)) (node (lf 9187586568371679461560) (lf 7674593210272011567118) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12416393367) (lf 1008918473160097799) (lf 12416393367) (lf 12416393367)) (node (lf 12819243169) (lf 1144026463994478644) (lf 12819243169) (lf 12819243169)) (node (lf 130307766132901) (lf 1022425977802244128) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227943) (lf 7231817313704694988822) (lf 3227943) (lf 3227943))) (node (node (lf 12013838499) (lf 1026943869269082208) (lf 12013838499) (lf 12013838499)) (node (lf 14698520779) (lf 9372026953419035902006) (lf 14698520779) (lf 14698520779)) (node (lf 2056429) (lf 16845930564) (lf 2056429) (lf 2056429)) (node (lf 3293529) (lf 999900282681229338) (lf 3293529) (lf 3293529)))) (node (node (node (lf 335889) (lf 125353251864620) (lf 7674728330355460833316) (lf 335889)) (node (lf 105015240155279) (lf 1008906378532012076) (lf 105015240155279) (lf 105015240155279)) (node (lf 14564237461) (lf 9150621011627589025888) (lf 14564237461) (lf 14564237461)) (node (lf 2056439) (lf 8560226075896518934540) (lf 2056439) (lf 2056439))) (node (node (lf 5436088337) (lf 125353251864628) (lf 127555697705016) (lf 5436088337)) (node (lf 9076653869361651925142) (lf 918829989817319470) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305051) (lf 1022405086275698708) (lf 15101305051) (lf 15101305051)) (node (lf 1720444884563640382) (lf 8117459183229922230286) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1319067) (lf 112159246745676) (lf 1319067) (lf 1319067)) (node (lf 97926681079912863791333380) (lf 123153624596532) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407277777063) (lf 1022435873675477028) (lf 131407277777063) (lf 131407277777063)) (node (lf 3424565) (lf 999889287296352278) (lf 3424565) (lf 3424565))) (node (node (lf 88858040197222780681601030) (lf 1080989262411497477) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100344827939109294114947140) (lf 8855446073854818779212) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584194637) (lf 1022438076188426328) (lf 7584194637) (lf 7584194637)) (node (lf 3457381) (lf 114359544709146) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548871) (lf 3359091) (lf 7969786161343779700768) (lf 548871)) (node (lf 3288670245) (lf 1144040758250029158) (lf 3288670245) (lf 3288670245)) (node (lf 44535523106831) (lf 119855089664078) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735119) (lf 81373255860236) (lf 8523735119) (lf 8523735119))) (node (node (lf 7379454317793767374980) (lf 819750798753185838) (lf 999900283486535718) (lf 7379454317793767374980)) (node (lf 11216124826914795094032) (lf 1080983764853276716) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122060287819926) (lf 9372063008604333998182) (lf 122060287819926) (lf 122060287819926)) (node (lf 8523800679) (lf 7305586271203111387150) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403111059) (lf 100064618463286) (lf 120959433146436) (lf 10403111059)) (node (lf 1116994424628641944) (lf 8855464071760653877294) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1585320401323032608) (lf 1022431474689376278) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3195149) (lf 7305631310497920057364) (lf 3195149) (lf 3195149))) (node (node (lf 2214813711) (lf 136348368306254) (lf 2214813711) (lf 2214813711)) (node (lf 1646665) (lf 9371864823832450269238) (lf 1646665) (lf 1646665)) (node (lf 136904835916005) (lf 1022431476434206768) (lf 136904835916005) (lf 136904835916005)) (node (lf 3195205) (lf 108861718052886) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335443) (lf 3506557) (lf 104464342564896) (lf 1335443)) (node (lf 8560118009301034123428) (lf 139646433460229) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 62127843418185) (lf 136347764326478) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192074449) (lf 999887087601975308) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 13624369291) (lf 1116988373152940037) (lf 104465416306736) (lf 13624369291)) (node (lf 31339638464533) (lf 1117019159478976556) (lf 31339638464533) (lf 31339638464533)) (node (lf 16711884953) (lf 1022425976460066828) (lf 16711884953) (lf 16711884953)) (node (lf 13872496543863466164312) (lf 7674566188674247294990) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1677910037) (lf 100064484622390) (lf 120960775323736) (lf 1677910037)) (node (lf 8523341879) (lf 981884780365135924) (lf 8523341879) (lf 8523341879)) (node (lf 811043) (lf 1022435873004388378) (lf 811043) (lf 811043)) (node (lf 3211543) (lf 999907978860085268) (lf 3211543) (lf 3211543))) (node (node (lf 1319065) (lf 1080983764853276679) (lf 1319065) (lf 1319065)) (node (lf 14564270277) (lf 1008906380411404342) (lf 14564270277) (lf 14564270277)) (node (lf 9150666052579047833768) (lf 16845832248) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3457359) (lf 8117288053041151606810) (lf 3457359) (lf 3457359)))) (node (node (node (lf 319495) (lf 95666571690028) (lf 7305658340891777351716) (lf 319495)) (node (lf 34637904994347) (lf 5234917420) (lf 34637904994347) (lf 34637904994347)) (node (lf 132506252353681) (lf 9371981937213971415130) (lf 132506252353681) (lf 132506252353681)) (node (lf 958515) (lf 101164465455116) (lf 958515) (lf 958515))) (node (node (lf 783705509597364358) (lf 112159246352436) (lf 104465953177656) (lf 783705509597364358)) (node (lf 105015777091735) (lf 819750794927980590) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245001371) (lf 1022424877082640398) (lf 122610245001371) (lf 122610245001371)) (node (lf 2056411) (lf 7674638246268285353998) (lf 2056411) (lf 2056411))) (node (node (lf 14563877013) (lf 1026932874287022156) (lf 14563877013) (lf 14563877013)) (node (lf 12416589985) (lf 131948912164916) (lf 12416589985) (lf 12416589985)) (node (lf 9003074085041039229124) (lf 1044959918857977888) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3440941) (lf 84672461881366) (lf 3440941) (lf 3440941))) (node (node (lf 1351717) (lf 1080987063388209157) (lf 1351717) (lf 1351717)) (node (lf 981896882577490058) (lf 981896874993238092) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2056431) (lf 124809469542470) (lf 2056431) (lf 2056431)) (node (lf 3473755) (lf 7674701303260138422298) (lf 3473755) (lf 3473755)))) (node (node (node (lf 79791760605869320014184452) (lf 131950321729580) (lf 999907979933827108) (lf 79791760605869320014184452)) (node (lf 105015105872015) (lf 100063880069164) (lf 105015105872015) (lf 105015105872015)) (node (lf 16443285653) (lf 1080987064193646688) (lf 16443285653) (lf 16443285653)) (node (lf 2056371) (lf 118756651761676) (lf 2056371) (lf 2056371))) (node (node (lf 11879456911) (lf 131948911951877) (lf 108864402407486) (lf 11879456911)) (node (lf 1515577) (lf 1026916379263615022) (lf 1515577) (lf 1515577)) (node (lf 15101305037) (lf 1022418280415428628) (lf 15101305037) (lf 15101305037)) (node (lf 1148555360443547838) (lf 114358739402766) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 14832328853) (lf 1144026464598868044) (lf 14832328853) (lf 14832328853)) (node (lf 125907840311491) (lf 125352647884852) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870068535266394310) (lf 1022413883576811558) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408183) (lf 999890386807996438) (lf 3408183) (lf 3408183))) (node (node (lf 100617059377319) (lf 1117018059967332357) (lf 100617059377319) (lf 100617059377319)) (node (lf 100344827939107644646129676) (lf 8486529206778466173004) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315693613) (lf 15235481688) (lf 7315693613) (lf 7315693613)) (node (lf 3408231) (lf 8560280126788628873242) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 96767761055776) (lf 77978150488493595035746308)) (node (lf 7046832169) (lf 131950456045680) (lf 7046832169) (lf 7046832169)) (node (lf 12322920481182758551566) (lf 1117015860944044110) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 17114734831) (lf 999881590043754508) (lf 17114734831) (lf 17114734831))) (node (node (lf 2885787659) (lf 95666571952174) (lf 108862791794726) (lf 2885787659)) (node (lf 16174686383) (lf 1026943867054456876) (lf 16174686383) (lf 16174686383)) (node (lf 1777753) (lf 1144046255204171888) (lf 1777753) (lf 1777753)) (node (lf 16712130791) (lf 8559964868217642598414) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220629) (lf 1008906381015384118) (lf 999917877820325958) (lf 1220629)) (node (lf 172627486654490) (lf 8855473078959908634670) (lf 172627486654490) (lf 172627486654490)) (node (lf 123710025113761) (lf 138003608682518) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326221) (lf 87970862596116) (lf 3326221) (lf 3326221))) (node (node (lf 4228128783) (lf 9060712526) (lf 4228128783) (lf 4228128783)) (node (lf 7047028807) (lf 1080963973643878454) (lf 7047028807) (lf 7047028807)) (node (lf 136904835915977) (lf 1044959919931719728) (lf 136904835915977) (lf 136904835915977)) (node (lf 3162439) (lf 118757322850326) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1089541) (lf 3408255) (lf 108862389141536) (lf 1089541)) (node (lf 385067) (lf 95661001654316) (lf 385067) (lf 385067)) (node (lf 101553901350691461298487368) (lf 8486511200076538052698) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 132507057856689) (lf 7674584201973245181964) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 9887797105876965343236) (lf 95666438111278) (lf 999907980739133488) (lf 9887797105876965343236)) (node (lf 93091568007182266614972436) (lf 131949717749804) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16711885001) (lf 124809469067276) (lf 16711885001) (lf 16711885001)) (node (lf 13872496542763149099064) (lf 8560009904213916385294) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 2214797333) (lf 1144014369836744758) (lf 127558113624156) (lf 2214797333)) (node (lf 17114325167) (lf 1116992771199516724) (lf 17114325167) (lf 17114325167)) (node (lf 1859747) (lf 15234973722) (lf 1859747) (lf 1859747)) (node (lf 3211553) (lf 114359142055956) (lf 3211553) (lf 3211553))) (node (node (lf 1843361) (lf 1117012563415990362) (lf 1843361) (lf 1843361)) (node (lf 15638143177) (lf 9150611981338590085174) (lf 15638143177) (lf 15638143177)) (node (lf 892971) (lf 138003609010238) (lf 892971) (lf 892971)) (node (lf 3211601) (lf 7305649328194964455450) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1368199) (lf 112155286667271) (lf 8560081973902582349860) (lf 1368199)) (node (lf 34637904994319) (lf 126450682724396) (lf 34637904994319) (lf 34637904994319)) (node (lf 1080987069898653840) (lf 1117012562677792858) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 811091) (lf 7969876222341210996748) (lf 811091) (lf 811091))) (node (node (lf 1140973581) (lf 119852807651333) (lf 8117504242315940200504) (lf 1140973581)) (node (lf 105015642841255) (lf 8486322024702932336686) (lf 105015642841255) (lf 105015642841255)) (node (lf 1126021967331803290) (lf 1022435872199081998) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 208915598835804) (lf 7010591488410552565774) (lf 208915598835804) (lf 208915598835804))) (node (node (lf 7969822190145161576596) (lf 1080976068271767559) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 5033746499) (lf 1008926169741606964) (lf 5033746499) (lf 5033746499)) (node (lf 9003074083391570215076) (lf 1022413883442593828) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457327) (lf 7231844335302459260950) (lf 3457327) (lf 3457327))) (node (node (lf 125905424130211) (lf 123154228805728) (lf 125905424130211) (lf 125905424130211)) (node (lf 42336231399437) (lf 8265123241897275113548) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859755) (lf 16845946950) (lf 1859755) (lf 1859755)) (node (lf 3375457) (lf 999906879751094298) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1384583) (lf 136348368306220) (lf 999917875538624548) (lf 1384583)) (node (lf 8781505959783715651750) (lf 1026932871938015276) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 134154915709076) (lf 1144037459111149664) (lf 134154915709076) (lf 134154915709076)) (node (lf 8389599349) (lf 127552744914956) (lf 8389599349) (lf 8389599349))) (node (node (lf 11879587985) (lf 136348368306228) (lf 999917877283455038) (lf 11879587985)) (node (lf 66524279119913) (lf 1144009971320078382) (lf 66524279119913) (lf 66524279119913)) (node (lf 15101321435) (lf 1022431474555158548) (lf 15101321435) (lf 15101321435)) (node (lf 3416479) (lf 14899331086) (lf 3416479) (lf 3416479))) (node (node (lf 10805747853) (lf 119855827861582) (lf 10805747853) (lf 10805747853)) (node (lf 15369576645) (lf 126452159529012) (lf 15369576645) (lf 15369576645)) (node (lf 9076870067985174806694) (lf 1022425978204897318) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178809) (lf 7969822184643240591382) (lf 3178809) (lf 3178809))) (node (node (lf 127005875298467) (lf 125352647884805) (lf 127005875298467) (lf 127005875298467)) (node (lf 121510062301381) (lf 9371972922318135263308) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175177957) (lf 16846127196) (lf 16175177957) (lf 16175177957)) (node (lf 3309929) (lf 127553684439066) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1597573) (lf 3473785) (lf 8117396142730743578656) (lf 1597573)) (node (lf 12416524455) (lf 1144046255808168048) (lf 12416524455) (lf 12416524455)) (node (lf 53331750412365) (lf 125352647884878) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718383) (lf 7674539165976971395084) (lf 17114718383) (lf 17114718383))) (node (node (lf 9597722763) (lf 1008901983103090734) (lf 14899527718) (lf 9597722763)) (node (lf 1080961229026295952) (lf 123153624596524) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1843417) (lf 1022399588180606988) (lf 1843417) (lf 1843417)) (node (lf 2089207) (lf 7010456380421731205134) (lf 2089207) (lf 2089207))) (node (node (lf 1220755) (lf 1035927978779656246) (lf 127556637229126) (lf 1220755)) (node (lf 4228309039) (lf 9150666020136072118318) (lf 4228309039) (lf 4228309039)) (node (lf 8302034753247350751392) (lf 1022405086678351898) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3293455) (lf 7674638249566820237332) (lf 3293455) (lf 3293455))) (node (node (lf 4228046863) (lf 139647037456462) (lf 4228046863) (lf 4228046863)) (node (lf 5973352521) (lf 8412697182392592056374) (lf 5973352521) (lf 5973352521)) (node (lf 132506789388457) (lf 1022421581366280248) (lf 132506789388457) (lf 132506789388457)) (node (lf 3342663) (lf 14899396630) (lf 3342663) (lf 3342663)))) (node (node (node (lf 565253) (lf 3539327) (lf 8117540257918819696672) (lf 565253)) (node (lf 95668988559498) (lf 1008901980485435436) (lf 95668988559498) (lf 95668988559498)) (node (lf 101553901350691461298454544) (lf 9371954915616207143002) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1085498367919587504) (lf 7674593209172499939340) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 13758505101) (lf 1144009971319816199) (lf 999917876343930928) (lf 13758505101)) (node (lf 31339772698647) (lf 139646433460268) (lf 31339772698647) (lf 31339772698647)) (node (lf 51133398278171) (lf 1022398488803180558) (lf 51133398278171) (lf 51133398278171)) (node (lf 136904835801273) (lf 7674584203072756809742) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 5972959257) (lf 112159246368844) (lf 5972959257) (lf 5972959257)) (node (lf 1564849) (lf 981896874993221684) (lf 1564849) (lf 1564849)) (node (lf 107598678076773038304280612) (lf 1022413883174158368) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3457315) (lf 127553281785876) (lf 3457315) (lf 3457315))) (node (node (lf 2617548835) (lf 1144034161046044762) (lf 2617548835) (lf 2617548835)) (node (lf 6107537483) (lf 1035927978175676470) (lf 6107537483) (lf 6107537483)) (node (lf 614443) (lf 16845881406) (lf 614443) (lf 614443)) (node (lf 3178841) (lf 7674638252865355120666) (lf 3178841) (lf 3178841)))) (node (node (node (lf 335879) (lf 123151745122309) (lf 8560118002699601379364) (lf 335879)) (node (lf 91277957943849737030778894) (lf 139646432870444) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14832836805) (lf 8855464099248444571744) (lf 14832836805) (lf 14832836805)) (node (lf 2023669) (lf 999907978323214348) (lf 2023669) (lf 2023669))) (node (node (lf 2214731789) (lf 123151745187845) (lf 118759604551736) (lf 2214731789)) (node (lf 135802505322647) (lf 9371765740242601426990) (lf 135802505322647) (lf 135802505322647)) (node (lf 68725718605901) (lf 15234875406) (lf 68725718605901) (lf 68725718605901)) (node (lf 210015244697710) (lf 8560145012202737745934) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 14698111115) (lf 1117004866834595916) (lf 14698111115) (lf 14698111115)) (node (lf 1017924579749298371) (lf 1144034160575987764) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 108203214782563847118798918) (lf 1022424878559035428) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260721) (lf 8117288050842128351254) (lf 3260721) (lf 3260721))) (node (node (lf 125355399856260) (lf 1144037459110920199) (lf 125355399856260) (lf 125355399856260)) (node (lf 51132727140365) (lf 981896877275037772) (lf 51132727140365) (lf 51132727140365)) (node (lf 9224444023323630321834) (lf 1044959922079203408) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3514795) (lf 8560181047596826542106) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1384581) (lf 9060712492) (lf 8560280132286187012132) (lf 1384581)) (node (lf 8781505959233624260750) (lf 119852807864364) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14967054487) (lf 9372026978707803340900) (lf 14967054487) (lf 14967054487)) (node (lf 8389566517) (lf 8117234003248553295886) (lf 8389566517) (lf 8389566517))) (node (node (lf 1204243) (lf 8321925127) (lf 14899724350) (lf 1204243)) (node (lf 11511308765289616048152) (lf 9371927869829187059758) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 139653010940122) (lf 16845537300) (lf 139653010940122) (lf 139653010940122)) (node (lf 3383707) (lf 999881590580625428) (lf 3383707) (lf 3383707))) (node (node (lf 14832377997) (lf 123154362794062) (lf 14832377997) (lf 14832377997)) (node (lf 56630151028807) (lf 1144046255204073524) (lf 56630151028807) (lf 56630151028807)) (node (lf 66528037642343) (lf 1022438072832983078) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359035) (lf 7969849206241004863510) (lf 3359035) (lf 3359035))) (node (node (lf 8486322021408760414342) (lf 1144039658604183652) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130306155323533) (lf 1080976069077368908) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 15571116136) (lf 1957999) (lf 1957999)) (node (lf 3506539) (lf 7674584212968361459744) (lf 3506539) (lf 3506539)))))) (node (node (node (node (node (lf 90119) (lf 3441009) (lf 91270202834976) (lf 90119)) (node (lf 3288670247) (lf 126452763689062) (lf 3288670247) (lf 3288670247)) (node (lf 8707854109071898132620) (lf 1035947767908483150) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735143) (lf 6051198665889813790732) (lf 8523735143) (lf 8523735143))) (node (node (lf 1384601) (lf 95666437521454) (lf 8560081975002093977638) (lf 1384601)) (node (lf 62125695672337) (lf 139646433083436) (lf 62125695672337) (lf 62125695672337)) (node (lf 16577716375) (lf 1080990362728530022) (lf 16577716375) (lf 16577716375)) (node (lf 8523817079) (lf 6493929531958414721038) (lf 8523817079) (lf 8523817079))) (node (node (lf 10134659219) (lf 139647037456436) (lf 114362363281476) (lf 10134659219)) (node (lf 136901614297241) (lf 1008901982364893230) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332287299617) (lf 1022413882503069718) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293449) (lf 6051252713483388846100) (lf 3293449) (lf 3293449))) (node (node (lf 1810573) (lf 131950321729614) (lf 1810573) (lf 1810573)) (node (lf 15503794375) (lf 8265060179407863906358) (lf 15503794375) (lf 15503794375)) (node (lf 108807751456828358694338600) (lf 1022418282294476848) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3522875) (lf 107762206408726) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1204363) (lf 3416479) (lf 7969849211738563002400) (lf 1204363)) (node (lf 12416589993) (lf 1144050653250650117) (lf 12416589993) (lf 12416589993)) (node (lf 62128917192783) (lf 1117024657037197390) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510992464) (lf 7010483400919983849484) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11476787339) (lf 1035923580867362862) (lf 101166881374256) (lf 11476787339)) (node (lf 12282388643) (lf 125352647884844) (lf 12282388643) (lf 12282388643)) (node (lf 16711950553) (lf 1022413881831981068) (lf 16711950553) (lf 16711950553)) (node (lf 2039929) (lf 6493974567954688507918) (lf 2039929) (lf 2039929))) (node (node (lf 12282159251) (lf 1080963975187660854) (lf 14899871824) (lf 12282159251)) (node (lf 1040447) (lf 1144009971320455214) (lf 1040447) (lf 1040447)) (node (lf 1859683) (lf 1022421579353014298) (lf 1859683) (lf 1859683)) (node (lf 3293461) (lf 104463537258516) (lf 3293461) (lf 3293461))) (node (node (lf 6509830169) (lf 1026940570868416602) (lf 6509830169) (lf 6509830169)) (node (lf 14564270279) (lf 8412724203990356328502) (lf 14564270279) (lf 14564270279)) (node (lf 9150666052579048063144) (lf 1022438074040942648) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3359055) (lf 7231844337501482516506) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1105927) (lf 8926494727) (lf 120957017227296) (lf 1105927)) (node (lf 11068532857727317475340) (lf 1144009971319816236) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 123709085556881) (lf 9371972930014716657754) (lf 123709085556881) (lf 123709085556881)) (node (lf 974965) (lf 7231952416195958210572) (lf 974965) (lf 974965))) (node (node (lf 81605370723237347941498886) (lf 112155286732805) (lf 14899609648) (lf 81605370723237347941498886)) (node (lf 105015777091763) (lf 1116988373152989230) (lf 105015777091763) (lf 105015777091763)) (node (lf 12765561280206010400794) (lf 1022408384407977998) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 1121531562716496056) (lf 8117315068041846112270) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14563877015) (lf 1008918475777507404) (lf 14563877015) (lf 14563877015)) (node (lf 1515697) (lf 119852807864372) (lf 1515697) (lf 1515697)) (node (lf 134705812644005) (lf 1022431475360464928) (lf 134705812644005) (lf 134705812644005)) (node (lf 3260711) (lf 7674539171474529533974) (lf 3260711) (lf 3260711))) (node (node (lf 12013854883) (lf 1026943869403299936) (lf 12013854883) (lf 12013854883)) (node (lf 13758980235) (lf 1116992771468492854) (lf 13758980235) (lf 13758980235)) (node (lf 1941707) (lf 1022431477910601798) (lf 1941707) (lf 1941707)) (node (lf 3359067) (lf 8560117997202043240474) (lf 3359067) (lf 3359067)))) (node (node (node (lf 598033) (lf 125351036813319) (lf 8117450188125295378468) (lf 598033)) (node (lf 131403519221903) (lf 1026920777309929516) (lf 131403519221903) (lf 131403519221903)) (node (lf 16443449493) (lf 1035951067919859808) (lf 16443449493) (lf 16443449493)) (node (lf 2023651) (lf 114358605185036) (lf 2023651) (lf 2023651))) (node (node (lf 5436219409) (lf 125351036878855) (lf 999906882167013438) (lf 5436219409)) (node (lf 9076626847213796245654) (lf 9371864819434403758126) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853197) (lf 1130493676355878932) (lf 14832853197) (lf 14832853197)) (node (lf 140203773386943) (lf 108861181181966) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14832378011) (lf 1144026463994478597) (lf 14832378011) (lf 14832378011)) (node (lf 11953940559313576148996) (lf 1144037459110920244) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 128108608413863) (lf 1044959919126413348) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473717) (lf 90170020102166) (lf 3473717) (lf 3473717))) (node (node (lf 88859811084653856798556166) (lf 1080989263820882020) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100344237589254090412032012) (lf 9150593979034708475980) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584194605) (lf 124809469689944) (lf 7584194605) (lf 7584194605)) (node (lf 3506533) (lf 8560262112390119358490) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 155659) (lf 3424627) (lf 8117360113933724549152) (lf 155659)) (node (lf 3825541157) (lf 131949717749765) (lf 3825541157) (lf 3825541157)) (node (lf 43435743043599) (lf 1144034160575987790) (lf 43435743043599) (lf 43435743043599)) (node (lf 8523735087) (lf 5682272791614206427148) (lf 8523735087) (lf 8523735087))) (node (node (lf 1138699) (lf 918829990421299246) (lf 8560118003799113007142) (lf 1138699)) (node (lf 11216124826914660876304) (lf 1117012562409111596) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 135254830153878) (lf 1144040757646032998) (lf 135254830153878) (lf 135254830153878)) (node (lf 8523800631) (lf 7969669057857863204878) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013723795) (lf 981884780365135877) (lf 14899773508) (lf 12013723795)) (node (lf 4228276251) (lf 9150611976940543574062) (lf 4228276251) (lf 4228276251)) (node (lf 1585320401054597152) (lf 1022435872735952918) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3244301) (lf 7674566191972782178324) (lf 3244301) (lf 3244301))) (node (node (lf 4228128795) (lf 136348502523982) (lf 4228128795) (lf 4228128795)) (node (lf 4899528773) (lf 981884780365332534) (lf 4899528773) (lf 4899528773)) (node (lf 136905372803303) (lf 1022435874480783408) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227973) (lf 999913476552523798) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597587) (lf 3539325) (lf 7969876233336327274528) (lf 1597587)) (node (lf 1400875) (lf 139646903238780) (lf 1400875) (lf 1400875)) (node (lf 62128917192781) (lf 1144050653250650190) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192074417) (lf 8560009903114404757516) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7453250302387237781643) (lf 1116988374025961518) (lf 7674728336952530599984) (lf 7453250302387237781643)) (node (lf 64324987297813) (lf 126452159529004) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101272265) (lf 1022431474018287628) (lf 15101272265) (lf 15101272265)) (node (lf 13872496543863466164280) (lf 7969714093854136991758) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 2214797335) (lf 100063880069127) (lf 14899937368) (lf 2214797335)) (node (lf 8523341871) (lf 1008906378532012084) (lf 8523341871) (lf 8523341871)) (node (lf 1876195) (lf 1022438072027676698) (lf 1876195) (lf 1876195)) (node (lf 3408159) (lf 108861583835156) (lf 3408159) (lf 3408159))) (node (node (lf 15100813465) (lf 1117012562409111557) (lf 15100813465) (lf 15100813465)) (node (lf 15638012101) (lf 9371954895824997842998) (lf 15638012101) (lf 15638012101)) (node (lf 9150666052578913616040) (lf 1022425979815510078) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3490127) (lf 999887088541499418) (lf 3490127) (lf 3490127)))) (node (node (node (lf 581639) (lf 8925904940) (lf 6789194542823244169252) (lf 581639)) (node (lf 26941189349391) (lf 119852807651372) (lf 26941189349391) (lf 26941189349391)) (node (lf 1080987069898653896) (lf 9150666044325327929434) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 974947) (lf 7674701295563557027852) (lf 974947) (lf 974947))) (node (node (lf 95667176464518) (lf 5234917381) (lf 8117459206319666413624) (lf 95667176464518)) (node (lf 135802505339063) (lf 8043600166933097791534) (lf 135802505339063) (lf 135802505339063)) (node (lf 1126021967399051466) (lf 1022425976594284558) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 68727329366109) (lf 8117360104038119899150) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12416458905) (lf 1035940073407561804) (lf 12416458905) (lf 12416458905)) (node (lf 104465954111648) (lf 136347495546932) (lf 104465954111648) (lf 104465954111648)) (node (lf 9003074085041039229092) (lf 15235022880) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3457325) (lf 6493974572352735019030) (lf 3457325) (lf 3457325))) (node (node (lf 55528894341157) (lf 1080987064797626464) (lf 55528894341157) (lf 55528894341157)) (node (lf 1679437) (lf 1008918473160114252) (lf 1679437) (lf 1679437)) (node (lf 1958091) (lf 138003609075782) (lf 1958091) (lf 1958091)) (node (lf 3490139) (lf 7969849208440028119066) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1106053) (lf 131948911886343) (lf 8560181053094384680996) (lf 1106053)) (node (lf 131403384938639) (lf 1144014369366392876) (lf 131403384938639) (lf 131403384938639)) (node (lf 134155184308420) (lf 9372026976508780085344) (lf 134155184308420) (lf 134155184308420)) (node (lf 1859763) (lf 999920072951300108) (lf 1859763) (lf 1859763))) (node (node (lf 14026940559) (lf 131950321729588) (lf 7969930293024530235454) (lf 14026940559)) (node (lf 31339772813353) (lf 1035923578652573742) (lf 31339772813353) (lf 31339772813353)) (node (lf 1843421) (lf 1022421578950361108) (lf 1843421) (lf 1843421)) (node (lf 1148555359906676926) (lf 118756785979406) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1269901) (lf 119852807864325) (lf 1269901) (lf 1269901)) (node (lf 15369543875) (lf 1144039658134208564) (lf 15369543875) (lf 15369543875)) (node (lf 9076870068535266394278) (lf 1022418281623388198) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424567) (lf 91269531746326) (lf 3424567) (lf 3424567))) (node (node (lf 127005875314855) (lf 1117018060839911524) (lf 127005875314855) (lf 127005875314855)) (node (lf 100344827939109294114897932) (lf 8855464088253328293964) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8389501005) (lf 16846094424) (lf 8389501005) (lf 8389501005)) (node (lf 3424615) (lf 120956614574106) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1138821) (lf 3408249) (lf 7305739403486046912544) (lf 1138821)) (node (lf 7046897705) (lf 1144046255204073477) (lf 7046897705) (lf 7046897705)) (node (lf 12322920481182758518798) (lf 123153624596558) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16175194287) (lf 82472767504396) (lf 16175194287) (lf 16175194287))) (node (node (lf 5033271307) (lf 981880385338818606) (lf 114360350015526) (lf 5033271307)) (node (lf 132503030849681) (lf 1035951066443415596) (lf 132503030849681) (lf 132503030849681)) (node (lf 1549291054346862616) (lf 1144050653250683000) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 2040055) (lf 82472901722126) (lf 2040055) (lf 2040055))) (node (node (lf 1243006692703223812) (lf 1008906381149601846) (lf 118760544075846) (lf 1243006692703223812)) (node (lf 172626681348122) (lf 9150620984139798331438) (lf 172626681348122) (lf 172626681348122)) (node (lf 123709890961617) (lf 1044959918186889238) (lf 123709890961617) (lf 123709890961617)) (node (lf 3162383) (lf 7231862348601457147924) (lf 3162383) (lf 3162383))) (node (node (lf 1812127759) (lf 139646433083397) (lf 1812127759) (lf 1812127759)) (node (lf 5436416069) (lf 100063880265782) (lf 5436416069) (lf 5436416069)) (node (lf 136904835915945) (lf 11811971120) (lf 136904835915945) (lf 136904835915945)) (node (lf 3211591) (lf 999920073622388758) (lf 3211591) (lf 3211591)))) (node (node (node (lf 106501) (lf 3441023) (lf 7969930276531855818784) (lf 106501)) (node (lf 352267) (lf 819750793317302316) (lf 352267) (lf 352267)) (node (lf 101553310987325458780586000) (lf 8855446081551400173658) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507057660081) (lf 8117306059743079727116) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 9887797121270128132100) (lf 95666572329006) (lf 8560181059691454447664) (lf 9887797121270128132100)) (node (lf 11363716796102272647188) (lf 1144046255204073516) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 136904298930377) (lf 1044959917515800588) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905775456441) (lf 87970459942926) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3825410069) (lf 1144014369366392839) (lf 15571075176) (lf 3825410069)) (node (lf 140200551833775) (lf 100063880069172) (lf 140200551833775) (lf 140200551833775)) (node (lf 1876069) (lf 16845586458) (lf 1876069) (lf 1876069)) (node (lf 3244321) (lf 999917874464882708) (lf 3244321) (lf 3244321))) (node (node (lf 15100813465) (lf 119855089664005) (lf 15100813465) (lf 15100813465)) (node (lf 8560262142083443769540) (lf 1026920778920919094) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 909387) (lf 1044959920871243838) (lf 909387) (lf 909387)) (node (lf 3244369) (lf 8117306067439661121562) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1630343) (lf 8926117932) (lf 96768029491236) (lf 1630343)) (node (lf 34637770711055) (lf 131948911951916) (lf 34637770711055) (lf 34637770711055)) (node (lf 1080987069898621072) (lf 9372063002007264231514) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 811059) (lf 999906878811570188) (lf 811059) (lf 811059))) (node (node (lf 2214731791) (lf 119855693643828) (lf 999913478834225208) (lf 2214731791)) (node (lf 105015642841239) (lf 8855256906177794457646) (lf 105015642841239) (lf 105015642841239)) (node (lf 1810525) (lf 1022438071222370318) (lf 1810525) (lf 1810525)) (node (lf 208915598770268) (lf 7674674275065304383502) (lf 208915598770268) (lf 208915598770268))) (node (node (lf 1269787) (lf 1080976069815566412) (lf 1269787) (lf 1269787)) (node (lf 13356277955) (lf 1080983764853276724) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 1022418281489170468) (lf 1892455) (lf 1892455)) (node (lf 3522863) (lf 7305631311597431685142) (lf 3522863) (lf 3522863))) (node (node (lf 92370051022980) (lf 123153624596487) (lf 92370051022980) (lf 92370051022980)) (node (lf 51132458688525) (lf 8486484170782192386124) (lf 51132458688525) (lf 51132458688525)) (node (lf 2056395) (lf 1022435876628267088) (lf 2056395) (lf 2056395)) (node (lf 3408225) (lf 107762474844186) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1646727) (lf 136347495268359) (lf 8560262117887677497380) (lf 1646727)) (node (lf 8781442908838841073806) (lf 1117004865827602476) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 134155184144532) (lf 1035953266943115364) (lf 134155184144532) (lf 134155184144532)) (node (lf 8121131109) (lf 5903624714399380570126) (lf 8121131109) (lf 8121131109))) (node (node (lf 14027071633) (lf 136347495333895) (lf 118760007204926) (lf 14027071633)) (node (lf 66524279119897) (lf 8265123225404600696878) (lf 66524279119897) (lf 66524279119897)) (node (lf 140202833862875) (lf 1022435872601735188) (lf 140202833862875) (lf 140202833862875)) (node (lf 3482023) (lf 127552879132686) (lf 3482023) (lf 3482023))) (node (node (lf 1319061) (lf 123151745400837) (lf 1319061) (lf 1319061)) (node (lf 15369609413) (lf 1144040757645852724) (lf 15369609413) (lf 15369609413)) (node (lf 1908841) (lf 936839988602601510) (lf 1908841) (lf 1908841)) (node (lf 3227961) (lf 101165136543766) (lf 3227961) (lf 3227961))) (node (node (lf 127005875364007) (lf 125353252061284) (lf 127005875364007) (lf 127005875364007)) (node (lf 130306155323589) (lf 8855473095452583051340) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175177933) (lf 127558584352872) (lf 16175177933) (lf 16175177933)) (node (lf 3359083) (lf 6493992592248802672672) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 999900283083882528) (lf 1138823)) (node (lf 15637749927) (lf 136347764326405) (lf 15637749927) (lf 15637749927)) (node (lf 62127843434573) (lf 1144039658134208590) (lf 62127843434573) (lf 62127843434573)) (node (lf 1974385) (lf 999883789067042828) (lf 1974385) (lf 1974385))) (node (node (lf 10403029131) (lf 1026916379263352837) (lf 127554489745446) (lf 10403029131)) (node (lf 1466419) (lf 1144037459110920236) (lf 1466419) (lf 1466419)) (node (lf 1777865) (lf 1022401787203895308) (lf 1777865) (lf 1777865)) (node (lf 17114783927) (lf 7231817309306648477710) (lf 17114783927) (lf 17114783927))) (node (node (lf 1253525) (lf 1035927978913873974) (lf 999917878491414608) (lf 1253525)) (node (lf 516151) (lf 1080959576402952238) (lf 516151) (lf 516151)) (node (lf 1013431976714764448) (lf 1022407285701640218) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3178773) (lf 96766955749396) (lf 3178773) (lf 3178773))) (node (node (lf 1288063580436119566) (lf 1008926172224684122) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 7047094345) (lf 8855419040162426601526) (lf 7047094345) (lf 7047094345)) (node (lf 136904835899593) (lf 1022425979412856888) (lf 136904835899593) (lf 136904835899593)) (node (lf 3342667) (lf 127553416003606) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1155205) (lf 95666437472263) (lf 999917875270189088) (lf 1155205)) (node (lf 24741897609229) (lf 1026916379263352876) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553901350691461164236816) (lf 8486529214475047567450) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8892402629997261095088) (lf 91268860657676) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 918813498284261508) (lf 1144009971924451374) (lf 8560262124484747264048) (lf 918813498284261508)) (node (lf 93696104730989123407855654) (lf 819750793317351470) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 50033349713947) (lf 1022399588314824718) (lf 50033349713947) (lf 50033349713947)) (node (lf 1121531563521933528) (lf 8117306060842591354894) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 5973155865) (lf 981896877879017548) (lf 5973155865) (lf 5973155865)) (node (lf 1564833) (lf 1008918473160097844) (lf 1564833) (lf 1564833)) (node (lf 107598382910851810972958756) (lf 1022418281220735008) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3227941) (lf 5903651740395191353366) (lf 3227941) (lf 3227941))) (node (node (lf 87650737709102135901454371) (lf 1144034160575987719) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 6107553867) (lf 9371981917422762115126) (lf 6107553867) (lf 6107553867)) (node (lf 13355938164704931299370) (lf 1022431477776384068) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3211609) (lf 7969786158045244817434) (lf 3211609) (lf 3211609)))) (node (node (node (lf 598023) (lf 123154228576300) (lf 101166076067876) (lf 598023)) (node (lf 97318524510351) (lf 918834384642424876) (lf 97318524510351) (lf 97318524510351)) (node (lf 16443482329) (lf 1026943868665102432) (lf 16443482329) (lf 16443482329)) (node (lf 2056437) (lf 8560181039900245147660) (lf 2056437) (lf 2056437))) (node (node (lf 3288473613) (lf 123154228576308) (lf 8560280143281303289912) (lf 3288473613)) (node (lf 135801968320663) (lf 918829986730311726) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725987057741) (lf 16845488142) (lf 68725987057741) (lf 68725987057741)) (node (lf 1720444884563640382) (lf 104463134605326) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 119857170497674) (lf 112158508154885) (lf 119857170497674) (lf 119857170497674)) (node (lf 1613893) (lf 1026943867054456884) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798886) (lf 1022425978070679588) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309873) (lf 999887088273063958) (lf 3309873) (lf 3309873))) (node (node (lf 125355601207428) (lf 1144037459715145824) (lf 125355601207428) (lf 125355601207428)) (node (lf 51132458639373) (lf 9371927886321861476428) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941613) (lf 13959454800) (lf 1941613) (lf 1941613)) (node (lf 3375461) (lf 108861986488346) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1646725) (lf 139646432804869) (lf 120957285662756) (lf 1646725)) (node (lf 1450033) (lf 123151745400876) (lf 1450033) (lf 1450033)) (node (lf 14564253847) (lf 1117018060235931748) (lf 14564253847) (lf 14564253847)) (node (lf 7852564533) (lf 8559955861018387841038) (lf 7852564533) (lf 7852564533))) (node (node (lf 1543675923) (lf 9060712500) (lf 127556100358206) (lf 1543675923)) (node (lf 12416639145) (lf 8412724199592309817390) (lf 12416639145) (lf 12416639145)) (node (lf 1843297) (lf 1022401787874983958) (lf 1843297) (lf 1843297)) (node (lf 3178761) (lf 82473304375316) (lf 3178761) (lf 3178761))) (node (node (lf 1810593) (lf 125353251864654) (lf 1810593) (lf 1810593)) (node (lf 56630151012419) (lf 136347764326452) (lf 56630151012419) (lf 56630151012419)) (node (lf 62129454243881) (lf 124809469280294) (lf 62129454243881) (lf 62129454243881)) (node (lf 3391803) (lf 999903580947726358) (lf 3391803) (lf 3391803))) (node (node (lf 8486322024707362447494) (lf 1144039658738401380) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 121509793800333) (lf 9372026965513663807564) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584211047) (lf 5903597691702104670220) (lf 7584211047) (lf 7584211047)) (node (lf 3539307) (lf 8117306070738196004896) (lf 3539307) (lf 3539307)))))) (node (node (node (node (node (lf 155655) (lf 3457393) (lf 6789194540624220913696) (lf 155655)) (node (lf 3825541159) (lf 126452897906790) (lf 3825541159) (lf 3825541159)) (node (lf 8707854107422429315212) (lf 1080983764853276750) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449927759) (lf 7231790286609372577804) (lf 7449927759) (lf 7449927759))) (node (node (lf 1646745) (lf 819750798618968110) (lf 96768163708966) (lf 1646745)) (node (lf 11215841098488869093392) (lf 1008926169741606956) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16577519767) (lf 9372026979807314968678) (lf 16577519767) (lf 16577519767)) (node (lf 8121147495) (lf 7010438366023221690382) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403094675) (lf 918834388467810358) (lf 999917877686108228) (lf 10403094675)) (node (lf 16711622825) (lf 9371954891426951331886) (lf 16711622825) (lf 16711622825)) (node (lf 1585320401323098192) (lf 1022421579084578838) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3326217) (lf 6493974571253223391252) (lf 3326217) (lf 3326217))) (node (node (lf 990879889287708812) (lf 131950455947342) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 15503777987) (lf 8855355989767643299894) (lf 15503777987) (lf 15503777987)) (node (lf 108807751488355205487591464) (lf 1022421580829409328) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3350935) (lf 8117459187627968741398) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 3441021) (lf 999903581618815008) (lf 1335435)) (node (lf 15637815465) (lf 1144050653720461432) (lf 15637815465) (lf 15637815465)) (node (lf 53331750412305) (lf 131949717749838) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577312605488510992432) (lf 7674566187574735667212) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 13624270987) (lf 1080959577006932014) (lf 7969849220534656024624) (lf 13624270987)) (node (lf 12282388627) (lf 1144039658134208556) (lf 12282388627) (lf 12282388627)) (node (lf 15101272217) (lf 1022418279878557708) (lf 15101272217) (lf 15101272217)) (node (lf 66528305946681) (lf 6789122473134578204686) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 819738705199775878) (lf 1116992771199516677) (lf 127557308317776) (lf 819738705199775878)) (node (lf 4228309039) (lf 918834384642424884) (lf 4228309039) (lf 4228309039)) (node (lf 827491) (lf 1022425977399590938) (lf 827491) (lf 827491)) (node (lf 3326229) (lf 107762072190996) (lf 3326229) (lf 3326229))) (node (node (lf 6509830161) (lf 1035947770123173978) (lf 6509830161) (lf 6509830161)) (node (lf 15638012103) (lf 8855446061760190873654) (lf 15638012103) (lf 15638012103)) (node (lf 8855486620552901755048) (lf 1044959920468590648) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3408207) (lf 7674566195271317061658) (lf 3408207) (lf 3408207)))) (node (node (node (lf 122887) (lf 139647037456389) (lf 14899478560) (lf 122887)) (node (lf 1433647) (lf 100059182432300) (lf 1433647) (lf 1433647)) (node (lf 132505178579089) (lf 9150621008329054142554) (lf 132505178579089) (lf 132505178579089)) (node (lf 958563) (lf 7674674273965792755724) (lf 958563) (lf 958563))) (node (node (lf 783705509597364358) (lf 112159112134708) (lf 127555160834096) (lf 783705509597364358)) (node (lf 101717107957911) (lf 95665833541678) (lf 101717107957911) (lf 101717107957911)) (node (lf 1558295504352788506) (lf 1022413881966198798) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1121530463204868280) (lf 8560036925811680657422) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10805780629) (lf 1026932874152804428) (lf 10805780629) (lf 10805780629)) (node (lf 1515681) (lf 123151745400884) (lf 1515681) (lf 1515681)) (node (lf 128108474179749) (lf 1022435873407041568) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309863) (lf 7969687076654419230742) (lf 3309863) (lf 3309863))) (node (node (lf 12013887651) (lf 1035951068523839584) (lf 12013887651) (lf 12013887651)) (node (lf 14698504387) (lf 9372062982216054931510) (lf 14698504387) (lf 14698504387)) (node (lf 1941675) (lf 1022435875957178438) (lf 1941675) (lf 1941675)) (node (lf 3391835) (lf 101165404979226) (lf 3391835) (lf 3391835)))) (node (node (node (lf 335897) (lf 126450682658821) (lf 999906880422182948) (lf 335897)) (node (lf 96218744414351) (lf 1080963973643681836) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832672917) (lf 9371981940512506298464) (lf 14832672917) (lf 14832672917)) (node (lf 2023603) (lf 999917873928011788) (lf 2023603) (lf 2023603))) (node (node (lf 9731956877) (lf 126450682724357) (lf 107764890763326) (lf 9731956877)) (node (lf 9076653869361651826838) (lf 981880382318821422) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810651) (lf 1022408384810631188) (lf 1810651) (lf 1810651)) (node (lf 1148555360443678942) (lf 8117504219226196017166) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10403094669) (lf 1144026464464650316) (lf 10403094669) (lf 10403094669)) (node (lf 11953940561512800755716) (lf 1035953265466703924) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 131407143297191) (lf 15235055652) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522869) (lf 6789149499130388987926) (lf 3522869) (lf 3522869))) (node (node (lf 88859811120682653817520134) (lf 1080989262411497479) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100344827885064449117683724) (lf 1008918475039309900) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8389501029) (lf 138003609223256) (lf 8389501029) (lf 8389501029)) (node (lf 3539301) (lf 118757591285786) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 548875) (lf 3473779) (lf 999895885037305888) (lf 548875)) (node (lf 7046766629) (lf 131950321827952) (lf 7046766629) (lf 7046766629)) (node (lf 12322920481182758551622) (lf 1026943867054456910) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7449731119) (lf 5903633720499123699724) (lf 7449731119) (lf 7449731119))) (node (node (lf 1006739467) (lf 918829990555516974) (lf 101166210285606) (lf 1006739467)) (node (lf 11879702697) (lf 119855089664044) (lf 11879702697) (lf 11879702697)) (node (lf 135254427353238) (lf 1117024657305698416) (lf 135254427353238) (lf 135254427353238)) (node (lf 7986798647) (lf 8117243010447808053262) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013756563) (lf 981884783251111990) (lf 127556503011396) (lf 12013756563)) (node (lf 172627486720042) (lf 1026916380874407982) (lf 172627486720042) (lf 172627486720042)) (node (lf 123710025212113) (lf 1022438071759241238) (lf 123710025212113) (lf 123710025212113)) (node (lf 3260685) (lf 8117288049742616723476) (lf 3260685) (lf 3260685))) (node (node (lf 2214780943) (lf 8322138117) (lf 2214780943) (lf 2214780943)) (node (lf 5436416071) (lf 1008906378532208694) (lf 5436416071) (lf 5436416071)) (node (lf 132506789404873) (lf 1022438073504071728) (lf 132506789404873) (lf 132506789404873)) (node (lf 3260741) (lf 114359276273686) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1597603) (lf 3359103) (lf 107762877497376) (lf 1597603)) (node (lf 3154485291) (lf 139646433460231) (lf 3154485291) (lf 3154485291)) (node (lf 62127843418129) (lf 139646433460302) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507191877809) (lf 87970325725196) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1155085) (lf 1116988374160179246) (lf 8560172052492199690288) (lf 1155085)) (node (lf 11363716797751741530148) (lf 1144040757645852716) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16711950553) (lf 1022435872064864268) (lf 16711950553) (lf 16711950553)) (node (lf 113643491687329514818043960) (lf 8117288046444081840142) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 3825410071) (lf 100064618840118) (lf 127557845188696) (lf 3825410071)) (node (lf 12819292335) (lf 1026920777309929524) (lf 12819292335) (lf 12819292335)) (node (lf 1892579) (lf 138003608715290) (lf 1892579) (lf 1892579)) (node (lf 3490079) (lf 8117504222524730900500) (lf 3490079) (lf 3490079))) (node (node (lf 1319057) (lf 1117012563281772634) (lf 1319057) (lf 1319057)) (node (lf 14564335817) (lf 8486529194683838267446) (lf 14564335817) (lf 14564335817)) (node (lf 909421) (lf 936853182742134846) (lf 909421) (lf 909421)) (node (lf 3539279) (lf 8560009910810986151962) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1171591) (lf 100064484048940) (lf 7674638258362913259556) (lf 1171591)) (node (lf 34637904994343) (lf 123151745187884) (lf 34637904994343) (lf 34637904994343)) (node (lf 1008921229187940496) (lf 1080983765658763354) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 974931) (lf 999903580276637708) (lf 974931) (lf 974931))) (node (node (lf 95667109314694) (lf 8926117940) (lf 999907981276004408) (lf 95667109314694)) (node (lf 101717107859607) (lf 8264961095818015064110) (lf 101717107859607) (lf 101717107859607)) (node (lf 1126021967399051418) (lf 936826794463068174) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 1711436585663037532) (lf 8560081961807954444302) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 14563942553) (lf 1035940073541779532) (lf 14563942553) (lf 14563942553)) (node (lf 4765294659) (lf 8322138164) (lf 4765294659) (lf 4765294659)) (node (lf 8707908163813707907236) (lf 16845635616) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3522861) (lf 6789122477532624715798) (lf 3522861) (lf 3522861))) (node (node (lf 88253503491431971867082756) (lf 1080987063388209159) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 51132727140427) (lf 1117004865827618892) (lf 51132727140427) (lf 51132727140427)) (node (lf 1958059) (lf 1044959921408114758) (lf 1958059) (lf 1958059)) (node (lf 3539291) (lf 999903581216161818) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1187975) (lf 131950455947308) (lf 8117504231320823922724) (lf 1187975)) (node (lf 131404458745999) (lf 981896874993221676) (lf 131404458745999) (lf 131404458745999)) (node (lf 120960776175764) (lf 1117015861212676192) (lf 120960776175764) (lf 120960776175764)) (node (lf 1126035163149254834) (lf 120955675049996) (lf 1126035163149254834) (lf 1126035163149254834))) (node (node (lf 11879456909) (lf 131950455947316) (lf 999913479236878398) (lf 11879456909)) (node (lf 31339772813337) (lf 1116988373153202222) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101305037) (lf 1022425976996937748) (lf 15101305037) (lf 15101305037)) (node (lf 9408965512754617893054) (lf 999920073085517838) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14832328845) (lf 119855693643854) (lf 14832328845) (lf 14832328845)) (node (lf 13758963909) (lf 1080990361923141684) (lf 13758963909) (lf 13758963909)) (node (lf 8781695141208057757862) (lf 1022421580158320678) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3473719) (lf 999895884366217238) (lf 3473719) (lf 3473719))) (node (node (lf 100617059360931) (lf 1117018059967332359) (lf 100617059360931) (lf 100617059360931)) (node (lf 114912724082885) (lf 9150611993433217990732) (lf 114912724082885) (lf 114912724082885)) (node (lf 8389500973) (lf 1044959922884509788) (lf 8389500973) (lf 8389500973)) (node (lf 3457383) (lf 1044957169676255258) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 7674674284960909033504) (lf 1204357)) (node (lf 11342766245) (lf 1144046255673950320) (lf 11342766245) (lf 11342766245)) (node (lf 12322920480632667160590) (lf 1144037459110920270) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 17114718439) (lf 5903651734897633214476) (lf 17114718439) (lf 17114718439))) (node (node (lf 1812062219) (lf 1008901982968873006) (lf 118758396592166) (lf 1812062219)) (node (lf 16174686377) (lf 1080987063388209196) (lf 16174686377) (lf 16174686377)) (node (lf 1549304248486395928) (lf 1022395190134030348) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 16712130743) (lf 5903651735997144842254) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182836929063844724740) (lf 1026920777309929477) (lf 120959567364166) (lf 10182836929063844724740)) (node (lf 1414164371210584090) (lf 1035923580129165358) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 123709622460577) (lf 15234940950) (lf 123709622460577) (lf 123709622460577)) (node (lf 3211535) (lf 8117306064141126238228) (lf 3211535) (lf 3211535))) (node (node (lf 4228079639) (lf 139646903238734) (lf 4228079639) (lf 4228079639)) (node (lf 5973286981) (lf 1144014369366589494) (lf 5973286981) (lf 5973286981)) (node (lf 136905372803301) (lf 15235153968) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227975) (lf 120956346138646) (lf 3227975) (lf 3227975)))) (node (node (node (lf 172037) (lf 3473791) (lf 999913477223612448) (lf 172037)) (node (lf 11745452195) (lf 95662746484780) (lf 11745452195) (lf 11745452195)) (node (lf 101553901283135817486237712) (lf 9150593986731289870426) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132506789224625) (lf 999889286625263628) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 9887797121270329483268) (lf 1144009971319816197) (lf 108863462883376) (lf 9887797121270329483268)) (node (lf 1499191) (lf 136347764326444) (lf 1499191) (lf 1499191)) (node (lf 136904298930329) (lf 15234859020) (lf 136904298930329) (lf 136904298930329)) (node (lf 136905641238745) (lf 6125057700878335901710) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 5972893717) (lf 1144014369970962486) (lf 5972893717) (lf 5972893717)) (node (lf 139650796011694) (lf 1144014369366392884) (lf 139650796011694) (lf 139650796011694)) (node (lf 57731139018789) (lf 1022407286104293408) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277089) (lf 120956211920916) (lf 3277089) (lf 3277089))) (node (node (lf 15100813457) (lf 119855693922394) (lf 15100813457) (lf 15100813457)) (node (lf 1663051) (lf 9371972910223507357750) (lf 1663051) (lf 1663051)) (node (lf 909355) (lf 12751495230) (lf 909355) (lf 909355)) (node (lf 3260753) (lf 7674593216869081333786) (lf 3260753) (lf 3260753)))) (node (node (node (lf 139271) (lf 9060335660) (lf 7674674287159932289060) (lf 139271)) (node (lf 91277957943850287122169894) (lf 136347495333932) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8855446076609772716176) (lf 1144034160576266330) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 679987) (lf 8560172032700990390284) (lf 679987) (lf 679987))) (node (node (lf 3288473615) (lf 119852807651335) (lf 114361557975096) (lf 3288473615)) (node (lf 100617327796375) (lf 9150404811357684154414) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555817037) (lf 124809469083662) (lf 53332555817037) (lf 53332555817037)) (node (lf 1711436585663037532) (lf 8560117990604973473806) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 745499) (lf 1117004865827602437) (lf 745499) (lf 745499)) (node (lf 13624713411) (lf 1117012562409111604) (lf 13624713411) (lf 13624713411)) (node (lf 57731273252903) (lf 1022421580024102948) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211569) (lf 7674566193072293806102) (lf 3211569) (lf 3211569))) (node (node (lf 1026913085091496068) (lf 123154363023456) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 51132727140421) (lf 8855419052257054507084) (lf 51132727140421) (lf 51132727140421)) (node (lf 2056363) (lf 1022438075651555408) (lf 2056363) (lf 2056363)) (node (lf 3440993) (lf 7674737332057157451802) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1187973) (lf 8321859589) (lf 118758262374436) (lf 1187973)) (node (lf 8781505959783715651726) (lf 112158508154924) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14967054535) (lf 9371981942711529554020) (lf 14967054535) (lf 14967054535)) (node (lf 8121131061) (lf 6789068429939049660430) (lf 8121131061) (lf 8121131061))) (node (node (lf 14027202705) (lf 8321925125) (lf 120959030493246) (lf 14027202705)) (node (lf 11511025036863824265240) (lf 9150566940944269787182) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 17114603743) (lf 1044959918052671508) (lf 17114603743) (lf 17114603743)) (node (lf 3514795) (lf 5903633724897170210836) (lf 3514795) (lf 3514795))) (node (node (lf 14832378005) (lf 123154228576334) (lf 14832378005) (lf 14832378005)) (node (lf 8412634141899923931268) (lf 1117024657037197364) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454243941) (lf 1022431475763118118) (lf 62129454243941) (lf 62129454243941)) (node (lf 3277113) (lf 7231979443291280621590) (lf 3277113) (lf 3277113))) (node (node (lf 6715398561535624495238) (lf 125353386279012) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 114912724033677) (lf 9150621000632472748108) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676941) (lf 1859806) (lf 15906676941) (lf 15906676941)) (node (lf 3391851) (lf 6789140497428692369440) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 101165807632416) (lf 1204359)) (node (lf 11879653541) (lf 136348368339064) (lf 11879653541) (lf 11879653541)) (node (lf 44535523155985) (lf 1117019159478976590) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129722695729) (lf 84671790792716) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11476770955) (lf 1026916381478387758) (lf 7010591507102250238000) (lf 11476770955)) (node (lf 3691421747) (lf 1035953265466703916) (lf 3691421747) (lf 3691421747)) (node (lf 2040025) (lf 1022405085738827788) (lf 2040025) (lf 2040025)) (node (lf 2023655) (lf 8117261024846317568014) (lf 2023655) (lf 2023655))) (node (node (lf 1237015) (lf 1080963973643681797) (lf 118761215164496) (lf 1237015)) (node (lf 8523341879) (lf 9372026949020989390894) (lf 8523341879) (lf 8523341879)) (node (lf 1013431976714698912) (lf 1022408385213284378) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3195157) (lf 8117396136133673811988) (lf 3195157) (lf 3195157))) (node (node (lf 1288063580436086798) (lf 1008926169741606919) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 7047159881) (lf 9150566945342316298294) (lf 7047159881) (lf 7047159881)) (node (lf 136905372803273) (lf 936849884207251512) (lf 136905372803273) (lf 136905372803273)) (node (lf 3375437) (lf 6493974574551758274586) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1220741) (lf 100064484048903) (lf 118757993938976) (lf 1220741)) (node (lf 26941055082509) (lf 1035923578652311596) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085556937) (lf 8855464095949909688410) (lf 123709085556937) (lf 123709085556937)) (node (lf 1085498367919390896) (lf 7674638245168773726220) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1171471) (lf 100059182432261) (lf 118759067680816) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 95662746533934) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1558296054712647754) (lf 1022401787338113038) (lf 1558296054712647754) (lf 1558296054712647754)) (node (lf 1121531563521933496) (lf 8560027918612425900046) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10268893333) (lf 1008918473160097797) (lf 10268893333) (lf 10268893333)) (node (lf 12819308721) (lf 1117004865827602484) (lf 12819308721) (lf 12819308721)) (node (lf 107598678076771388835266596) (lf 1022421579755667488) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309861) (lf 6493947550754970746902) (lf 3309861) (lf 3309861))) (node (node (lf 11208532131) (lf 1144034161180262490) (lf 11208532131) (lf 11208532131)) (node (lf 99739700883462732043010058) (lf 9150666024534118629430) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1958125) (lf 1044959921273897028) (lf 1958125) (lf 1958125)) (node (lf 3227993) (lf 96767358402586) (lf 3227993) (lf 3227993)))) (node (node (node (lf 204805) (lf 123151745122311) (lf 999903581887250468) (lf 204805)) (node (lf 105015240155303) (lf 100060793061420) (lf 105015240155303) (lf 105015240155303)) (node (lf 14832836757) (lf 9371972933313251541088) (lf 14832836757) (lf 14832836757)) (node (lf 2007267) (lf 108861046964236) (lf 2007267) (lf 2007267))) (node (node (lf 5435957261) (lf 123154362794036) (lf 120958627840056) (lf 5435957261)) (node (lf 7010591510958326464662) (lf 8043699246124900122670) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305051) (lf 1022399588717477908) (lf 15101305051) (lf 15101305051)) (node (lf 210015244697662) (lf 7674728318260832927758) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 10805797013) (lf 112159112527948) (lf 10805797013) (lf 10805797013)) (node (lf 55530505183301) (lf 1080987063388209204) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214782563297027211302) (lf 936838889090973732) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3375413) (lf 8560009908611962896406) (lf 3375413) (lf 3375413))) (node (node (lf 1368103) (lf 1035953267547095140) (lf 1368103) (lf 1368103)) (node (lf 59928551661581) (lf 8412724216084984234060) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584194661) (lf 15235416144) (lf 7584194661) (lf 7584194661)) (node (lf 3391845) (lf 7969930273233320935450) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1253521) (lf 139646903238700) (lf 14899511332) (lf 1253521)) (node (lf 26941189365777) (lf 125351037091884) (lf 26941189365777) (lf 26941189365777)) (node (lf 16577667223) (lf 9372063007504822370404) (lf 16577667223) (lf 16577667223)) (node (lf 16712114405) (lf 81373390077966) (lf 16712114405) (lf 16712114405))) (node (node (lf 1812111379) (lf 139646432870405) (lf 108864805060676) (lf 1812111379)) (node (lf 12416639129) (lf 8486511175887282241582) (lf 12416639129) (lf 12416639129)) (node (lf 53332555800657) (lf 1022405086409916438) (lf 53332555800657) (lf 53332555800657)) (node (lf 3211529) (lf 6789095454835348815892) (lf 3211529) (lf 3211529))) (node (node (lf 1220749) (lf 125353386082382) (lf 1220749) (lf 1220749)) (node (lf 12027628456416746422278) (lf 1144050653250650164) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 66527500755017) (lf 1044959919260631078) (lf 66527500755017) (lf 66527500755017)) (node (lf 3440955) (lf 8560145016600784257046) (lf 3440955) (lf 3440955))) (node (node (lf 8486322024707295297670) (lf 1080990363332509798) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8707854109071898132676) (lf 1117004866096398412) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523751535) (lf 6493893502061884063756) (lf 8523751535) (lf 8523751535)) (node (lf 3285391) (lf 999889287967440928) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p31989 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22c225844708a6047c3be876b1702462c5b9477d955a462c55d445385d61b2493685eb0ed62e045b9868b08a51dae0e683391ab1114e937823108a60afc3b588250efa0c3a229c6cb0d922e845e48bab1712181437184d70776114a937c2a105462cd2936caad14d62aec34682a30c0a1b8c15f88350edb20643b6526b8cfa203640c880d0cb11d864128760a4cf20443df4715903a1c526b8d24b249a198c32e849f0d820c246b8518b8d16181424783790dc6474c2ad4d718b42198c6b882950116465c028848e9ae31634331865d0d82499c180833f247e462c50388b5125e0c8c6b852698fde1e02933c6c914620c2491f52658956022a931c31b179149863d9925f903e1c2a92ec0f30115495618f925186462b62925c5cb0c761974331924a9ae307846b8524d8cc6172c32e859f0c720ebc35e524581ea022a607cc0f231f197433192489a6b12ac36049a5934a268c0454cfb938627140454c31a2ae1daa607d24d181e30c41a28d98986308141058d8303ae35a2607d2550d7637b42c6859f0452493492285d70b960ce41a3834506120c046dd8d4f0c7e366409d80e119f637cc2808c0f231e30c46c18273049e227a618c6c90612493c8bd925106462282607c6cb0d92111c2258c0f18be2f7c8ee8c3099f7172c31f818319f600dc6f6865d08e6010c1f9837706aa374c0b8804d072234d403580ff0e071c0c08a87ff0e4546be03591af0f81495e92b8700a4b70e6c09d8505093210f492cc7bf24af20443da52558b96494e1a2863aa4a3175c2e5919f0116013c13d473d90221cf2927c9fb13fa022a926c6630b9619742cb863b24970d1435f52458cc619749229249893e1b02923c33b0c7d491619c86c919020c946dd524382a2022a920c293069948fe14c8297011548f61188312a477185413b523986261e1426352378546055c8b384c10f0b1e143c487cea46b1b2434c86170dd1460618f918088a7114c3fb52338fb61eb2918c7890f091dbe3b787ef90121fba917c31f238548b6151831d061d48ae417877b24531b74328830ea44f0c941875225906220bc36d5223864a4552910d1771041487e313827d04e548760ab84c2a43720943ea47a5904220c43d252198d16181436d52178ba213428e8c7d923a1485607580c8a42710b428551e589060ba23fbc7c70fee4792908c1e104b5483e1e184e509a148368d7806aa4171cd43bac8110ee9482611185aaa40f1fdc41287a6a40b1f0c3bcc7d10ef1480e2ff86daa403185431f47f98ff216f28ffc6130dcd47f630a8272a3f71a6c37346f38de6208a8e3c3bb0bda471a37dc6fb10421b428fcc37507fd1f1641887c4a3a3130c26085b523a147de30586e0a3031a3436f47d9905e20cc37d86f310421f1c8c046f78dee1f628fac5ef23da1b6a8f9c6cf23e31d548f7c68b0c0a1b728f6c7550da947ae19a86e8a3d3087410b854ca3cf14bc29981f8a3cb12fc32985bc8feb1bec3fa85bca3c71b5c8f0c5bd104220c43fa47cd8dee1f328efc4b1011547762f684db23af475c36788210df61f144179168a3af0ef430586450c921b6c8eb84bea3b720943e351d9878a0f0401851d788a61f1a8eac5770ab9474e8e28834a3a3193c36d51cf8a6214cc01847a190121e828e6c6272397208c4128802a39344f440051c790661bcc3e3882f0df6208426d86cf0c9212fa3aad1b7105d1bd629491468abf14a43be87810de61bd43a887eb0ff2096c2af840d0b791be637c8754a38b20643f65145a28a16f28e1c2a3061d47062d985bb0c52093420951bf846646f61518316a377051409351b98f8a46de41888208ea720243a951b58ea6202441b51b383ee18640fd51b185f201ac3bb91af8ffe1c0a8d6c3550711075e020821703ad46ae40f87328213042433751a98d46049a89cc6a12271469e1d18450a34b199c24451a388f219ba8d0c52f0ace176a0ebc1bf03ad467e029821b0115467626585daa3370f0c2ed5199874611528cbc055074e022a8cad0490c4640e28c9c52f0d921a64337518d80a646328c8c21700a606fc0fd518f80a6086c8c6c1fb0032022a8c5c053043207f23c9c81d0f254626364869122fd461e21f808aa30b460c26183110f8a192c37d88210dad460e3bd87830df61bdc41087cd2303130426186490b621b5a8bfc61b06661ba28bec321018606728bdc3070612022a8bcc68d06561b8a8bbc8310ef545d68ac86dca2e7459428344538de620ca226c44d0106114a8b8c3230c1a08cc37091590625453e293867d0bd6453a8b7c52d0a9545b6351866ea2d71b2c1e184d0a2d3182c1de86db0c9e12fa8b3c157062d459689e87d2a2c714b41ba8552a2c319ec8afc5ef0da12aa66438325190e321455488210df61dec417915d8dbe1b843288b6f8b6e0c3a554caa90cf62dba554c6d10bde2aa28aad1550df620848a6877d0de6456e41986df0dc219142d786d0a29b0c44325914ca2b320cc8abc8250ef945563bd882f22a70c4432886dea2a30a84187514f839a14fa8a6c3130b661b428a5c7c50f8e1bec379882110661b3c2d786daa293055c11984c10cae0c5a8a3c6dd0b7a20cc8a2c8250fed450e33985ed0da145061518314a27f055c189513d906220ba89dc6f7107144e6297861903ea15ca89bc69d0ddd169611982311481168e2d180890b49) (ReplayFast.packedGroup 6 0x1a3c947406d88a6032c021854b00da4a0441f888511c624042f38679251308cc945483f88a601b494080cb0086152c33d883f0bde4a2444f89fb045e4a2e1919290a513114c065806d107e0734940928b11720c94944528b864201040e69060907f20fc424521ba436208a41fc321251501b606580430a9601b400c807b063220fc15b81f724964a3444288e311d2179c11982a3061e078434786090abe233a946c0cb107e4a342f7829f0cf60c6401f804304620c3c3bd883110421b5c26a8eb6a51f07842ae483f8632010c2a5928f0bde20fc44288e3118208bc33c833112024a4630687e2907f17bc18c80430a9600cc352867b2522246441f888704660a848a88527039a1dec41887dd0e921d7c29d853f04820abc15a8213073209fc94ac13523614a4618c80430a964a4444f9293a2a21dec418882122c14a4634b867b0bde0c640e682a104620c3c3bd88310d024a1a93bc03f008649da947c84d251b0c64945c67b0086152c424886322a2179c37a528980824182943c5270fba1d7c29d82af0aea0bac35f52858cf24a0e2f386d0a49714bc92552818d2247d293fc5270fba1d2429d82410aea09f431d527d8eca1d36404874ca4f7073482e5277895e11ba939c03d0086110c204515184664542925c58d0d2636aa915c58d244f184431d51b7842a46c23f1c6d1236e48aa3d5c8090f551bee264815c8deb1bec3bd40cb8196163450285750086152c4fa87e30c2a21e41499189145a1bd447c86050d1617ac293867d0a761f74418877b0fd249cc2ae81df04e608b415092268fc71f8c065858d140a15d4021854b13ea149c4598609249649dc495868f03c215743f488310fba15d4021854b13ea149c47c867d0a7617ac43c5279855219ba93bc8f906021a5c459807b00da032c2c6801903f2492c2ba80430a9627d4293867d067a0b8414e823310f217ac29d87dd10621dec190830ea4eb08cc18d830e9d6f1a0423a47e3819615d4021854b13ea149c75b88790bd60a4c8c48a2d11f219f40e6853b0fba1f8c41888090ef61d94939834d05d60c0493782aea4e70cbc4959271846248ba936c2af24cb1f8c40487649d6f22cc92588f90196163450286090aea010c2a589f50a4e00fc33e8eb712561a3c0f0855d0fd220c43ee853b0bd2257c34084f108e93ade021854b13ea19f406585750a4e0c04932834d10f20c642f5822f0a760a8475b87e6a4cb19f4293827d10f217ac117853b0fc220643a58240a4bb1f8440c874aa4af173c31f52518ea61e02065c0cb0082359c06580430a9627d46e085371bf549361018d7e9ba7374c03540cb8d02032a925c8f90086152c4fa81cd10f147d630986e8a09720c43bd830e9d6f48c41874dab8c2215b2065c453019628b434886130d7e18ec19f86e88197032c4c84cb9807e010c2398475092613542834c0f8d2a1fde25286bc8197032c194c615052618ea065c0430a9627d4036801900f621e40658a050d2618442b686bf060207da065c07b00da00642aa81f900fa006c1c485eb116608bc00a8077019601043f6892b06521bd60e688f886531a2c305832903c23adc825840d0de91fb618086970d7d152e296854a8f531fb440c87a88a9719fc2cb854a88a7114c01e8043249616342ba8c0f249a1b2c36485d70baa172c6d584190c6e47d420384d50fee494465c887ea4a3179c3658cb910aa475c42c47f78a4e26dc5168a0510f22644118868b0c0a17ac1de87f7104a1e9c3f588330826157437180bf04aa077c13a88b2a3eb00fc021865d228e01dc2274dc3893e122265cc03d008232e26b4c8090fc532e66cc8d69047e32e26d5c453007e00f4021924b0b1a303c36586c90baa172c32e863f080636ac23a84d51b86259c4a688510d1618148fa4dc3807a010c6e15147895e11ca6e1cde11b860f6465c4dab8a4e26dc5168a0512be1a2c30282930bd20eec43c88b304620c8c8a34d358c0a156a380c8110e0201aa335c43b0cc7495c03544998fc220644134453981e492c22984990cd6172c31f924d0cc6197414c923f22f634d212fc25f03f11ca640e87289b0712dc0454911829a4972335c5e70cd61aec928466b80a6014436586c90cd6198c32e86c105ca244468c8d83057636aa6c1c0531b052446488890b094a24dc48a8d5989b2475a24cd24b249a1264331865d1ab21b04928917a8e071c0c03552518cc646ae0288055091d37b63de871f903e1c7a24cd24d181e492c2298d590c6e16342ba86a500de034407880f501da1262367c4db17d1126633c85e70a4e36646f68d4f1972337409d8035011e011c24c86cf105220243f1853b0a72082c11f839700d602c46e9d25f0dfd12666f6813b0cba1354280846d235a374c1c884990f7f1efc408918f8e6a06a26accd59089637e436586c909f5356635d86370b4235626b8c2bb1115356693285cb009e175c029827500a2198c33582e51b56366468c8cdd1b060aec128888a88a7114c8c7477d8eea1d62385d1ab0e151dae225808a88a7172c6b8863f249a114c180876b0632175c2e5877d04ee03b48bd477d8d921df418f831b16491df6364925117911dae18c86c90cd6198c028805314620ba418f892e88a7492c35d85cb1ae218fc2c685a10aea303c9268309060214d40ee845310f61dac47e44538a6a077429386c90cc6)) (q (ReplayFast.packedGroup 6 0x1384266482f905e4af427b914917814af656a8b9301863bcc06680cf01d200940519047024e48de7f881891f3545268a38bbf0ce62ee4343882f15aa18242948ba7246e2ec42d185e70af244d427c8b93173a030c26c83bd1dea1b5c066882901d61fbc8a487e0a46f20bc91b8ba70d362b5437391250b7e17345c980c308363bcc5c380cd01ce0dd420152378d062ee456a8609228e2efc3398ba7105e2e4c06184f9173a1364960852d0d361b2433792bd22de46b495f9237091d4b062ee85f70dae2e1c41487ab23194afe1ba845b170e106c89152bd95aa2e4c06185ab0102088c0668eeb08362e1c2fb9162a5773ad40c88e94a5733bcc0618b92a56f087c0ee5287844e169a92dc3bd097d48de0868126a3d71a6c27b84a509123d6c1c4802d024d47060858126a37f19cc368482f905e2f028dac6ff0eba0a328a4c55d0492431a88ac5ed09ba47ca84bc4f309993abe33f85a69a6b08cc18b4911843e0752418c18f2065209611385aa903f03ac066481d845e1f8240cd0970aae445240bd0e10d5244b2408c5790d55203e33e92868abf183c2af466b809a19aa405c60f238120261909148900f0c7491b47ff864e46d23fec0e324b51eb629487ac8ff71b2c75747f98d9247aa3f9c5291a69097e029825e8fe3089448847e9863646fa29cc5270a71156e294855a83a300e40e841cf8072073a1b1c03b06c50d8601d836086cb00ec1b240b5806a02d2058c035016102ce01a80b2816f00d405b41218092048208bc037022d031602380c483cb012c0f241e78096079a0f1c04b03c5046601b811886cf00ec1b341e9809607a208ac03702290e06026838086ff01341bf4383809a0e0a2aec5290ab91f7e41287de8e0f20c438347db90621fa23b4c8310ed11e3e3ff878e8e8b1ffc3a2470f8ffe1c3a3dbc7ff0fe11d6e3ff875a8f331ffc3db47978ffe1e623c6c8110f191d0e40887428e432044390478990221e5a3b8c7890ee11d9e3c487668e9f1e243a747a38fb61e8a397c7db0e5d1f8640487f8837b20240de47d19012201a3dcc819102d1d8e40c87628f0f20643f043bf8f0e0efa3c8c7870f211e763c387b88f371e1c3cd478b8fa21fca3aec7d10eb91d1e3e887468e7f1f4439f4013903e004a3a0c81f0f151cee40e87408cb3203c32c4707901619622dec7fd0b791c163fd85bc877f1e741df41bd8e7606f2035c70700d51bfe382806a8dfb1bfc03546f18dfa01aa009c6f100254ad641d86dca3ab17f429491d4a53f0c940ab83110cae0c4c2dd86510b6e1b743e3c833104a1f1c263453b8a4e14ea29ec5270a7914fe293853ea53b015494e5299809e4a628ddc05123754a063649280a3eb1b248fa5215809e48526d5c52f1b5549ce2fa9272a3ff1b248ff51fb8d9247ea8d4c051235146ce02991b2a3d314b48f451ad80aa46b28bfc6c922fd07de02981f683f3014c0fc41fb80a607ea0ffc05303fd0e2602a83888dd71b2437546e98d921ba2376c6c90dd91b9e36486e68ddf1b2437751378d9244da0fec05303f9133e36584ce89a71b2c26944cd8d961332268c6cb09a1072629981c886b714c41ad40cf809e033a2b9c52f0ae5033602780cc818f013c06340c9809e032205ec03d0179049e02881268a9b14b42a645518a5a15422b8c52f0ae115be297856e8adb14bc2b6456b8a5e15aa0eac04103a9077602081dc83b301040ec41db8082076a1bbc04306ed153e296854e8aa714b42a95249809e4a7a907c6cb241d21a602088688a9717cc2a552178d96485a8f3c05323cd481e90385bc905f2ee456a8bc3249220bc41888212567299c8b08b30a4930cb492452b18bda2e1a335c0e50cd54abe34086be8ef72084418877b22a14ab6928825a8cd70e3c33552aba0263efc0c58ed0a553029c2ed4823904a208c36852a79f7240140c58ec8a54b3bd40c58ff2a54707842bd909ca543431c85f86a9214944ee3378111015b174c2e880ad239d1eb6302855c8dc7182c20986e322761eb294fc0ed25314a761ac8388a537197c33286bca533029c0645297809e014c13a51b58c1a030c8bc91b504b54a4633f928f8b2e1af2946c5eb039a090293fc05509154926304868b0dc547c6293852918e946361dc841b08250c1676e825121210c0e1828302a28f1a547d5c68124913d6e34a848c8d8f1a048a346c58d8a196c3634d838a4612d46c14eb7828a050c3604eaf8d0219ba181c3030115246e7ff8f1105564072434c07300420762259cfab1eb6065475740cb8d0212cc35e406d88a601b4194858d2312032c021854b10d217bc75b891b11c624644ef89fb046219ec18f928c923701dc03d80790652163403e918d052618542ba9189251e09cc11685d9252e246c460831f2521246e33c85270bde073415091f10a7649fc18f87e11062246c40c877b10161a2c41383150cb21b5c0aa84bb09aa134448752978cf2149c2f789331202282414f868f039a14ec93f87e1106220643bd880b104e450432c86d702aa12ec26a84d113754a3e33c85ef0652163430a918906324a3a75bc06d05260c04197834d02fa00fc0218eb6a52317bc33c928f846247c448088e9251b18143f151f184620734150904b24fd21a603683290b1a032c021854b10d2218c2f3884d0cf6462443f86d1064a47c2427c84f0636212241fc5290c12) (ReplayFast.packedGroup 6 0x162c5d88bc1094a182c5988bb9864a1b82598c8371ad247742f38679170e14e4275835d08d92b560c48f8089470a2427d86990c2e128c0438089070a15ac2b983b315aa07dc0158127091d2b56144882f866648d235bd0392066102c75a44a389462f022caced91dea1aa477644a397262e745d384fb051248d42518bbf0c2e1a6436483bd09b219cc1998ad50c1e030c2ca882f0f4e105c1bc86b70ad520be37986d70bce1a0c5d846b7851215cc10e86830b5916565c98ad50186183c14486b70ad616542b946b789b20ef41bc84170f4e476c90e4595851214bc10e81f7038a19ba254c21d03ed128e5d38b9d077a128c5e082890d02136434c86bd0b162ec42f3867925fa1b5a251c2890c2e1a64364852f08ee15ac2b986b70b2a4b2c8d183b5838a07da144d2d5105e0ed41448bb91662128c2548bc3177e4afc90c88330de62f0433984e1099a14642e283a907460ec48b7865b09114b565c98b9d076a12a495f882f16624bcc5e1482f876a20bc5ce92b1a5ca4af2417cba7076a2ee4417921916622f0a417d2e317811b1e1b0879100d50ed65e0882f05122ee449084f709e6128c5c98bc3173a1a2c90c91dd106e2e1c3f7843f25e62ec4363836f177e168c2bc92e1076920be144849d09522efc3398bb90d0e2e9c0438b930c0e20bc5e184fb243220dc41a88330fde1ee437992d9170e4b5432d9312905f12a45df8673174e0a2404480831772248434d84f9173a1364986882f05d64ac2986c49d0112021c04185a3232e0eb4341930ca6270dbc272846c89530a2449080cb8d2a12a4044808701061a040659197075a4c32988c1b30a450dc62fb837122dd1b1e34a84b50112021c04180cb232e0eb4247930b0d8d4c3e05180c6a61b11cc247930b820a049a984c6f310294c0608592f98286049a7adc6951eb6050c0938489005a0e22144c28917722cc498052bd970e2e9c5c9844d08364492598c6ed17262b5495e80c300fe0334779428985120bac5dc8b3125f22efc34384f709e62e4c5e18b9d243220d43dc930325e62ec297ccb3125f20a22983c1b722f54be627b84f30d2a12945c98bc3173a4bcc97c93058452169a598cbb916624c069808bc2a60719d42bc86aca603486441986f325662f0297fc2290b552cc65d38b3117814ac61de917f15aa030c90e86870c0e1f2c3e487ab0f72463495886ac966313e45ce84d917260ef459892fd90421f1490e4b31966219ec36952fb895e4be634086bca5ef09dc13c823703f54bd63ae86fea5bb47ac26152cf864a45d494f52c385420c42491c0a3019d12ae2fb92ce894f412481f86a9203d0df637f875d05150a261be89230512021425584a7177e16ac40bc81722690df6491828917264b0c5dc8bbf0d0e04a425384f709e62f0c5ce9219106e35a43f792f317624b7433a85790fe60df41bd8bc109e62e7427b8bc309fa47742f384950a721ef43a08360a5a717bc36b52cd89de148a961c4ab05114ae627384cca5634b4c5c34eaf89ca0dd42364923974e0a2409480851772247c49184ab177e16ac75790e1226a205c10a857f029e052c0a290471e723e6c0d380fd0e53048439486f09d5f2ee4144808500fe12ac5df85ab105e2e9c5e1921910661bcc41a87b900fe115427d8bc10d0e19cc96c8b8709ca4b4c89986ab09fe449a417c82f0dda2b5406692b8905f1a6c8bf8b9317722b540fe80cd01863b2476c92c31de912ae34a808509561b1475786c0851320bc9668289228e2efc3768bc31772486441986f3257e2f0433992f5173a138426784cd09360564093929d0915138626a84e125621b5a97acb9325e72f048ee8b8723f313ac1ba849b0d0611b2144d2cd09e60a223e1c5f723f10a265dc92f317862e74966882f228e2efc5c9921910661bcc41a87b9106e1fbc34584fd048e249448f892312424ba45e0867323ba2e1c24d92d30fe61eb435686ab06f6081c09e84950f861f043bc87470eba483417b81e301a245840dd808b0512415411192a0a5e713dc96652f181464852977c0a301914bb637986d6a5d712bc36252e985220a3c04552e790561b5a966c82f17722e9c9669147177e1bb45e1921910661bcc5e0867325c64b645ce8b8725cb0f0c27284cca5c713648e3913109e22e1a970c3790fe54b0626b92c08ddb0ccc30d86eca5bf055c7f352dd977e2ee45d885a30af244ba96dc2a1062d4b365dc8b930c0e4b345e184fb228e2f045df8ba7243220cc37988350f7220dc3f78d690d1619cc96c8b8725a64b54272865b08f211b41ae83751762179c29c52d989ba4b5e2f686d6a5ab483c969855b0d560de424991c1091d4b4e2ba857917624b462fb8683259f0dd48b752cd905e4b2e34d917ea57f2efc5dc8bb10b4615e489a51eba3721b5a417d1eb105e106456a8bb91726030c95f8bc3258e13dc77952c781da03328f5d1eb258e20ba964c18b0a154b1e5df8ad5177211545c9808101da030c0fe85ab1db23b2477a8ef325871aa42ab8eed08ee3b928f5c82f08322b545dc92c323d62f0c95f8b92a5871a94961882ea58b1bdc28352c3974e10645dc8ad50c12247c49184551726020406880f501ee03b406181fd1d6a3b4476c8ec9034a093c10891b106f6105459887a722ae4542960c3bb097d4afe196868b01861b8c1db83bd07722e745c384f32293))) (q (q (ReplayFast.packedGroup 6 0x136436b8829104220ac3d587c50dee104c96484c2a8671f342f092e68ddf13e4377543190521f44312518f8e02463aa17c3b9081d50b62c086aaa85720d43dc86aaa2c71a0c8b1542989e6133a492c4f31249509e06e82870162497c3ab53ffa7fe1aaa5b7cb6f0db920163dc8804a84b1a7c2b554238b12184431c54218c2647ea32cc7e10cb1507e11181dca83b0eb41bb541b8b161b0aa0cc5ff0bc610b4312541784620c3aa0ac57504fa189aa09c57525a150460df81f6a81f0f0c1e38376a81b05548aa540b89e61222a04c54708e5501e3ef8802a80b13c49fb54038b0214e2a00c6730cf62b129ffc7df10294ff633d86d0a7f7155c89953f9853a055418b53f786ea11d28e4d1c90c494fd62d0806d01154fce15581cea7e3043433753378c3209ca201c5bf0b9a100a204c5a7266e16b2200c4090b8a10029f7c11705ee4fb63bc87248e4f0e341a781150e4e0d829f5c00501654f160a1821b059e0c2a3dfc0db006a012407e870280d308a40a886bb2789018e034806700c61efc24a53c7875a17d49e353e98be616a29f3c5150c7d4f961a783609f1301340248f88a7c7185c377488991760c7c44453e18a0a44b29efc3610f221c4a40cc819225d4f760788454a7b7196c23853d98b7e173420247278f221c9a9ebc62322694f56044808108a90d8e2bb8362a7a71aec2d553a18bc24e829e8c3930e014f3e350861903ea15b2173c053027e041404581eb024d0b7e173866705bd4f3611483b30d7616b29e5c4610cdd4f2601480bca78f15041bb53c5854a0c2a9e1c0e727354f06087866ea77f03f408a53bd8a8a07629ddc5470b594ee616882c70cdd4ede16b866ea76b1cfc38853b3a6ee04529d8c0ff02294ebe38f8114a75b1cfc39253ab811e03129d4c09b01ce03229d3c66d0cca0b929d2c6dd27474564187421f843e07629d0d1cd0dad4e7e11081d8a73b1a5c170533189b24cc2672c037007233929cdc09b01794e663dc86aca72f126429c539581ae0354804443981c603647524433840a07a2032c43300ca10e29c9c39b1bb54e461018592a71f371c6bc85571bd1474e34591ef23a61fca9c6c68b23de4c0c9c5c7b910694e260dd81cea70f13c42385385808600f420153838d1a4d0a9c0c6e122ca142a3ffc1e10ffd4dfe2f786d4a6fb03a4066472b822e1c7c3954ea9832a3aa29bdc76305614de633986d2a6ef1c3c3915373a41a4dca9bac6850dbd4dce3e0849685d307d417453718bda1b529b7c29f057d4db6117932aa6d720e441586e10dbe16bc32286d6a6d308cc89f53678d0a4d0a9b2c3b30b594d8e0e6867d0a754d868ab9166a6bf0cb436f5153864a454a9aec32d0c1a1b823fcc69d0c361fe29adc68710194d6615281f8a6af0c841199166a6ab0c048a353538b661b5a05bc0db016d4d460ab8314a69f0734157534d8d020c04360534b8bce17bc55047f78d221fda9a4c3bd0c1e105a9a3c6170ae54d1606183b904b61be42de53438dae1d5436f53418d3e19ba99fc67b25a54cf60618ef312463fc27add147093e032c7ad533b8d221baa99cc09b00612e7630d8b9ca66f1a4c2b953358c1645e28f5c5ed23d54cce09f81268edf1a3c0f0883f0ede0af2998c7d90dbd032e03e80ca903b183c40e532f863a0a8c0ab83170b764872996c23124594cae061860f04b13dee0c4818d1ef54ca6061860f23194c9e33992d8a64b0ef406193238c1e104a990c2a306214c7e8c18310a63b0ef490e531b8d060e841bb52e388e211bc3418376a57b0da4236477d8efa0a32958c141024d2e7619986ee970f182c8fb841b170e46325c9c23105420c525c3c1930a15198e0e282a88b27198c21b44e18bce19e436b43b5814a033a144c59309c20a241da931717864ac45ce8bc1124a2e1c3408b93177e182c34292bc8b272f049588b9d05120ed498b8bc30b262efc34284e1172624943058b87257b1b6c41986f322854ac65e08b9309c20a241da9317178647745c384eb0366452624d851c924b0f0c8a44593851213841da86930b26249449084af0d824c1c5d3c4ed0a3913865e083b505124c5c5e18ba709c22e4a5d3cba7076a4ac25d3c289076a2e745d3931717862e4c95e860b17824b8c26c91d70db6179c3428bb1177e12ae2c584aaa62f1a6430b86e68a13063428452f38aea1af2941c57506f215aa1dacb9325e62f0c1da8bc109c319c430586810d062efc5d886850bce128e95986da876b2f04251931717264bcc5e1860b076a2efc34286db10661bcc33984e125062ec2270cbbf0ce6138498c9143170d4c661e185f706ea3abc28883fea62f2e4c9798bc3076a2efc2518ba71782182c34286db10661bcc33992d9170e4c56907931382aa488a8f4c4930d550ed6144869309461b2c297866f076a2f045d882890d26127c35e857523d14ace3aa86d0a3d319e42f392b3105235a429c835d09ce11b25dcc821227a2ee21dac6930b161af423b856b0ae216fc30c91e907694c360e181d4a5fb0de42b952f389f2128a970c2a125a94b1626e92d908364b1441552d58da2488418852bf8c2e1a642b9856b043a16b2598c1b10a45164e25a85930d79128e2518b93173a13dc5e1860b16622efc34286db10661bcc9798bb10cea4bcc5d8928317812cc634084a3094a2e4c27b8bc305121a7c5ce86bd0aea) (ReplayFast.packedGroup 6 0x539a922c0512489045e09a8116a7e704cc08a53d3841a4fca9a6c22927a54c0e34393028a571a5c9a641bd8a5606f2a6bc3b129ad4ef611193bc86ff039c1bf53bb84464eeaa51c2292945513e28b944ea807177ca0154238be6508a9d5c0d327554e5606c93948873039421c44ab8cfe12aa9a5c5e126953abe3418eae8f5b1a2c3d647f38d161fca12fc21904bd504610b94108ad3011c2b453e38d324f8a229c5c308a546b61d091aca2eb0c7c8ba922eaa231a64254550fa56650e2a86d231105a1b4aa85c69123fd54262cc8370aa0f1e1418a55058b5e16cc9d255038d4215caa80c61727c6120c2b951e5a27207d48f25243844a490a9e4d3c906ed53fe3418550a9fb11ac33754fb8d3e15c2a7cc04902621c02a7bc67f0a9953d611c826d255153ce07692eea9e30854a77c13d0e0153b601d878d0e02002c1b054eb81d64c3aa74c61d0519539e15581188e171c2c0d454e5879a113aa71d2bf0b4553862a3941ea9bf1c849d854dd815602a42ed54db8d0652d2a6cc0f508ad535e31b8824a9ab03b422754d38bea176a98dd3db08e211bc98d848ea48b0504922544ba8960d82a68c69b23e90f8e1dc83e2a99f472c314427987460e22138c2790b9e09c2a66c64d0b79532e29485fd0fe953265838bad2272319aa61c83b0dc10676a61819ca98f03a497754c589f21332a61c72f1071530621280c31dd552fe2f093fca97b19cc25153bf82564efaa5dc1430596049aa5cc0e3231d52de92f9498a96b17cc2a654b3811e52ca8b1c5f722c507a612a81e8a967034c05954b18bee1532a57c3a5011552b6026918ea957187422641e98aae07a26e9c09101be374ca4d54a9888e0ddaa53d3090d5d529607680c8a813528c0ec93bd28114ebe24b93af0f79512ea258494a947054435d830aa36707ec8d9856aa94315941d38388a93f0fdc227549d8ff2186c91a93b704e5526e06f83d90165526604880b2a92f08a4045549589ce1342a49c0e9019152462cb85f30c75523e0a8919e85b70b5416d866e859b1ccc0d442c5859a0b14337548d8446465aa45c69d0dd54f4602693d0a913070c1545487802a007404553eda7da0462008c011001a0f749ef80b2a90b0f74059544f875e513a9dac04d069e1b1a9cdc2290b51028609993b0813f027c05085daa71300dc0d487330e6a1c7c3cac701000e0452381c217288d0fee01b870286ff0fec9cd4265871a0d3c1bf83610e821e5212ec25d04ca176a05ac0b5276a4e2208bc0ff0556045aa41c085010e15942d55481874e159494e53bb875a4eeaa3fc54503ad1de602586ff8dfe1de417b547d81fe37b609b81151bda1252a3dc10b23751e5e24f868108e5000e3cb920d00060dfaa3cc455089e17d420354778a761f7c3f554718146473a9d3c05100a64e9a6dfc0d519a12d262ab8b4897ef15dc5fb4dbd9b7a36fc1ca8ddaa49b51c49268d64a8d3039ca34547581b6024405854738a5a14cc10f5471841e08246a84dbd873a0e646de546f81b6038c656546d9bb614146f4546b8096011c66254698136031aa33d4671b2608146bf5467842608246b54de59bb214146f2546599ea141467954638c6e4c12a30c7e10f020c52a2fc25119b151762968533273d3186a2e8c590b023182a2ec5790af6316aa2dd1770ebd34766918d1d055633826a0c5371a81516602680491a11515e07091b49b4b34f42808da4a8ab199429785310712123a6f1c3b30b51375e6eb85050a06378a6ebcdd70a023752a29c52d0a66514611181d8a89b37ac6ef85051a9951261f9879187520dda1b3c06b0f220d9a3abc3a901e20fdc22b401380261d5a9e2c1fb04e54bd697a8286a61719f429b82ae8cd7102c33552058a5a14bc04380850b4d46be07b845493df056c0ac803091eb17fc34286dc8ad301242b48e9490eb46bc24a47b785f2481424b45858b7e171c13b4569809a012c7728ec9261615942b494490b0a11f435e4585809a3b94a2988750a6a012c76493c51db20134772930b0aca3bd42aa805d00b61aa42c287b70f82514243ac04b1d924f1476c804d1dca4c2c2b28ef503ae3b04a268eed0d5223d44f781cd10e95136026847d1dc951260268ee500963b2498585651dea15a466e8cdb0cc21a0434193c503ae3b64760944d1dda4f2c2328ee1289239fa985c04b1d9201347728cdd19b64c2c16b82cf1db211f424391471dda1a0c0eb94551d82513477a5455843a5152985c04b1d9201347728cdd19b64c2c0fd81c5090e0134772804b1d924c2c23e8eed23223b043408683278a3b64a268ef528ab0e9c2d4544d8d061a04a2686a91dc223d423582ab1cfd4c2e0258ec923223b040268ee52616514e23e8eeca617012c764821b1db2087477a808509261aa436288f505564c2c73f5451809a3b9402c805d08fa125c776544f81ea113aa26c6a90a6e27baa25c78f0f815126155853711c9121e243866ea76f086c0fd51a9a3524edc0935447837e0752561c67b0cf22b0a254c573095215aaa22c553044645ba56ec42d084a2b72a01c6752805510e31a862f0bb51e2e3c58724a88314840da81b7287a167ca1fc64106961b12a1ed17b01161684362543b824e122aa1cc68d0db948969128812a86f0f0c2664643a47e190632185bf0c8146e68dc84c4a86b1b5c8dc925aa59310941de86010bc2)) (q (ReplayFast.packedGroup 6 0x8cc18755638c021094ab1565b86aa0ddab2cc4250c51595e21685e30c5159562ff8624aca7178c53b5651884a2feaa17c41b285d593e1dc8c0aac9b136426e8a6eac971a0c96883750aea47a4236564989ce133a8efc68308ea11c41b991deab1317b4ac45319a6324b92b23c3bb09ae4872938c83322ae49c2b22c5cd080d590e33a82a305e20734a0b9641ac261dfaa89c6772a2512f632984bd2c7f08c42f287e0a85b19d4a16563d885a2ce2b1dc3ab08e958561188a42a53f08a43204b6f89da452239fc35d08e91c968ab961483cb4a7c18f82a30d122dbc3dc876d0ec61cfc9d28a5905e219dca8982b1055e0afc15e820903ca1c949df41e58376079294fd271246220ec8c045b5a53e45642da563989aa148ab16c4432c5958de30a82748e8f46b4239473f8d1219cc91741e58e8e1cfc0f2930303a158d620c863e9697182c5a556338c161b72b15c60d2c5548be151831f2a0a1b449179620ac6317142e6863aac5f1a7c30c856cac5b17d4900562b8c162bc2b14c4430c8115be308856eac4f163c34f8611070a15aab12c4ef0886147a9b6c28126d9588e05c83c508094d260619348a6df0bc49b755bbab765692b10d505256548be41085b722ee48bab0fc2332c2d48463a99210ac3b407c0c78ed8a84b1864a12561b92463bc42648ef2ac2f585c1875619a65a585e91086d6abb31844aec561582aa1fa2aafc5812abd543e2ff950eac271d8c15755a38bea568ab08d5430ae558362df960cac1f178436b560da7b2101c1d48454abfb0c9c29495fcac1701fc14d5609808600f4203537ba6f6209ab03c5790bd6579a8bac23122e958160f0877f0eda0af2b01c3b90c4a4a0c2075601863a0c945d65415846e50529a9d1570de64d4c18747ff845e1ffaaecc5f32bb157fe1d8844eabfb07849a255fb846255361dc954cabf308740fe55f783c255faafac2f121bd57ce2bd855aabe31a1490155ef86424542af6c52f0b4637ea92ed25d251957ae15082b4abd309f4175834cabcf07349b192650569516e1508231039a0c54a2d82b4abcb0c94a0b552b883254aa900c2932401578e1508685274b0c8c30682332749578618a95dfa2ee1f72aeec6ef0b9a5312aedc83322ae505aaecc5890c751fd630783b90fe9575e17f81ab0699561e1de9586abab0a4c138516f8be645ba1b5c36b06b5574e0ad83c909a548560f79214aba3182c36d55738a5255caae7c57926c54a2e11885ef2515547e19282a12a0a547c9fe55cd854208cc18a55cb8b023162ae4c3c32989571e2ef87e0ab8b0c843bd55c384620c84140932aab831a7419891f4a6d30c849b455bf97ce305420e8c6aab7356e459e556f854a55baaded4c50b9a5692addc5cd2b6156e65af841d168d56de27c9420ab6b1a6c33755b38462548a2dcd1570b724512ad8c4f909a51bbe34d86eeab5f1a846d54b6f8efe20d45b755ad888e467aa86d50d22a156ae1e184e9298956a634d84f90dd5569e81f8eed031e3e4aad2c4f923f5568e03e8043007a01dca3c9384ab4317b45ef559f8346061aacec6170ad5566e1e18404ab33049408855978b124f3a9adc52926b5565624381108b7316e432a830e8393009c15281c903de07042e69214a82b07c4a0a55938e821ecaac8c67f2a69563e349856aab1b198433386c2ab1717dca7b558987721f82777c1951ddd079e3a181e6ab0f183c3f0558580a601542b95583811207e2ac0c1bf05c955fe2fe857b0d0e1572abec69b091155ee2bd86870d5955e63008626aaef0a940e45279805a00bc93c55758a52181c3f055738c0e1fd2ab8c02f06d654d2ab7c2a7006155b6262956b8b760c4aab4c6012ac154c69e795312271559e1648276aacb021c04285acaac7177c2c08624aac31074312555fa806501ea038624aabb077c17582e0901b185c34c856c8f931f243e7880d246216e418b555ba7c6168aaacc61b066a44daaabc02d02b955569e0815caaa702ec200519b8bea466aaa8c69f1b55553e07780bcaa9b17c43f0554b821652ea642cc8f18f215e464255498b023222aa3c5bf0b9a0ffaaa2c6030c4d550e02a8387006155062bb8c8caa7f1f6c400553d83ea4cda174c6a105d154ee2bd8c76a42b09cc90a827aa34b46948dd8490aa7307bc1385537a88a16ac8b755358aa651140ea55338fea2002a98c229074e16b2a97c1f50d424f3c170857505d61ab2a0ac61904e650542b6552d89ee1bb20e4c23703de0722a95c27d0c8154a62f386790a75549ea9289ef099d54961e384cca30f11148c355238da2488491655218d221ba290fc619279e07d42ba921eaa3f4acc825c8210b6e412a2dac1570dc21b7c2db85b50c9e48e2a8ec6d10eaa4602a8dc67d0b02544a96ec3bb09b64b72a8ac5bf0cb61ba2a3bc5df0aee51dca8a5519845e0a048b0928d0e9f1d3c41655178d8a145c32052b3a5661b723b5c4490ed51dee3bd93fcaa2b15dc41f54178542505aa89c2f10d121ab29a2c60f268950261149408a71304cc9c447b7827a1eda9fac59f27e9462e294918aaa1f1784a87544b872e512a9d7c137275d4ed61c693b4816b080c05a4003809a000a9f7c13527dd50163419404a2eb1a348ba54f1873e53c20f4c20903d152f634294bc8f7f04b43df42e7807e0b9a98cc4eb2631544630b9510aa031a6ca8054e7826a) (q (ReplayFast.packedGroup 6 0x3bcaa46c69b192150ae26c96672583476c37992c10c9231ba999c68528564a92408c68710214a963059694906320c47c552118c2e1a64ac251a5a54a41228a6c40b1d1d39362c6958e9c8f0104a464e3b9c76393472382c9043607da648c05100aa1242647c987130a00c2626c667234930de35182a50cdd3096192935f22b234d25fcc6970ff52efe082933296ef0154a574b1b8bb2171cb044ab19562313458d8c91191e0c9461b84e71066455c3798b77241e05548a64b77984a2efc27e8bf9089a320a377d5b10b9a1bba58dcab1189a2ddc58d91858c365692641c41b09ba448a5bbc247184a030c5df8ab1189a309427e84f92b4a2ddc2e68bf9089a56c420d8c6992463ba25bbcab1189a56f4b4784d52c352ac65588b77191e2efc26c933f104245dc3e2823109812f96ab59184977f2efc54c8c690b6a31325dfcc25153232445f28bbf063a31a462681570d3613dc8fd96bf262e17ec11980c30fd2320c908878097cb0cc45f24d7d8a6607fc6be42578c12095aae3c2310646562630687e2a5af1f14329925a98e317bc9594c6f89b64b5a634c4e309e6133c0aa95bd19220c9461b883322ae1bcc8a68c8e97cb1b6434e8be498c713dc6094c37a3ee3092609c69b0dd52f966488ba989ee1baa5b0c2a10cf6585a581c64b0da12a6663795c7186e139c581815517522a6491e9231105a5bfa581cb0316c1067e08f819e960731c460985cd076e17145d4970124662a6411894170f0248c43a98be51606030c307932b26da104c13e963518d12f9641d95c7186e0f0c5f285ed18260edcb829589299a14a436e8c6298e3571c2688c3697530c945d48c70ab6717bcad9570b83e6540ab68c68f2c09571eb688c6ea4a3149cae3513f84664cac928913e817302e420351e18a4e179c8f09284ada32a642f7823116c20a8433d81570deb1bd418a43ed84665b421f2c3ed0b620f92b84c52f0a5a16a29d1d3a30bde2a629d1cc71064a4e8ab81cd6926c54e8e638970318e21f8c1188a988fc71f8cb84864b27455c2636e86450fc55c1e2f086d0ae0b182c3038c6398e220bc63147058a4e17a41dc8704ae07182c6095701953231bc41596ffa2c22d82b7ec6830a5a1a7436485c7047219bca9a836d2add095e18d927503c2494412b56fb8bc21deab20c2a122a219ecb2056f984520c2ab7bc36d08e95bd61de84c2ade70db4a9a56f1813a00c2b77c6cb0cdd4886197827325d2048c17f82dea0975414b10904b0da12ea6190831d16061fe45d44eada442597239ecead03363d62143c3311781073e76c8f75031e407a004c20b050e1d6439e87010012073a260c15726a2195c26056eda47a488494256eb82ae0ef4b6787810f96515ea2b9356acc3149c2f49661231945f61908157077a1cb48be87810f965baaa2bc657098d45f60d280c30c1e0ef419082330a4e1d4c3d596cf2dba4cac12d93250bbe081421094568e5b055c1de917d0e5a476c8ab96eb898e195c69a55618c025582b6ec5272db95ba60d281a70dfd5b9e07b844ea12f138c84b56818af216046498c8d0c225a02984d309237d1fce2bc87f2aac31604ab056e58af2474ab71c24501ba0902b70c1e517755b7e0f28bc0adbb17ac40e433f867e1902905c1390352482c17b56dba38e4602b6cc9ef241d5b5e192915cadab183457756d38eaa1b82b68c32106255b3e1199586ad9b0e3c21e47c98f92131a966c44325995b2e2d48640ad9320dc9ae472b81fa04ac39556c7a46220ec8fb52298c160ee43f08781106e48a2b62c4e32d8706cc28f56c18bfe1b82b5fd17f163548be346922e90131f148bb8808aabb209c3dc88290fde1a1c33886610cb61574aae86acad7b18548cd56bb866647d2b5cc6330bb55ade1d885a8ad6b18043018af2ad6715ec2bb8c7cad6312bcb57c6810d815ab60c98ef0ad57178425156a98d2a1b0ab53c60b094547262ff91c9240555561be821104261ab29b5c46d02ee11ca998c4d7238e4dac36f87cd0c9e4b02973d21b0a154746a6e95548fb31f648e893310dc21f3432285af25cd5a9608596a381460572b50c11d08dd5a7e1b7846ead3b102c7c7569b8d060dd42009445230d522e198948aa92f0ec4a4b56999de6063c7cd44cd89be1332b4bc4af0a455a5634286da8a9b1a0c2a6528f8d061a5424f928ead27071c1545691893e1232b47c3c32b615a36093869527e1568e1e195a29d5f4b9429691a31d5d584e99f81cd2c26209ab45d52909321382b44c35d022611d2b38c5f52ce15a1e07e83faad0b15d4a89568387761f822dac3250b69573e2f595ceabdb14b4af655718bee55c28cdc6cb23354c663419318ab4749ccad153638bd64d8a9a6c3b326991fde34087f68ef300e43bc56818aea15e42b58c8cacff0eec26b83e8a4db17ac9b181cd24d959f62fa863aacf7162496856798af231eab02c2a32c0a49d2b3bc0cf1dd10a662f98589053159d69949673a4661e0a14cc69f0c2218ec31c856b05320e14227559d8d325672b38c4430c7d59a6043966896d315ec2bc8b68a623110c2779310acdf1804617566dab4a173427194c4ac3317bcb0c566b8b12153aa16c41b07c520162ef8581285a2014b32566980fe1142b33c7d50a0d599630084250c49598e2fe8624aa0f08c4a8356618772481a93ac2a324e9597e27b9420acbb) (ReplayFast.packedGroup 6 0x14bc03d806d0b4d599e296853303b6494c68e818702ae139cbad4295aebe174c2e48e4704fe321c9fa974f04ea14b492992970b8214bc2d19201052a5a3c06492ef00f6021401281271a46055cbae53f5a4a64fd4b33575fa4a61994b58575daeb6138cb8d575b95224e14622575999024e1455d4c87a4a619942e0865f0aea0ca435f8c86aea308c4b0b4e479c8e29142968b110b92170456493850aea18ecbac574f8a5e14cc10e81faaccf494c332852d0b82197c35f832918fe2ae46439384a7eb0bc46d34d239a3e33f415d8d229c8f391c151852f0a5a59743c092310fde20b441f8c77250a3232723c52f0a6609fc12381ff1b02199432f92530aea1afc723824704fe14b429781e12ea231dcb219666a4a74fd46fd827f2e965d3c19c834527ea494cbac97539b025d4c6dc57598a5a14bc58c8b1f0aee2c42ba8cc8b178e0784591574f8b92174c1a2974eacf35d546e2553baea2350a643d53b0a5a14bc5589679190d4e4e9c9839f073a37529c9d3931bd15d5e1c983911bd15126296853128915d566ed85571aed5d4669c85571a955d1eba38dfaae9714bc29993b6ae8f36042ab8dd0abbf37ec6e085371acd4fd6aef86bb0a5a14bc9fa930507625d1c1a3946389da148a9fad3f528c65d2a9fad5df0b3e1aec9fa805128a94fd6aef83092e8e17242e0863f08964fd2ba7c33904e50a562e485d30b820a5413a80ed0c7d5d1e19c9746ae9b4e1454e57478b925d1c2e9852f04fe14cc11481fb068a09caa31c52d0a5e0ec4a3157478a5e09fc299822903f60ce4a29974f2e9a5d44ba397551b715d1e2968b112e8e359abaac52d0a5e0ec498286372ea7093c6cb57518a5e09fc299822903f63602ba7c27f0a5e319c5838bad03c20c6c6b7574dabbe1aec1a3944cae8f2b240e68a44abbf14bc13f82290a5a16a4043830aa70b4d8caef94169ab7174429685c1007a27ec43f8901270a07346ad8966a9530ecc11397089c8f14b429794a9154d356e6b08ca107b2356a13fc27f2e8e08a472383012d1e5d2e2e485c1068a18faba4c6f325095d1e13f8e4724a717242e09252ae8314b429782292e815d0e2e485c10c7d5d061d685a8ae731b3c6395731993e34ec11f8d36a6134c24356572b843a07e2b6cc3b32e114fb604180812e1114969d386650cda149213fd3a71c8e1994336827f27da0cf4292c2e305c2050429253ed8cca19b4665834305c114962e4852d0b8214bc31f863b076203d410e93f50b5109feb98974104fe4fb47239739274e0d3418c832f0cf617bc292852d054208c4a0b96170f0213546b4936313f62c44b8d8c452d9e30729f6c27f2e825cacb98852d19024fb49b18d370fba45dcb94427f97025d04b95973104fd517e6c28d55047e329a920c20d0422354a665c52f0a665d0a13fc27f1c8e332c9208ac8999719b433282e11c8e091c8f38297043a364c6b2945f047e51a465a427f8462240c2978b75120223fc2968b6d0bde4e9c72385c90b8214cc298831906760cbcb9b863f15920ec4304827f16ca332c5a18b5122fa5b645ad4ccb8a5a2db433c89010a4a137436b88290fc20eec5ad84e72e3509fe564852d16da17bc72382b70a4a14c422192c716a20ddc5a180c3268a332c6608cc91986331c103835f027209fc3bc5741ae82296aba2c35d08e55d0655d8e470cca19b429785332e820c64170834d2e870a5c14981f8ae834e9c72385250a5a14bc553887f155e179cb9f8a450c124544119878116c21f8426a971b15220ef4542573f865e4902b9ec3f706ed5cee2f684dd0da95cce26484faae635cccb988e472e73199433682970526479c19d82e0ae6f17242e0863aae6b28242bc8a26a9532ae42bc8aae8607010c2968531075252a41815733868a5cc62ba85c11c8e172431d4d419a8234dab97c17302be02b2b96c4d718ad5506aa08c80a7db32040e68aba85ef4fb417b572b8a5a14cc0ed57298542505c118818d06295c0615593ee9c8f5c0432f8e470a5e14b49aa85a2ae3b1c2c05946cfae3a1364367571d987613745ee40b98ba2170405c4e478fda5c72204c2231c8e0ecc204571b8a6614c4b8d572781ce022ab92c2a1055d5c8e6b38d97047e32dab90c21d23cd5c7e296852f010602042d3571dabda54ee297953aae3727bc90b571982d2046c0bf80acaa7754ec2c08577191554ee296852f2a7631fab8bc6231b2d5c56332866d04c60984170527d854219f411881cd251a49f415757138cbe4fce1d58470801b00349f957118af257b2b87c6c107664a1ab80c52f0cca19b4296865f2e1e168c1809711065e2c7cb8086c105ca0ecc2d38081019a11ec61480c319ad5c46297852d2e1e168c18086650cda5c04170570f8a5a31ec2978c872e1e0c04558945d16f615e46b281cd156951c60859470ae1f14b463d852f190e199432f86bf156215e46fd570d84320d32b82c321163d5c06332852d0a5e197c2d1821d0d820ecc2d3545f99b236d41298d929aff517c6bf56ff865e0d32b5fc29f05795a561d78454ad1f0ec4b84566796fe2db42bc8b748b9f171c2e7863aac6b41fc862823f1ce14e669cc8826a0034004717823f2025586e822912b0a0a448ab04d0b920e208fc73241f3805e07cc1c4511f8a06140488f558f893e1af28b6d56f22d955ae2cf85a1011552be89291190816))))) (q (q (q (ReplayFast.packedGroup 6 0x46b46a1840b1a8a3524296853107520ddc1e6964d193e52cc38687212892197c2928ce308e24efc23d8cfe8a4b499cb268c9f01a600d41d480430a5a14cc2318d470722149467f94f90262080424b81d90d4a34dcb84820f1a95149605f80512e3107a66e0852f03d214948d68d428a4b370429685310a4a0ea4a24964d06ee0f34b478cab01a6023ca5987090e2a031405f865f0e2e342402896f108e2326419e8dac8e2f52cc3868721032a4efc693815f19dd14966e081792e250d2e8d68dc483d33704b8b81e90a4a377c29685310cbe0ea4a248377079a1c5ca59870d0e121c8438a93ab0e361e242388c99069633041a18d969983361c6768d9b28e6539c6ab4c9981ea145c3328319065a09fc8fa84548f131c5c296853107520ddc1e694b30e121c549d586650b921e2418c832d0dd209fa3c4c71b0f1232641a5c34b0682361a64ccd850686366a3c4c4632eae1c5c296853107520ddc1e694b30e121c549d5824724be1c340698035008e010c2998789248a479c0ec924d0dfa4a1c0978d0c8f13011c05f807304021bf4943812f1a1a0414660471b8e2e14b429883a906ee0f34a5987090e2a4eac123870d0e42497c0698035008e02fc297853304a6094438d8d7f03f2086c10b82011b4e359494394e71bd2118c67b471b8726084c37e871b026a0cf41a38d9a8e375934021852f0a661c6c3c48051015a04146738ced05b207fa3c4d64d00861e24231811b015a014c6bc81311a051c6e094871b02be1e26297853319ce337c0fc821b025e33aa38dc10b024e057c67382d919d91c6609596868e2f593465b4525875a149406980d71ada59343a18ca48a4b14b429883ad06ee0f34292870d0e3252cc6b6964d0e86329438d80c5012e1c5a38dc24704a25c8465145258a4a023c04b8d6d2c9a1c5e0b18c9c8a4b02fc6b587890a5a14c41d68377079a011c062871b0e2e1d7492f80b31ada59346528c990c3a0a2c292820519453266390852d075a14bc2d393050402088c6538ca10072539c9438c9908c632ba6b6c179195935ae1d687432e5e5c423c4c2472e421e246bb825104aa362c1a18db08f13091cb9083ad2c9a1d0c3c480351946094465247438a5a14bc3a147898f12091cb908721008e35ac1298d6f068235b410892871af2118c67394e728a635423c4c721008e094412a87890c6e361ca7783411b0953be390852d0a66081c9438d8d08c633a4a7394511aa54a1e1c894ee8f1314b41d686650a5e197c2d385a3260a4a1c1118d851aa6539c67484630d8107a6296852f0a6235141d494492c9a0ddc64f83cd006a023c06980b30e1a1c2438a80c5048e07a4b908d3904a234ec3a1c637250d07a63908789008e352c1c981e91a8e118c67193bf19fe1d0c69e8135042a1c023a1c7431a7f0b3cba547439a960e4c1bc953b070507a61c98743008e197c24994f108e234f4a2e8d37041e53e467f8105177e52ec15b82cf1a7e07a469c5717ae2e3532b97c52d0a620eb4b8dc4f106ed5c5e6e080bf08325c3e0bc970eae2702fcb87c17d2e1d5c460bc970ea7e714b4298865f27e60ddab87c5d10a5a1704298840506ee01d4b8996f182363302b47c52f2359599e6fd97171bbd5936296853107525cf29e8c05102164f42ae7c15717b554a653b964d14e14ce66308a989a47013c99c4c618a5a14bc6304745825e0aec69182f90e8a1dda083c04f020d4f462998531007a5bc2987c21904c2479a94bc21327a1494e04780b0a36b098c98746bb84521aecb474e47818e00940934d258096082437e4d23840e0aec0f14ccb8cfa19ec5524cc781aa03846634cc1807e5cba292c5c90b82332c29297210c751afe01f97188a4b14942e0832924020874b4745258526199432f8cc10d7e5d3c197852506993306180974a990f15e42bb8ab08ef3063c65f474b99820a560c4818b197909fe14a831d04fd14e611f9426872f189c8e5970684ff09fc59b827f0a722b6c1cb8bc914da08bc13e852f177a14b45db92530cca197c0e6928d0e961e1ca9495cf0aea1afc5e34539872e0a4c1cb9253190e34921cbc27f052a0c642978533072e07fcba98ada872f494c14a831904fe19942e485d30b82197c139974f0d7e18ec6924295852a494c8a3429584fe14bc14a8bbd0a5a2edc5e385792bda36e419e827f052a2f1c69185c90b821874b9b863f2e9e5a3c10082231c8e09fc2968bb70cea14bc5de8579126224d49298d971b52359c6c08d4d1bd6038409c8bc90bce4a144148d690a720e5c3bc81cd2369391e13f852f052a2ef4343852d176e19d42bc84930d56205437992851791349613f852f177a14b45db9711178d0a5614a8d23867636e2643c6650a5a14bc32f970f0d7d0a562e985c91c8e09fc14a8275190e5d3c6fd42959c8e0a5469285d30b924a5c929827f0a5a197c6438a5b16da240415185ef046219e499696170f0213546b4971b0a722d6c1ae815708ea2efc6914d25852a2e02660ccff032a3302691c1071a4a09ac6914107807e14cc29880a3020e00c214ace47190e0a529fac23f1ab70244a1342959c8e4fd429682952e9a5d6429981db053e174c2e48e47252e09fcba78273067a4c7cbad966700fa01ec0218d5b2eba5a3ab33d71b030a14cc29889ef2e36060cb33531f82ae136498f574dae9a317abaec52d0b82) (ReplayFast.packedGroup 6 0x79e001822528ba079a173c0eb2369079e0f4924d2e960b241678db503223452001cdeb1b82019ca2481e90346513400140ada96e1bf2001c2251b82019ca24939305ce02b40f4813b05d6000c1e683030706079c43a4383830a019a181cdc1289207a466f93c328dd000e6e0806728920b9c0f4852f0006038c0708cdf28de362c1fe930f2cf213b45f0400380ce3704a249393044a0c0c1738003015a07a409d82eb07061c3c0f38cb70dfa01ac92f879d29321eec677816b1a4d1eeea2487bb02d634ca3ddccf319c210f4205862319764bc4674470f9b8251242338cf319de102c9d48cba8707019c6e094492726089417380ad03d204ec01b87010e6a06a40f441e7807200d40f340ad9a8634fca2c400383d23704a24813b092a1eec3c9800301c6038466f8dc51b160e0c9879754800712543e080ad00063712173cdc105ce019a181cdc10a5e46b46e7804d03d2370403394491bb6038ca36813b2726119c67b803710e908966e0806728924e4c0f4852d0a62339c18182250e1e37a46ed8cb528da038c23383fd19ee0ddc01b83a10ffa373a387cdc100ce0c0c11281e919ce51249c9852d0a62119c3878da31b42329c675850501c60ff401b8377074236743fec04d10e91c3e0338dc108ce0c0c11286650cbe1b0c0f48ce728924e4c276870f0ffa375467a8caf01c605bc1fd80ff1a551ff63548a990a0a0614656470f9b8214b4298865f00ce119c9c383770742512433286c303d201346e38dc50a0a1c3a388c0ff07f50c0e296853304020c0c10a820f03b23552181c2010a5a14cc6d3820d03b23592112c22503d2036c6e0806728924e4c1818467271233da181cdc100ce5124181822503d2036c01a8ce727260b9ca568d9c86070894332865f0d86370403383030e1e119c67a4303844a07a4332865f0d86339c6e0806728924e4c17383030e1f1aa42768a9886070c0c6e342e78a5a14c41d0971a844b07a46738dc100ce51249c98de528da0894a3282e71b4608541818dc709061efc6864303842a07a406d80350a5a14cc02686fd0e3e539c0ed8d6285cf07a46e08067289251b411294651bca036c01a8ce7272614146d086a9042a0b9c6e2804d26e50b9e0f484830f7e342a112cdc108ce019a0f3cca128ba329a083c67d2bcd02b61cd843524b21252033c1e91b82010c296852f0a62197c03383ad06ee11c408e83cd28a602b4b268167017633fc64c97090b4e465c028804f008a014c352861d1ad6337c0838dd51ac6371c6698d79071e00e42059390820f1ff469481891a1502b603385311b8214b432f8471023604741d6837703d217442e084050e8602b40838d8d1b1e04ec280822528a637041d685c10a5a14c41bb85d1080a1d0c6a9852f03ce4c141738443138a237c0e68860844b0eb4093945483cf37041d685c10a5a14c41bb85d1080a1d0c0f48d6d02360f340218533274e00c4046971c820f02b40f480671b820eb42e0852d0a620ddc2e884050e8635b4a29865f08e2046c1e6811d008614cc08381e700a2049c018808d01661c34388925f0eea1d7439982e719ce514c6f58225047e359a173c3ad0a5a14bc98283032e810896a7482b70a5a14bc2d186a5034606a417c8da483cf370403383ad28a9041e3a1852d0a5e0804920820b040a169c6aa95ad1aa102b60f480671b820eb42e0852d0a620ddc2e88405195e32c42808dc1075a1d0c65294531942082c67181e9027637041d687431ada14bc8d68cab009a0e448c7406783d23704021865f18c20ea4b268471023a046c6b980511afa049c03380d101c2036c0458c97194a0894b8a92c680cf37040218c612c9a197c1d48471023a046c6b98127056e14c42998051006202342968377079a07a429780ad00ce04ec6738caf28ba0b3c8d680b31ac635e49c7870d0376079a056cdc100863184b26865f075211c408e811b1ae6049c6be85310a660144018808d0a5a0ddc1e681e91afe02b40838cd919a6335464b839f0a0202cc3878494815b370402180510752197c238964d0cca17242e9866d015a03b404592c705ce0b8411282729aff046c08e812700a237041d4811b2c9a010c2e485d3056e0b2c16c8d7f015a48849634d7f820e33646698c97199251ac1cf80350d5246da6bec65f08e235cc02880bf0d7d35ce6308dc1075251526b6c0e101b632926b5c13b025a34326a3c1891939350e026804b1ae531860f48dd7034617242e0852325362a6431c8c611bf533fe0448073193133b6296853303b1339e09d81391b45338e01c80351941337e0718dbe9983062c65d4c99808614b42e085310cbe0ddc23896230236473a3c4cd150726342238dc66d02da0442292c04f0086174429685c10a620eac22d815106ee5c9c20241e983d214946a6470f8e1e1f02384c09b019114960d98cdb01d2199497780cd22fe149427d8df68a4b139c90b41e99b8207a438485248e2f177caaf47099b8202fcb878dc102ea512432f84710e120ea4296853106ee593438b807301ea197c238851708aa17241a4967d093e5c2238bc65f017e010c332866d0cd2058c89d4709875203d428b84552c9a010c922820102c6014430e814f0a5a14c41bb83cd017e010c33680ad08f632cc06994b30e221d74acc923f067a364414580bf0b92174c29782771b2209446be45258a5e)) (q (ReplayFast.packedGroup 6 0x3e6413189e712a614dc14a965b1f050b9e10e83a70aca169a133c267059a384a133c267008e3a440258f6b04c23dbc11f87031ec50b360238e9101ce015c02e805b06fe06140bc817f1f1a3e547ae8efb0a064e2214ac3a307423e341ec8f8284cf011c748804b1ed609847b78247000a016ca1393a91c2507f67c181f38742596a073c0471d22012c7b58f891a26344414a808301d603b47c680e704ce09ac1368f7d0bb6520494e8f990c7a4f3c9f1826305120cac50c40e7808e3a4414a80ed1f1a039c70980eb1ede02040258f6b1f1207cc0fe94110ace15947b18f990c7a08fc131886c83e7011c74882950102020c0258f6b1f12344c0f98047076a3a420f9c1f303f24684053c0a7019d0a560238e9100963dac7c48d13052a0b32131c2630c463dba166c0c70052009c05280a72342560c1c44295808e3a440258f6b1a263444a7a80c884c718740258f6b008e3a4413082198432097e075829a822f4f4c9d68116843f119433741e98bfe179ca5e411986622ea2088c6a90f6d03be077817f01de04440b6817900ce1d2c68d411181de1c6c01e85330a62348a077c11901de1994088848e8233046465b40ef996e037c6ef80ef01a2000c1ae85d1075e07a4a2784f128f107a60338d4c81df32dc03380ef0232145c2888d488233037c6ef40ef996e037c332848f01de377a088c3a328a902861d2838880cf036c06a811128de325c0338c9b29e6351a033c0db0222019ca3780a1196a035464b930f194603bc655855703d2013ca38811883d3000c296852f0082277c29b8ca08233036c0888c9d0222036c03380d5192e51bc08c818d1951046613192c6822303549d48cda81df14bc298827881430ec43a140679ada4ea466340039b8207a403380031ada593414a4003800604440778067043e028408c82278426085410783831b09087e08880ef1b82000c22d846327e60f340f4821f044e32cc23b8caa843f07a46e0800308c6116c08885c127e61744202825f031e000c10f8dcb08fa344210fc47708f63422050c1e90006044405080ef026600dc02686fd0726046608c870d0e424efc6fb847b1a2d04660f48dc10006116c23193f3079a03bc2e085d1080a32dc11380670a5a14cca5980b7043e5144b9141119b82000c22d8df11b82593408881e90a06377a050cdc1000603bc0f4871f0142044422d846327e60f3400693bf0232593416693d11a16140c68742cd82223704001845b03d234a42818d2c8233000c64d847b196504460f480ef026600dc0338dc10006116c23193f3079a0c0cb268d6d0232044416687330e6a0034652929719550b360f48dc1060659340338d6d05cd04660f48dc1060659340338d6d01de04cc1d5834b059a07a46e0800308c6116c0338d6d01de04cc9f983cd0e3e003408c8ca70556514c650434b83d23704001846308b60c0cb2680671ada03bc09993f3079a0d2a1d5c1e91b82000c231845b060659340338d6d01de04cc9f983cd0d760d2e65a82cd001b497c38f800d01650c0e0338dc10006116c23193f30ba21704202829506060eac1a58ddb1b26174c1088da686970eac033834b0a4a08541098d8486973704297839d07260d2a292c29501de4e240f443ab8b820c0c14a8dc10006116c23193f30ba210143c485250756174e3ce804d071e1c3a292c067000637042e485d30a5e14cc10094670a4a07ecab381f88e1f07a407781330e221c6469893d11a290eae3c4870f071e013400181510b82019c18182951b82116c23193f30ba210140f480ef02660f341d580430176467c0f387110e321e5469093d11a091c3e38780030b92170403383030c7a1de43cec0031b9e11dc6fa4795806e0e74311843d0f6a1c843ca47898e1e000c2e485c100ce0c0c31e8ddb0ef3126c99c470f893e000a181c0030a5a14bc1818709893e168a181c0672e850b9e077813303510a5603381e901c603846c5425f80063704297825f235a53cc693425f999a11dc66b421f9a6253cc66c4111ad1e3702033cdc10006170422d846327e617440338405022253cc10f4111822237da113c0db014208969bb9498843f3704001845b08c6019cacf81e8822303bc6e080030756170422d846327e6174403384050e8603dc0f4804308ee11ec0888c9719b2333465e83930f7e08541048cc9291e3312088c0ef03d2035409980371b82000c1d585c108b6118c9f985d100ce10143a183cd0a5e14cc0c7819319361e2468a8d072966097c92f8d251a0503be6e0800308c633e2033c16d1b825934001846303d2010c336806701c6337c027809b239e044423d8dd880cf05b46e0800308c607a40338ce127523302033c0ef0e1205b407785330a5a087c6e0964d00060eac0f4804300ce490c1128295031633f4299852d043e3704001846301de010c1d5924302da3474b268d290a5e051423e808b044e086468f8d271a62102c5a4429583d204cc0018cc9197e33446618cbd041a11f4666804d071e1c42112c1e9023e0892033c1e900a2019c112c2950ef1019e0f48cbd031633f2001c0671b825cbc00141e78a5a14cca33821f2499000e00181e7041208940f482e70006079c1078225040234fc1814383a8ba354a181d74b059207a46768d5703223402173c30328ce340c0c48d1f031e064466282e71add0c0e69f945d2499) (ReplayFast.packedGroup 6 0x48643a5895e8e530eac1a5826704fe079448342af85e20a7c15746bb80921ca21a5c23d04ce1aec3dd83ab00ee01f422785790aea09fc03c804100f61d541a58879140a26440e693cf08360c2c1819056869715e42ba827f264e20a441388211ad21d8c89e92a510aa26048a793cf12120d2c14f930a8eab233c47c92a50eaa4c9a35dc7bb04fe099c342823d0d764a9442a899109ba1e74b454813807a010c739910f07b2449a35dc74b0d7621e23ddc23d04ce09fc4bb8813138e1eec2ba93cf03ca244a3ddc27f13a61a143dd481384fe274c34285790f7757443a5c675007e010c41a88330f721bcc35584e1092613542374633a616453a133c3ab15322564133841b1315099e13f83ab047a2a6450f895904ce26bc26e84e110561bdc3194267a3ba262a11ec7bb075609fc03b803d0082010c03e8267153227b44ac86830aa61e542ee8ab108ae08f443942678f760eac13f8077007a010403e826713862504341879513a61edc4e684570ce6135442e85ff274209f4b04841d12ed099e13f87bb075601dc020804300fa1d2c34185530f2a1edc2ee845709aa099c4af885112a219cc9698821227a57c2133c03d0082010c4098267141e08f62ff842d1cca41c48828ddd0c4a0f4c11e953284cf1a1401f80430ce64c9c41387b904cd204e43c886b264e17fc3fec42d28611eee2ba8043008253fc4e189ed0e970eac4a389f5264e208489e827f254a25f21d5c27f0082458c1d585750a4a1d2c4fa85810ffa283a3a5c27f075614942ba804122c61d2c4e185810ffa27323a5c27f075614942ba804122c61eec3fe804122c601dc01e804300fa11543a584e508011eee13f8575002e005400c801b0f7616042f38d59191e1ff62fa83288f7709fc4be837f1ab11de62bd89de8e9726a42c089a28a4b287c020916313da179c54c8077007a010c03e898b1ab226bc2728524875709fc020916300f601f41d586150e962a644f68a1f1316179c6ac89af0ef25c246fd474b8082458c3a5837f0f7625dc30594bc8f7701048b180430e960dfc3398685007e1ff4355849308de1eec26a84e51346475c4be47fd8ce6205440986f3227a1b5c26a84d90f6e2c6c32f919b254a25ba3ddc04122c60dfc339803f008611bc26a86d72d16208489e92a510aa1e760e688ce8e9727d443c8991254a1aee41b8d6926c623e21d5c07d00ee00f402184f107050e8633982ab261109fe01f804100f601f41d08743144e09fc50b879d0d76259c8b189fb0b5a19d41d58a2d12023cec84082ab27324a121d5c3a10e86289c34386890756282235dc3a112020e8413f8a170e86289c51686730f3a01ec03e86bb13760eec26d8c6f104e20843dc87c52a261d2c49986830b5a4f3c50485fd065e55723cec07900ee0104021807b00fa15d42c094ff249d1d2e1d08743144e19cc01f8043097e193c13346bb874209fc50b8743144e28b4339803f00861d2cb07882b0dee1e74341847509be1aec4ec479d944e28b43398a170e96583c41487d10bc627ecab089968e970f3450b8a2700ee00fc01e804300f601f426a84750d0627ec2d6899708a2160420e910307ba398a13fc3a10c2a1e544fd8901145a1e7413f89670e96136c4dd427f89aa09fc3bc9273137613644ec47b7807e010c23a479d87421d0c513879513f619d443f933f105235a49b185752e6a4f3c499829f05e2584a3cac04100861a0c3c4c5f30aa51de62728b1b23351d2e1d08a2d10fe00fc02080430e96137c2378901039a1de43c4906520f20f64288906e8f13010402183dd07b6419c28890628ef300f402080431c6a38c471b83d70a2238ca3a5c3a113b21d0c3a5841b132d1d2e51389d9264e20ac37b89d909ba18ce01f80430a0e124c3194743808600fc3cb471b8a4e49aa319c4e708dd159e2f086d487430e842b3917e87431c6c27884ed09ce13541d0893d133a46242f689af10b2235433993272c3208c415088211056243cb0b91770dee570418a89a9031a484a1d0c63302ae0e82319d1890c650e868c184c10f9a20ac9b891890742256238dc4f109ce13544db895f077621e447c82a10e1f055ca83921c8d7710b465c44c1a43a16ec26043a18ce60e82319ca99133a274c4a081570ce617b496e45d3832a3d722b3c03f0086196c23a45439f463aa47a84525878651e420043aba79e24ca1d2c69b09190e8699392d310a10e0e22a840086ff179c2f78862869724244c582f1119d0c0e49588f905e2287a173c5ef2ea10b362769276852b1614900427ba4ba4d8a133d1e908e5098e180834c84bf00fc021849b08dd086619282a12c4107f6029804f0bb2173413d40e78096011c7c48f6b1d22039c13382cd1c2607f42fa85f703ae0b9c7b18f9904323dbc11f886d10ca098c29b8f8d07ea3e0a0fec0e71f12097c2f981fd052a3e340258f6b01ce097c2f981d71ec60b3470983d910a6252411f85371ede18cc7cc429580963dac073825f0be6075c7b182cd1c263e241d186350c62596c7b78f991f0608fc29b886484bf011c7488f8904be3e3407691a684bf097c7cc82630605097e14a82cd1c26099c07380471d22012c7b5821d0a82150c7c18f6307b2214c11f825f1edd0c0e1668e1312a60f641ed8f831f2a13b422d89cf1f2214140be8f5c852b0b34709804b1ed63e240eb82e71ec6))) (q (q (ReplayFast.packedGroup 6 0x9242f8822f049a0ee412586710022097c20e8a0f22c220a4aba931713fd097e03b8011047a01ec14d807d079a114400a80c70ce200f4156825f047e0f7c70042ad8be208bc03b8011047a01ec14d860f077201f41e684510ce200fc0208f1b209e362415691452a9a200c41486290da2283a126c41101860932124c01110d6092443c44118496004420e841b09ee27321efc23d007e00f400c80411c1238cc71f82ab04a6094471d424d80ee004411e807b0536183c1dc807d079a114400a80c70ce200fc01e804100863b7c7008ebb1cf20934765841307be08fc15687a725da21e212fc01100ee01f41e68451002a08f4063804101863aea124c5e30ce219ec12486d0849b00f40218edf07ba3802124c41d0bc6183c1dc807700fa00441e684510496005411e80c70ce2006403d882910421eac3e886290c4a15d41268411199e0de43fa959d049207e4761424d883a178c11e803f0032010403d8253049a09443fa8d751b5e33c46af81f705920aac6cf424b8ce20044125823d00ee01f445c8a2d142e265c301867b0bc2097c4ec8455084a21644b3884f25b121661258a2d0bc208f445c8603007a010c20084d52c1e213e41487d110b218a212fc24b0022285c4cb884f10521eac12f4859850221fa12fc24b047a22e412f84eb09be259c4dd841d2649213e1258011142e28b42f093fd0ce1213633d960e90831784ae2480f8bc21ede18d877a8f2b3b4c12890888e870aac7fa46718ce2237400888ed047a221403b801500fa031c22a94c1119d19c6338823d110a092c4808077002a006403d80c7119e149408c81f911d2030c46081e11d9119c600888ed047a22141258901003201ec03e86990d221a740fc88e911e616ac95188c08a971a4403e801b0a4a0e2403c8017023213dc252943a80db505c0e69177101d00463a1824b002201b4ae0879513f501b6008806d0a96092c03c807700f601f43ca95b7249d152e2a587b70ce21e544fa47b7847a22b44f6927524d22352338c29f049608f403c807700f601f417886890f2a227c4d1831b2c0a277c927931709ee4c7c4e1454b8f2a2462008c06d00221edcae0854b0ce224aa3dbc0110a9601b41258a2d0ce3179cae2454b849608f445c95c1110d0046036867d047a006403d82b7053e07dc00888ad05e2152c93688488a97092c11e88b90aea15e440688a2802301ec03c82b7061601b414f867d0a6a152c4208a1f0bce08cc93a831b16c221cc3c0877f0f6e07346b4874d0ec614fc15a9641048a5b8c1cc813505da00441fd454b8a960c6cb2188788a970bc4020927b0bce08f415b884f0ef501b6426824b1202570403688f91266230411e88850bde08bc33888f9047a221401f804305460c6cb0b84d508e901b612589012b82230447c80430a96542c03688e30bea19e4463884d09ee586426e88dc8ce319c4125823d120223e4442884d2b8217bc11795231181214634e83310dd1095e11982568ef31e5c3bc483d8cfa4d3a3dbc9ed270a21ca3cbc5810af227fa292c4f7262d092e292824b11f21d0caf18a1e8eab0a849d24525849608f445943838bc217fc11883250fc50dfe34292b286bf0c8c436424b847a00fc021824b06be208489e837f111a1e5c489895886ff13c41c1435f84960e0c26a835f2c1e19ec27888c684970e0c26a835f0bc2092c41486d4849701dc03e837f06be18741e68457007a149421687431cca010c88283d3008241c46ee85ff070613543aa85e1047a1f443f086250c5215d429b94ff13da227c12588f48eab17848f6452586fe1b6401f80430a4a1e5c9d1452586fe08f444b838309aa0d7c34286732c1e1d54410438386fe0d7c30e807900ee01ec03e8383079a115c3a187b70d0616b440988050a4a2a62402c4dd085a448a1c1c03f00861e5c1bf8383128200fc021846f09260d7c3db89590d061a144a3880512710e0e1bf835f0c3a01dc01e804300fa0e0a292c58119f50dfe276825e86bf0d7c476867b121d0d7e3ca885106fe17b4944837f0bda08f4019883d110a212444f852522c20734118922f054220a44138d690e9a1d8c3dc914f26c60904b719725056a0d7c10a81352aaa46c2428c6790cf624f2292c23d007e010c342879711590dfe292885d10a221543ca894912a60dfc42c495389ca568a484c6111c992176292886a90b321646ac885c90db08ccac4452590da24cc29289088eab44f49af452592a64584410913d047a14944a4895912262232292d161104244f4292875512b114968b08821227a1494952868522c2208489e823d26be22424a9c933047a4a2c442494989d649ca499c6730cf623ca436c9330cf219ec436893d8f2a238a499c909047a01b42fa928b1119244e342935e921f21ac484c23d2516229a483c1e51561235602080430be6153c46a8575107e280246ac041008659aa38dc29f0e35098e149832f04c521b64f289510aa719fc2a948659042218e8bb913d2dad214e7888f310a0a3cd23ddc8370fa259522a9c041008617dc2a9479d8bfe189a3a5c0490e31128e33d84a28e531a4c2c686bc875719e496c423d8e8608f21a5c5ff2d5509fe4fa8581141d099e26f84d0847b08f4276825f047b09fc1d5823d04ce1a141a587290aea257c3a58755a54a24e2394c3ab069608f4133827f0d0a1ca49e7894d0af2) (ReplayFast.packedGroup 6 0x211633b960690071734b0647b78cfa49b23d4c67d28b51e5e33d950c8ef31a848f2471980764ed2385c2cf25f119c682390fb03263bca2d3c6f322ae0a849fe85b3061d157eb8188368a9f48648c0891c8a4b3e5c778818f2089109e0c58e8e88431a7cac2419d893e01ea0b0c55302c2266c4ee852514621c2c4b583c3033a1f0c4fe419d82c227744cd8a310e1625ac0ce816114621494029804f0786134444181552dda0c6419095d5117906760b089dd1462266c292804f00a2286c2128c831dd63e3c4b580c1032a0f0c7f187c30e321eda0b0c5a70ce2157c29280550f5210942a783c309a20584210819d081640ca0cec155064a06748fb44218b4e19c43d485250abe10942a783c309a205843bc8421084e140c0d2818f032247dc41986f30f2e17d4acd8053009e3b14022802100e6076475e8039040648343918167277e39ea3cbca1309c227a23bcc7790a06200a0b0c15502c2566c2fa8a1313d21e5c437480380aa013c0288e8308163d523bcc055009e01448a68f868a9f1de42d386710f5210944aa80750abe008c1bb894b00aa014c2a9854f12b6124c33a93330aea15e42b7894e8f53211403a855f0046200c1bb87a90b4e19c40c7819b23ee20e437b850d0926153a422c0511f1d200e2af86710f52200c29283c309a2055406080510aa61c642fa959b07fe05841ae8849108a45544fb4845a3ee20dc6b4884510f6453c47e48498326066c7ab4845a3ee204eba488328e330154029804500a201cc03a85ad224e44447c790950726082438c48038a4a0f0c26880510f6f3e3c799818f02be40e23d4c04f1dd51de62d387790ce3157c2d3852512fe264c33888330de60eac49d920f02aa215c3cbc3252dd9157e361855f11a219c441986f322c2215a338c05523024d7490c8983121644e4449455f8d8614943cb86710cf6182c3d485530abe256a3d4d31322d519c633888ca8f2f169c3bcc6c30e17013c26e841b1dce0154891840b222d154602a80510aa11b0e4c988fd064a47dc4199157282e21ea338c3c30f85169e4bd85531532275c30588df0ce6157e34282188aa70154028849f0aa31a54247441f8772107c06084128a9f0154028846d0a97196c247454589fe40da292c4fb00aa013c29294af226225cc26c89928a4b13ec02a804f295e25ea262c2d50cdd045e0dd81168823050c9dc8127090a4fc21efc591244d0f4e008917a8743492406680c908aa113c052861529a50d960089496815b00d405643039c9639cc3548e6a859b177c2f08bb4855b0d3c1c6836484ff088433793bd0a8a16b49cd86112e15093601a80d30de1092e34b86c284931a546e1423d810602042d540c78ab61ea4207407d85be4d64171407b8d0211c203cc6010fa21eac20e960280870ee4300840e80831a54340958e807f08c415081cd0cfa17ac4148827104235a43a6876322ee453c12096e32e4a0ad418a8399007b084409a871080670a7c178883c80371c2ca3a40198f0648c43e6882d098a16c436a40179d4e400c1289006802b405c753840b20290046124824b0ce208f401f80410036005c91a8011003200cc00a88b3111a228c2f0803d115a1a1c79d83a12101006602080430aa254542a740158022006403d823d0496005c91a81f900ee0052008c24b002e48d40088019008601ec03e85a70b5654842df959080ef43f412a909c8067092c00b9235003609240088779006600f4500857713d900f600b824b00220f4a019c94d0aee251a00ac017002a01dc11e80c71db6006403d823d0496005c91a81f9002a01dc0638671007e01047638ebf1cfa093c1558ecf068a3b5a00bc2490496005403b823d018e004403c804100f601f419880330616005c01e899112be287c18180c322c609fc2d68ed6807b006c2f08017049a1edc338401780f601e4125833100660c2c338824d053e005c09383190036005403b823d018e22cc45694010bc20bc496a8ed9032a3dd2019c671049a0a7c125833100f2005c09383190036005403b823d018e004403e82cd08aa00cc4598891112e19ec2f084251f1e4b540ca8eea8067006c1248671006621044af403380ee01f400882cd08aa19c4126829f04960c6400d803d0066010c2a9840108061354ad282ad108a26444e989b722fa27d2156c6710bc2097e33d961e849b092c198801b0ce208f44958841110d006e1258011049a0cc400d8920849b0044126825f13ca092c2ba82ad0f2e2ac4124895107a701dc01e804300fa4ceca9085bf0b9a100c203850f08a9006e11e8011114e092c1268575055a27fc0f0868f141e097c4f285e70032005400b801b191e19c418c82330abe4542156c23d003201ec91a880d066207da126c011003208f4453824b0ce201e403d824d0a4a07e44ff82ad15621a6c27b811912420c2c0f082f121150ab6125854b049b004412f89e500ee01f422a824c84bf092400889510082458a126c043007a092400889510802135450786712d1607344354249849200444c2824d085a25dc03b807d079a1144125807b0a4a2604166898b0b5615ec409424d8492215411e8249112200444c28603132217b4338867b00ee01f41e68451007a010c03d822f05020a6c71f90ad1b120f741e991e2849301dc03e8011079a114411e803d008201ec12488a7083a0a6cb0488488493)) (q (ReplayFast.packedGroup 6 0x29943738aa7116248ba0dac1b7036a074447684b50a2e190a0e8c1b7036a229c4768449287d06ee0dd820303a24eb49df48b18cf62942373c69b0dce45fc51e46e794fe1b9c54f88cd151222c453280c311891b9e37388d306f2238427c8a8891c322c453282a304660c9c8b387810f564d2453f48d39162185c34c82472a2215cc013802b119a2a240ae815714fe07dc0618ea0919b13e437348c583c21824193823305464ab48b341f7819e0334013808103ed22c61989235153e570455087f926aa2a8c2d1857b147a0c8487e46e78dce522c53246e7a62e2a7c3768a3d0c1207844588aa30d224cec373831914fe173406182330546096c3a891570fd2459c0aa95b1151122c6a1086ed147a4c5c54f8aa10af657dc3f7881b2a262942456c4f723f522ae108918e913f142c90d86d4913b19bc236835d000521de0618c2c90e32f0c5c5842d175921ae40d951290cf0f4c8a347f783ae1fdc8c848438bc610b4b31480f82ae4c8212fc31b04bd1fde2c4916e8feb58ec23847e7893e126c54c47e581fe5c023edc5010276512a3d1c0df29311dcea4d83d927bd1dbe296867f0cdd1d9e365886a845f1a3434a849f228e01041758575045d1b8641c86df10721b842db86510f06459a3b0c3a329a91d26370860b18551a5e32b8310853359ec14c453f877631bc26d91b88a7b06b40a9409f813e02f20f6c1ed0b2256ba28fc2812a8912de01a803b1cae39143548e5287fb00d401c803b006e3c5c70283fd1e290f9e0d781ab11d90f9633d88f08613165c31c42b3806a00ec1f242438d2a129494841e38bda078a10cd6690a3501862258b308003219c0008061043227cc33f82431456462434888b1095e1af436088f70aea0bac1808929064e0c22121c8670432018400089f30cfe129434a8c0f0d8223dc2ba82eb060224a41958243106a4cd44c74243853e1a2c3b6822f857e047c8c5421980c2000410c822f0fee27e433f8c0e845f08bc12189f92312227408c88e1101e245a121c2430aea178443385fd095e14ac498868f07ce12dc2ad8379228e14f48fc82b3137225943b287a103c512de3f58761228e0ace01c803705d623fc33d82b287cf0a7c47f42438cfe00ec001824286130a7c3b742438d221b24184422f90ce14a401d8003045e1b2434882430cfe0c26252811909ee123475b968c8487597c4f1422f806a00e401d89f9108e28542cb85f3065212dc43e8995116e25942f7822f07721fd43a4879f048654ac1f3421990ce0c243458605043112de33f85972c52542444684b711e9086610c867b1199086610c88cc87d713bc28f430980c2000443383eb0612017c48b9335106a12bc29f867b11c114fe302868b007200dc3b191c50ab615d436282eb11ce2382184c05f0076000c1bc84a50d2a1a048a380410612123c093968d177e00aca048ce487d7219c1f58060899b20cc379970687d7154c2528695252219fc36082eb06021af42ba83eb0bc21674302889f243220dc26687d10cf6189420e91f9118913362f0883710661f4437986250dae1064b1c43eb807200dc48f88eb0cf60a7c159875f227a4cd2030c00110ce27ac1f5806114490fae50e8529023254b4b2f8c631312249c4558ab1063207842f096eb046626b49a2892512ad018650e868b23f2255c2f683eb0f3e44f4ae889888003000403085e9143a23cc3f287a307d7078c4d684f3006a00ec26f849b099a0edc1f384190366146a030c0010bd20f3429a80610cf223cc3f287e70f461d9c02f81e3095e1a041f584df08da07cc29ec69528150fae01c8037121a451c46982eb11cd078e01a803b0776136c1f5406180be24a4030867d11ed01862f4803b007214fc3f38767228e00e401b82eb11ce23da02fc3010d2e5ac2000c86710e223e44ae88432c5a28348c48a2b0d16177c29e87dd0fb647543f38767227a181412386dd0632000419589288003077c000805f00c200e401b82b70602078c9ce88f70e760a7433e877305f20aca421c8b1124a210c27b8a2b0d164d7c41b898f136a0ef4b6e8876908722c44218039094a23dc33e9355125251dc50684431159239e14f82b2918f0c24183889f118e148a438ca1d0bce23cc3c3882711ce21c2478c039006e57aa473ca1d22c223c229ec039007615dc29e43e5885a0f92433ca0311ce219c2f7803500724584414874d0462091247cc5e7250a126447947a5a64e1e9499448f586121b12479c039007619e429f401180225bf2476c0112ad523a60088b7691c700448b648df8022488246ec0112d35190e008864291ab00448ef48d180225842467c0112add232e0089542918f00448c348c18022549a3b5c0110ed522e60089242916700444f748ad80225102453c0112879228e00892e8913f00449834897802244ea448c0111b051fc600887f0911b004491f488780224762442c011239d21fe008919680630044018408b8022022a1e5c12f0e3102ae05583ca8e7f1cfc00148798d9256d2439d2bb0336064c7b0401b81b6006a006c0db0019097e150825e90df01349434745840e1d12436c321227d1cb6190872c90d71a0c75741078bd6041a021c41d0085046634d811884f708c413d485d8cf65c9242cc533186d215618d96d0874b13e41d2484f8bfe5ad2073c04901cd212627c948c851f0cbc14781eb04e1) (q (ReplayFast.packedGroup 6 0x32be2978081043a0324066861913d1303e607955a99571a0cb7b47958c3a23c44ca8c370642210465182f10f2a427a4abc23112ad32a634196f70061329e01380a5278932965a08b3b09b22cf2651cbab084a2e52576caed29121dba5b4c915084a242a5b3c61d16d216045b3435b86b600c2650c4d909ba2f6264ec2ab21a524a64948f0c8e873c1c3a1900699370eecb274c998bc21794b294c978bc250c4a5f4c8fad66552463a4929a02e0aac7fd48bf89e2101c1ff80bb08a91c46099871087cb24a41f288be99070ecc9044ba9806e00ec01a8e06942f285c5d449df809a277a637c1891f9129465288ef7025e3c22630cc611e8a06347bc4c61832206247e54c378c3a56e4212963c981f0ecc23b94e2977313e40ae424d87ba093250bc0e1142d2ea650b80e501ba389a5bbc037007200d47024b4b8052555a5a4c1c505a60aa2598d0a921f2188c8774aa59d663d7c0cd9028931f2a94106821520f51cfe32f873e8a87263c2a14b1b8cc211d2532ca650475188631088f1050223ac53b95c514912a9e553838880fb1a7403e4b03842208148014aa78a6249e248bce9d031e3d0a071c03b01c6245a4c5c049154d10e607084388a87150c4c58e9703363cf2363c6c7087128260998a0893cf082c1088ff68d8f03944f3424da9da2c0c00740b1808e02c2007c03b0e021c341ee9485001e1b1a058c08f006a1c04126870d050202c2581c70d27d52c06a6e803095db24040ed85330cdd2ba6100944713452b76106821520a5245e1ca918e8a6f245c0ae4335866a0b7a1b3c0390a6e0e641b3424d849a1c549d54aa7809a012c7b44aa5a0b2083c86e4a8980922a22550caa11f7d26564ca8a9895473b447df81951ee12a8680981891ee124ee216842512752a7e8e08a9390e63b74815818f1f012a260238e8294ff3d1c0c88fcc9403280454c4a73804e2996015815c94a304d4099812b1e9d28f66cc8d970cdd28b6a4380bc931f262c4c7819303223a02513c1af08a9289618e8ada873b0e74893839322210e761ce838f2235287e0d781b32d29285e50b80db01c638fa50bce2301be40224ffc9ff1d4a034c7114a159f623ad40ca8f60941f3bac0c78f8e941304e40968ef8940b552c3384a03a1ee140c8784439a72a10e47654a018af6572a4ffc0db01aa37fa0d6c1ad0362022a4fec50321710e5e2f08673072d27ee7689013031e3dc24fcc3ad06aa07cc2c5838893eb136444f49f38b86175420249efa50a19e49cb49ed9e1a3c040c58e78928304bc4a049eb8c3256124f2cfe313ca40e24f4c239255209d2478c61d15ba23c457049e781ae3aaa4f2c1891f1d278e11f80b493b338544ec8e5e93bf011c745412181ae03746fe40fd81fa04824ecc3930e95270e07089c293a73e740c78ef4939b064474949c7831e064c7bf49c381ae3ad222bc0ed08ad26ee135941085ef04d417b49b986520a4c2c249b782ae34ba4dac3951ba526be23f8bbf05aa087a262c4c5024d26b616c8126935326a4850820b20b126a6106821120a1268e4d189a90426081484649a99346420c10490a29347081c10a82112109267684782052149265e2ed84cb23a12656558842d084a2f3a4c8c69f091d09ee150827b2bd21eda4c7cf411f46063c74d498b931606640c681971d05262e2a1818b03123a1a2e9c98b0ba60624748498b9f5a174c7584989840a08447b343fb826a0fea4c2c985131239bc1eb8e5893130f641ed910a930b441473283dd22452606701840b1cbd25f673f840b1e5925de106821120a925be73f8f03032a3bf24b3c369006125962d183a7235a54da22bc3a908ad257e11885ef16060c3a4acc67b22290d960a680f506c91f8e11887e292af0ef430091e092ab17bcae341c1838207524a9c66108d9254607883a9293d1c4e3cd87128ba7062c2e9494d810a582a4a4ce991f3e063c79f4917804e245a4a3c11f096606240c78e9e928304d409c8ef6927b0a841518b36927307142b94933847e045a498c5051fc524ae1518b26924f3f247e583d91c3123ae21688ea92430c6c1918b8a923f407c86d850521ad24762ff8b4a9233014402982de922f00941544913a2b25b02487c053043a022a183c1dd283e0c1c362490da2e65b02480c1c303b501b6150806c91ff08c48de48fd84620c5a47ac6030c0217f457646e381861b8a479d3e1224923c6580841d15d123ae20e8a7c91cf20f4932914e8537020c044829a91c31a54b4848d39f7e3f8c3118ff28fb30c745c546e78dce1f62466c8cd175a0c6c58348cd86460c7c567463385424e14a0b85750f021dfc3628d690ec60bac319426984d249242ed48b186422b223ecca6d06362912373c323063e28d2366c3bb09ae130a321c5b10c921b3425f44b58cf648ba0dbc1b706321b9c5538a51154a332c2d38833245e299425a832f147912d6373935d154d06de0db8a890dce16d455341b7836e2a9425a892514e512d63738aa70bda29fc528860b17724ff20dbcaa50dce2a9c54981b709ba13645399315151106de0db86e7154e0c9487b4263864a055c3ec41b7954a06dc55186730dce2a9c34284d5064a452c9a185b10bda487453984e9151106de26a8aa5036e4d2c55286e7154e219436a41b789aa2a943738aa7036e05f45288263147a0c8c3cb41d1878e0f2401841b7954a) (ReplayFast.packedGroup 6 0x8961d99405044a16b40408401a5de0f2a1cec4a1030e11945fb8df908fe2efc26293b90699071e6a885431aa23434226868322c617546418223261a4d02034c00d0766127c30e847b08f211dc1ce840102d21efc29b86cb02b6056403485ad0b4617e410e8caf0e3e15ca034d5bd02c21b2c0aa847908f618743418cab195211d4b7788e300d2071c2a0829d069a265c19b826f039e283c61b899505e2244c43845378c3a127c006839d080205a427d847708f21b244128cfd06621a0c29b47bfa7b250142d685a3043a15ca200c47708f211ec30e818708c6046c23284010f7e56f426896ef02c217142e681d1127234123dfc9e515421d1627d917f0c411c7e507861919d90e76006849f0c3a35441ce854382d234aa1cecd511a1a113434191630baa088c98691a2844b1004231847f094210044f98c8b08c213149e6834c801b00340bc800d093a05b46938d48801b003423d8225073a346a112c00d08f608940b48bbf08ca150c1a693b90c3f338c6a745439bf226ba112c00d08f6346c00684a1030e4704085849f08fa11ec23f861d1a525a8c338832f05b20cc42b8844d25a22bf45f79134801b003419e83470a86332c0ba816311a633941128cda8a8700341cec61d1a4500360068d1b001a11dc6658cd3198a285c1ce8ce5025a33540b48ccf0f7e4efc38f87330352140c893821313f90036006861d1a420f2eb4c904686b741fc1558f38801b150c0b4861d1a42127c5498339001a11320dcc1b91a020a0457f41b999e2135c26e8d24801b18746908cdd039e1acc4e989fb04262a4c0aa847713be048423c849d079a4b441e595bd02b6056422a93d500de07741ad8b77001a06e44e9861f10e62a4c23093cb10b20a745a4833729f6278c1238c8f0e8a19cc96a43cb879a1acc1098a7303b62ddc48b800d9a060f2c65b86fd001a276248bc46107ea33fc27d45438c3a348423b8d0d0c3a113409083cd096646942a18a15122e084c19c89489aa34f549b24aa38c422a8a6a4ccd508f6346a171c8cf05c5351e7f0818d21dd13169f884c4802308dc00849ef8bce27ba131c4d904c5147e2f2851e9a7f1784b3240fd825603f256ec21115b90dae1e0836a801300e400440c78c0e031a056c0db0159234634f88d09a6339c411f907e9a5f3bc4822818b1fd9338e6d9818d1a5d278e67190048e8b1d1470a8efd1d2a3d9404782ab13c5338e7b6818f1d91244e19289128a6f061c8d193c10a6d2a9667190f0939b2a944e389cc9227244c1884d2daa52329414088f1192e2b8a695d405089934a6a1b844c9a4f18749ee4047809a011c7714d2585022a3a2eac5c30baa101a691c3af144d3466339970699bb353c68c818f19b934860769694996f3c847938cb71e5932f67f583931fb10f2e80f90131ec240cc8178211079500f665e90331e26407c81c8fb1071e00f25f5d04721c24314886911901c22faa112cccf11a6334c66393b107b6037c1124d1f9fe243ec68ec1971f35346e89293d72189344e06a80e11d9914eea03853a99171a0c9fb4c779a16448473683d92211279e4f38ff5041a401a5f7cc8f17de16042bb8c8b06be2c525f7cbef0af62c241af8c7697df31fc1af8b0c941328245f74d1183ca2e6a686c4630eae061a685cd0b1caa0f5c7304d0b87b60f7488045bf8b7e171c1394d0982663c7a0e8c1d109a1341e01b929495fb177c2f281b694a72bf41408a529987330c8204bf7a46e411a5f7cbf717dd34161d995370b4533ce0b3894693ff33cc8494121824227fa28ac515089933be67790409a070e641c990fe8ba7174c7f849b58d6626d44c48fc71faa08440714a95836e15dc5564a53836e15dc54a4a3f94a628fc3bd8aac9a0328ec52795c5153533fe36486e523a1274e4e9904899fb0ecca714cd186762a4a2a4c1c10a92176a412d235076620946684cfb9ee206448554cf784d6248a67ac0d501b6380a679c2bb1f1533c626e84d715f12bfe5828af509b62b8257ecaff0aee2bf2677cef1031e3e5a676c62113f5283e507903899d7407c7b082bb200933a619c86e8998f04ac09a8f749607331c84349b5a05e38bc8098fb1160626d24a4c1cf142a04e438c894903123e2a673c33d030d0486070812099cb3e747b886231f1d338e31190fc8d8f16fcb22443988721b1a670c301066201f266fceb31f5e06547af4cdb832e43c266bceeb1fc606547c74cd5998a234c0c489e51542188c7ce4ad595aa3ec47b081972055334e7218e730c46399203ec7f900f92b5656a8fd103223d2a56ac18d15a9333e6678f1c99a348d497f834c999f3cec3118f32999b062c76e4ccba246430c3119132922f245c0c581891d1133269d4894693132ea40c489891c2a26d47c24cc780962ea472190b1214a3efc10389b4993b41bc64e8f2e9977088c9864947942a251c4a4cea1031e3d2a4a3c18b03123a52259c9490966062c0c48e8489673a940ca8f4c884f32ec4a38427096533168ca901299873fa40c48f949983408c7ab81971f4d32fe04e80bc92cf15cca8881c523250ffe2e085d107fd221e2e085d1080d0d6e443896706b5277e02489de997b01340248f549977251c7a44cb9aa4a2d2a65bc2110e312fae09c871894a30b640fd4a098b0215ec5f546b394122942358c6b10c8a1aca659c23128c132c6293852918ed)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d6265cc52d0d064f02498c9311f6132de71785051cc932be108942691e723cc8234cab8b3616640454227844e411a654c46f07524b8a574d0f109fe43da39ec3ad121d1ae6574873c8d6b1ae435a866e9223553c013891099473ec475a8199205529fe7bd8a7e993343ec0c88f9a9923179cad049e38aea0bac4f14c4d8cf60a8437a4c0f80fe11525f7c131027a3d3a5f5c139025a3dca5d4c3231a692dde280912e8f771eecb604b49863a29b2581c1f505bd2c06192970495d306440c98e8c954703c465f4a3d825e3d6250ac16708dd11962f7846493e707c413a49e585fe0bf404549e38cee26d24efcbff03ca2e224ecc67326cd26d634292250d59265633a86ac8a8b15144ca49899312586a49cc939226126be340846c92bf455c379895e932b265482049a391da1af24cbc4470882022a4cad1210a0a44a24c7d0f50a0240aa4c5d3b90495262688f903f09fe40e24b2c681257915164b2854520792596280850322392526078809e8f8f0ef43e396329273411c280912c926717142e6863e92430c94b63941686cf000c1b387191ab9245e9318b248c431884639407d866248d403e970d05bd244e4908ae491d717dca9a46fd8dfa5b2a1eec00307ba0f5c6564887864a221a45fd14f2d120ad2443d41722b24dd21d0c0ed074120967ca8eef1fd11efe88c91350aae426a3cdca731696042c580479599e22b7c26c8ae28e8b17bc3a2456b8c2216442b5474584621bd23a0c741201a0374714474181c2036c720471f95d2263a384c3af29a91bf61d983af0c8109968858265222d1bbe0018399071a373a359c2a124de57045bc464383d60b7a310c1e5175517e691894c28b9705742e94573a22e4fec84c45618bda137420d889e8a871b5432186d28a6f13842f396cf1051145615182a116551316ade81712b7511962f381b688c32de422dcab3064a505c918883b23ee309a036c5eb00d900fe414803f2e05102630585f10462505c91492310c9a4ad2200c31d05110c46ba389e085ab4a6412e400d893a0032113c18d21f50036113800d009e207c25088a2844f089c23d82d4860b17848e6856685ab00341a48cd0844f003408bc33b069219c2034c321263d00f62f094cf0acd0036006803d02fa01a40b88d331a9a062468b4069807a045cb33800d02fa1874001803b08b611f40c1844d079a365c6fd8d4d19f2374407082271a0604cc0344117801a05c430e800d007a14bc90283b32e3e243c29685c908124d340c181851b5236046b38d3319f25c8c08b403d801a05f401e4225860a093c1298ec8837306e410ec21d032e066474a421d9d42066c7a541b99dba3e040ca8fd0807b00340b8800d030a100400681b90c3a089401e934d09e21a7c16a403d844a1004006845b094206e424f845f043a1acc50b8ba90766187411e85ab121e08044f28b0317ee11dc4c5803d136a10b4188421d8d3e0874112840105ab00344f28bf71542139c3a2421d801a116c22e849f0372187410e85a30bee341210ec00d08b6100420184e5044a11740dc849f0c3a1a7c230821d0aca4d9424882d522c5118634f857308ee2fda200c61d001a13c428a43f391961242112c47f001a117423e847b094237e411243f1869e0e341c0439d8f260e021b1c61d27a90c464c58aa10d6626247ee93b51fa90b5627d930d10f108969f884c50cde3134163834c837300340dc83af0c3a14541fc83f107e622fa0e3c1710ddd06e6006817102fa3522034c04d0dfa01ac3a0879b00d103e610782151346075c8264069869e0d8c1c0400d8c3a0034297852d00d21c24b334069801a000c1ae861d075e127c0348179110e5362034c0030a5a14bc30e8d971be23534af6821300ce4ce464781a509ba37dc38c84771ba1003603481630c3a127c006806901f20ecc0a78179068e0cf42ba81c7099e05d40d7890f044a06e42d685a3181e507c2fc8311218a37e465782d483730ecc48784cf0c3a1a0c65584752776347c188805108fe06e4100808a8623430c7378f371fda41f486f8933213106e66488c99218a37e49f8812711c6023469895290372091c4758e652c12509a16acc9904e2213c0dc8d2c844b0ecc64585a30d3e1efc23e8d1e81f305d407c41c78c3a127c00683b300d2053c0bc8347067a11ec23c847702ea06bc48780f90f7e071c27d84d10bb2173494c82751546335a0e3c2df22fe4df43ca8cd681f30ecca6c8c8b1aa101a6034816d01f2071c034800d0766127c30e84a102fe2fdc23f822527864aac6fc8671098a1a0c2d685a30bf2020404f91250c321882112c47d08fe12841d980bb280a243c2d193cd0ae60d342e5954708c213120e3c06902da11ec66440f980d200341d98d2680d3003424f861d00d2071c250839d02d232e4112831100a211fc23e91c101f21b2c95c95d311821734471970b0d06168a07cd1c102160eccb52815d01f2521c1008229051e0d3416a840108c226145f544018cde28f43108de08623187424f800d00d2071c1ce8169044a326465c8155076615d420095bd2572574c0ac81610bb217340189125186e0f2c1508923253208f40f8933711be0c6430e8c37132a19dc18892d50efe328c3dc9512880337e41d9861d079610042d685a30bf232ba200cdf90c3a1a0c23a854108ca1a7c11e840088cb12448e8856112c9) (ReplayFast.packedGroup 6 0xd9e09d81311ec10b5640f800301d60b52188c5fd2be50bde1908b2285eb000c4c5420d8d0a1ab2007c395001d079e18c8ca283af183468240df89d6037a0e1c661038502be0578cca81f315d407c414b8c3227ca077c4db238e480c32283bb0c9e47ac25f40e5994e4bda071c21105ed037e2fb88dc81731e5457f40b58bde1f8a033c20d0fc9000e0eb8d750005003e1ec80df2936498421e40039ade000c1ae852d0a5e14cc007807300a601546b380672a76352c4f081d91a81019e007805101de35bc6b3805500a6011403983ff0a5a14bc29980b5138a019c1e681e703aa06941b3406780ce003c1ff80b500de01d40eb800306ba174433680b928f20f7205cc00f00e201bc03980751459019e033800e816b35bc0078d6700a2013c68a818f19b1019e6b78d6700aa1bbc02880ef00a601140eb80030076343c6bd8dc91bde04b4104834f0aae0e74378400f83ae000c1ae800f0172221408d81d70e7d003e033800f07fe22740eb86bf0e7d003e188800f0aea17242e0806707ba1e32033c1d702fe1cfa007cdfb07fe003c33295fe801f22740eb873f02960c441ff8d6f000614b429785330a62019c6a58d45295219941d98709121e0e541eb80e5273608041118d391a7a34dc025811b006202340bf8c9f2e62003c05a82f514e9019e0eb873f00060d7429785330a62019c6de8ddb023600c4046817f196a1dcc1a780a11b9d019e03381d70e7e052c6b780030a5a14bca54866507661c24487939b0402088c0bf83dd01c6140c6ec8d771b4232b423b804b0272225a071cd6f000614b454c894317be29c459e945f05ea07340718d60912f35cc00747099ade5b62336cd6f0a5a14bc4ad894f0af2252a1ffc3ff113a14446fb43ff913a14bc29880a10e120c440eb800306ba0ffc2e485c10cda352c6a283d70f1b18e46b7852f0a5a28245f68c8717e90d86ac983608cdb019c3848311000635e427e85c90b8218e4001835d1b7a075c1ff8d6f0a5a14bc6fd8ddf141235bc001852d0a5e0f5c3368bed17ea1ed4643878d27ca373a384c89d1ade52a46be466d87ae10f2188cdf103af075c6b78d6700aa014c2968869062119a6037807508a919966b793ec83af37dc0be81d702e20cec6a68d33031a36e232fc0f7075e22e20ebc18302fa197c66081851a7605c423b86ef0a5a35ac0eb94671a8633e232fc4ed1ade330433285c90cda19a429685c10a5e197c2d1847b030a05c427888970e1218fa6becd6f0b9214b42e0852f0c7e168a6bcc3d71bbd35d60ba873e8623000c1ae852d0a5e577c1884d7380060e341ca8dc48d7f0ebc001835d0ba251e4384806f0d7d35ae001835d0a5a35aa67ccd4d19f21c446994d6f893e2276334889d0306330269dc0671a76037464f40e580ce35140728d3a9adb00d47104009847e00224e2ca99138a15e44e44d6babbe5c8c0db4d6780ea01ccb844d658766123a6b1c6131a59357e7289061047e42aa6aed4231a59164e20585929ab3184c2fa83b5014d355e878850521e934363398d0c8c5b18b4b5c4cff8c2633fa6aac5f30bea4f1c3c886408eef265c553475b8eee1d6c1454ccf8d9646724cecccf1339328e6518193031a3a826a9d16b09f5029e05385da9aa317cca9a4d4989065672698c6a9226524c64988fe6938f3b6c4e390289a5b19049f4863e9a570aac0044ae995d243d2694c63f17d7190430885a8947b4b8c1d6846e82a712840a948cd919a2fac51e90189a4f534427d42e58d460b92239d34d08e6168a474c49111d21232692c03700763c9a691d0e31e760aac840447386ea1a0c23942598c1a096212ac2252156421c12a8ed0996f32dc7354aa78b8e495a240c481154d348634a92ae8acb1594b954d099a4204e46844d21a03604d47874d1f99564b4268dc49524b210ea65fc39f073240b25f7d5710062074ca584b2d806e00e4782491381da4662480ccbf0aca08f2466c13b17dd0fce34f83f290e3244c4668871085a0c6c58f48eb95322d940f28b2c838724040e188ea9a2f088c0ea4b098af6160458447478e8e55f2553c3a7154d09160e685eb0489344611895729a1b15ecb0791cb1a7d09ee13d93849a0b0c8c2fc965c807b0a0401e4d0388365942680c5751a01164e1c78592861317cc184424b8602124c12543718cfe16741b8453b8bbe14ea28fc57b0a3d34069688c8499ff17cc31f481d8bde207267ec61904ed33d63398b7f0cf6325213dc31904f533b654081e514bd27ce11b89f2990b323c6424917a4aa245a618c6730d550b0e151932118620b0a59acd11188110a659a81e516f90e5e2f086730af61a1cb8383971052209c3f787d10f7255fc2ad86252af61aac102837b085204f443a4ce582aa309229bc5270a6d338e6198b99107e2bd266ec68322dd1a5e34b956c8a3f57dca9f851e99b717dc1ba86832a6933562c0936283fb0f241e381fd006101e62f18078913b199444e4cd38c2a0a4ca484cd1a50a1b442f781b6995f15ec1cb4add8d2619fca0d420b95ba03e482d820b21452a9655290aa9233023c1288cae85c724641714ccf840e08448434ccb99ea034c75a4cc99fbe06348764cc18cbe5d140014cbf874e520c48740f9842603e2607d01b1e1e0aac7fe489d8cbe19b444e4a65810e303a054c0a914c931866308cc094ff29fc7d49025032e)) (q (ReplayFast.packedGroup 6 0x29e05387e5019103fe75686d081fb00fc9fe40db8d46487c0fa91390c32505411c838711a2233c09282e881a31a0c018836d1aa102be08592b0812b196c236406780ce3b641a38eb500ce3b640288e950672064476e406780a6014474a8a25012a02bc0338e7e815f02540298051144a3b241038e95025e0bac02a8ee511860b7c351848f08c6117c7708ef1071a0344701824d01ba02bc1a1804881a301440b98cf2812b0084039809500a20aac73f817502d2251a04ac1d51d81019e39580fc8093012480980671ee202547df819701b502560249013012a531c76840958092404c0338f710336036a033c16301a242e40ba8f1d00ce04dc09a90bf214a0ebc04a406782ea3c747df80ff01a242e40288067214a0d948638095075e041204acfbf0682034485c80f500a2279404a4105a17e0e7c78e83a9074642c485b81150e3a1c8c3c9878f055a4ebc2bc838080cf05d478e8fbf01fe034485c82eb00ce0e2c1d783b1217e4a849d74067a18a3efc16890bf0282014406890b901ea022c17581751e3a03fc58993af2542088c4879055210e019c15c80db867a42aa068c1751e3a058c7df80ff068e429409a817902fa390c86183db27661e8a04ac141024e009485581af012902de110939f0cfe0c2a04ac19901923b42049c3b1121d01260d180db154227ec0df8f71218a53cc85c8105014603440248cfb025a36540b5820f218627f48c7827f0352082472187330e6e0f6c92f8799016e02cc21a843d0bca025404995790c0254ca107c0db034605c45504209841e082482a9087059226ea13fc0db03464ea44fd416b8346036c55081bf02d6068c06d8aa113f653cc4fe8b3c837f00dc01a8f1d02ce390a0b5c0db1ee243140d189fb1542028c068812d29e642e4082804919f6463c67b899c820b0e6c1c790bf08ee42da06dd0c505a242fc0df8fbf17960b4485f8483216e06fc7df816b1e3a00dc06d8391009a04b4082918e81b7036c06a8e4327523b42082c485037e3efc0828d9904fe42944ce821512ee431ca3f860d0b82048ca44427f890a120c0828d9929764be438582c72156421c0c9820304123b4482a90c70d6a09fc04192ee82d70134096816702d6390c861803501b614040318b0a837f0b4485f8483216e0e440268485020a04b46cc818b031a3b4485594bb037e158c78e8bbf05b611a423590c32162140401d887501b6034404d8e428ac742fc1c8804d0ac6069c3884563a17e0e44a3e41bfa14a08044ce821512ee06fc528826b05b2431c2b184a897bf0ea41d04bcb8a022cf60b890c296270e4424190b6820b042c7df818b1da2041478e80fb004a0b4485f80c901da42e4282839b1bd9034606880c885a311ec862412d9b3204ec09c812d026642fc8528f711e3a2efc16882c7043d027e04f85f327912c2e1c8887489ff13fc8964aff8a0a43623edc34f0fb514be1ae87168487090c2528abd08a61a0457f81f30a5e092257fc681094a13b42364abd895e4c42553c051128d29c630d86e891d3049c4744153823a054a512cec905763a52446c4f716dd202625884ad1119201e26c82a30466201c32484d902ae202469a88210f061b5c3e685b1243928260ab83bd28ad15fe0f08fb886f70dec2bf91d28e9f17bc8af874f048121fe028927e85eb563417a92f890db104c3d596c88fe300aca88472d8d2a1dca32cc37509e211b2204c323081115b62f195688977181c29483bd0bde08c46598d110cb2208425d92d286d716246d58703296905363418c8b06ea17dc9689445023a11b41d9808b08ee02ec1b585d5080e0f143c640e98c3207d42b69503160608a41d387f1029a21fc07482708d7717f4657451b89da146a260c325076b218c2d3882122b5081626c84c0814f0ed405341a1877a183c061936904660c840ab886d0e5a1e043c1923901c21d4c3d5872f08b2096c9a49325034208141c7812d0d7527ce34a86810b8127a621684251795278633d937b22c112668b0849919a9197632e847093b327646438b130b022c524eccb0d16122c2a4c5c2a315790fbe1fa83ef0b91253e5538274844f089c7f8494b8526480419781f50b7d252633c96189147228cb7f408f86422892007c08f001d250e33082e091c70c944ec48dd8646276231cc5f3195618e245cd61915192276419915716b2579454748978d124dba01ec603007917a62f485f1036d1df693891ee8dc70cb4371426f84221df417c4269a58e09bc13440038006333a316c0030c5922160018d58814f000c05346b580061ad216dc00305b521e600196bc8ff7000c4a4479b80061e6a2a4c0030a911f9600189e884d3000c134409f8006027a208c00308210e8600183a084ff000c13f47e3800621e210fc003043d1e560018bf88f1b000c471477380065bba39fc0032d191c2600195948de3000ca6e46ef8006466a35fc00329e91ab600194fc84bb000c12e466f80064f02162c003058919b60019442890f000c243466580064fc2306c0032351176e00193ca8ba3000c3fd4109800604222e4c0030bb51706001866e8a6717bc2f68a7887030d3c1c045318c8a583a297c0030d2a451c02084110a5b27e424745038be618f2275d6e1191912fe2ff96d30acd0c46343831087ff3e947d383d91c2d0f76a1996f4873b383c7ab83d91ea50e567a183d91c19) (ReplayFast.packedGroup 6 0x17d44cd804f00ce483c0618155117a18542108883141614a4303866506520cbc18c8575146224dc91e85ef0d1e0a8c3c08cb30fde10342ad400f801e01dc0588a1b1426130447740b180ee013c028813102c202c41e59733128d02c603b8131033606040b0804f00ce014c028816502ee05ec0dc8cd706820d0c4ce896f0092331c101804f00ce0364029897b112610c412880b11c79080e0618425113506062ff816109aa013c033805500a206040b2821d0372335c1a0832f16d21a3436e883323b6455c101871d067e0aec37d420392f624ec997920f12e5066e0b0804f00a227740c0816519ae10944cd4181809e01441e58619128d04c603b81b30ade266c02780510366251c0aa88730ade5b044199157247a215a03bc00f00a648440c080770dda522c4c188931216078484d4077930e04c49088053003e0074027898300ce066c0ca807712164b2c5dc857f112501de02780672422260c029805100e601d43fc8ce10662224c2d5898d0af601da0cdc0511f02066c198890a833748444c1805300a23e047b6833303c2224a0c0c00f0262015402780670e3a15bc19f830901860d0419983311ae21bea098d21100aa013c03980750262060435285ab064222a4452857b00ce446c893840b11250606098921100a201cc19088af063a33844454167884a449a098c3190d3629c2007c00f033604c40b391f50d3a199448583271125059e4cd832d0cca224a098c00f29a2066c4cd800f21e20154875804f00ce0364029909100a23e04333819b0c3a01140108073069e508c0988f25006e04ac0b3859304060754830416780aa43ac0288f81071e013c03380d921f618740b387b5032a10ec7e884dd266243dc26489a712b223620b3c0511f021c849df4131801e43c402a90eb071e013c03380d900a23e040cd861d02ce0604873846308ce43d457481311a35059e06c84370f66497c0ca94b31fa2059c728434f80aa43ac1c7804f00ce0364029909100a23e04022802300ea21a4830803904060d3c8738377079a164c3a581311e4a118c87a434f80a64244101805521d60e3c027806701b201447c0834f0d6e3c940c08361086d06061eb83d921ee060472846b7871e03643a546678336264a19fc04f00ce0154028833e8337003c02a804f00a2019c184819b067f5a747c54309a1e2102c87541d989da5a5a007c6b713260cfc35b8a31242201cc03a8667067e1adc5188613001e17d4923400f867e1adc51886130612258c038806f00ea01cc516802306ee00840ec86b70c3a003c43d833b2c11003e027806700aa102c20d8981001e43fa35bc33f0e221adc18c87230c260c2438e8613009e019c038806f004601cc03a95c108be0cec31f80490bea3554128888f145a2284445884b130a19e426a96188e47184c184897f0bce19e4ae0845f1216224c15180fe8e3b013c033805500a6424c20590948d6f0cfc35b87119336013c0338053018615bc45e83430c2a253a35bc07300ea4844333c33b1ac515be02780550d6e019c0288a0f031e102c7c5433f8aa6013c033831900a6014403980750cce47dc41b88330fde1c4419f856f0e4627dc392840b1f1e425415d892f08d616a438e8a068e4b0154029805113fe1fcc497846b140d1c8e379867319a11c762bc87f30816449a2b7c5530e220c648fb88330de601c4037802300e601d451189f109c2135438e85f512b60ddc5168984867f0c648fb88330de620d43dc860b009e019c02a86fb067e288c94289f0867f1a142b78673067e26d22b7c05500a627dc4ca93030aea15bc5034711809e019c2f987112402030c45a471d8aa61c7490088ae8e231c4438ec04f0186019a19fc575067d1c4618c85f30c16480405a884a8df7435c20590d08ccf0c644c6899326ea20cc379928512fe508c4c188570c0a0c6405a466580a6013caea4619803e007437d460d8bde03fa2e8c05500a2199c24745cb80aa01444c88a0a8ac71a8c28cca2303ca24ba27ac32523ed12c60278051003e00742e542e5853a0b92242c49b10fd11ae02a80530c22540a22fd5c10c264844027807305260ccc97b42f58d6a5be2124c4f925ca1a6c365849f0d02174447082490cca0bd44fc84e7135d10f63009658886b4f6c238846f09121a0c0f943db8a3214740af8ca8875f1b2c34a876e87471624406438d8d32259a078c0f101790e06150898a86cb20b4a5f42e98cee19d45b542df8c020ee420e841285b7182c061886c85a3137496c8829104220ac3d5913d0dee2e1a164cb7d058f0b241638b5705a213d4376948b262e2b145998b7104660c8430481e1169a030c12d87510e4a56ea168cb7f169a0c9430582da85930b4456282c915624b2c5bf85ff064a0b6e05a8a5685a32a641648ab1058e2d5c1688b3f09ce113440242d194ae0b1c5ab84e912aa57245bf42c9858e2d5cadb8b7f15320c9452b915510c60554410920f26fe137459f42c78b6a2dfc16392cb15890b1e16485b516fe0c8440382c6859316d41568b7e858f2ccc19895c1169a36dc55885e12dd50ab654c827f83662232110c781106e4572107c4d90413159c41087c522ee0812103c4b12d4106fe09c80e181c222aa0b9c1572c8e1e1447f416b8106021c04488e882831a8c8d5878c826f0c94047412f867a06e2096d02b199a3f42082c7852c8d))) (q (q (ReplayFast.packedGroup 6 0x5a40ce45a1a53e119a2cfc61d14c9076611c87e50d7e09da0c7c877164506065ac8ba105e2314a0a3d7390d9e5cb4601405180a2409a079c18101e612bc26a85230896112403340f3895e1354b5892eb27b61684079811d016103ce07992eb0b3e063c0ec40f389aa12bcb5893db25d618dc0ec80f3028e0582001c1592d26000a0c7c18f0b42545a31cd02118de3dda319d4f30795186618f877c8ba34b441ba85f70f86101c1d893dc83871a0c1ba916303861f8a2e5d21d0f0a4d422d4c23102ae460c10283150f9a192c41592d28b3b055c9bc8597a30620843e282048b270ea404a457f8d161d522b9c3b904664ca43079206858b1a448ff928108a60b122b7cc430c662a3a1c6c617071905ce18e81728aaf1a0c2ab454f8112153a157c677055d158e33a881081d31a84074443b887635722a4c54903b9156e1a291468ab30c8456c455786e6080c8b744eb89d632222a9c10d0cc5154686590f50d5243f22a7c37303aa53fa2a5c65b12850bde19282f68a87437c698912a8a7716743624531824e04343f14519866244da17ac261103d086e20886610cb60b3c10d870b09060bd401591b28a27536c3c8450382161c2a00dc23f003513860268391037d124624d8ca8843f0b5c16e821e891b1a04208914681431234050849089bf163402044c98bfe59ba261c829106e14c490144b1866251ea242c46d235a123a240c581039a14ea235c321077a055cb7586530c8e193432a87c887b7137c27994292a4a0f6a233c443157a2facb38445f86ba453a22ac39f26e51146af283250bf1113e212868b239110ee2cb8502858f19ec33982c6886f179421e443189b2150a210c0bb00dd103624992c4858b1a0424f8041228e0b1439484110902123a205cb670591015602a901c87ef05548a043f3864a02d21f3c1ad2e7d0f5e118874e87a70c948254397816234b21bbc6770d0a31c21b3c36d0061036e09d9372801f003c06d414d801e05321b0c00f1011034600780d081d3003c074434f801e18e21a1c00f11450cfe00788668613003c32f42bb801e1dda132c00f17dd08760078d1e8407003c65541d1801e268a0dac00f132d06b600789e48337003c3cd4195801e07420c7c00f0359060600781b482f7003c1f34177801e231a008c00f0021058600788ec8283003c3c64131801e237a06fc00f01bd036600788d481ab003c46740d3801e2302058c00f0ed5022e00788b280eb003c4534073801e2242018c00f006101be007808a80cf003c1e940638f725a1202acaff21a90146879850521dd013e7c98f610a0a3e3a022c425113d008e501902a804350c48df401f8c020e5a00ec67b058d003e2a9800f00aa014401180450ac61242007c0510046013c00781b30795003e011806300ce0114007801d243246044e480731229007603389a100aa0144011848b0926011400f801d004220d48e387b9128a154c27887e707e61a143398c312c962712033c00f00de01d422a804500ce1f543e991db227a48640588611084102c64d3898309b245a2033c00f00aa0144011848b0926106402796990a19008e02286d900ce06cc27d80d30926008c03381b30346011400784190162055406a850d0faa1f4c8ab913d22a503564bd83250c1602d443040d380ce06cc02a80510a96034c05884c902be11c2069c0450db2019c0d984fa8047036403381b3008a1b6406984fb008a007401186cb0aa2050428c40d380ce06cc4eb80d3034601140078419092611e406a40d980ce06cc4eb80d303460114007841900aa014432d854b0926035628680d50fa622d489e8665065e27ac2a740d58a1a45949ae40d380ce06cc06c4067808a1b0c033815524460112058c00f00de01d4907844e80ef45cc36d407380de01d4235845480c7003c037807525ca113a029c31b100d011602980630089019e0278aa680c7597c03a800f00de114427b92e5036612c2022c04500a6003c027805100ce018c03985111f26063c81f4073808a018c02780510795018e029800f0a26145c896404580a6003c022844312d6018c289848480c713b451884930a3a013c02884f3137e136c292404580a613b4249800f00a206cc03183670089018e027806700de0154028807501aa034c717854b08da0fdc22840459436014c27e81b30aa628a403b8493108e011403980750b9621d42aa857b00c616ac8244077809e019c02a8051072220c2038c169241d014e007806f00ea01dc02984f1089d014e029804f00ce003c037807508aa264c061845f1169014e0278067001e01bc03a805308aa25ec061845f1135014e908804f00ce003c20c806f00aa014c028807510921a6c2a98455089e46ac24980b121323e5c88b85070fae1f543dc91db0de613840388131130626342ac8557186104c62068195098501c6038806f00e601d44d389b3134a1564339964a8163013c03384d912e6030c22f889480ef277403b89bf146213640588df3001e1064038801d004605843418553026228a40bb84930ba2050449b890505ea57d20bbc553145219cc26c81310aea0154a15850712d61f5c3ea83750f72476c13286ab0c9e496a0b0c9dd09b2154c0398075026216b42d4862b084104c602a805329f615cc50540d98cd2003a058c00f016213c44b540b180de01d4a724077801e01bc03a8455089e) (ReplayFast.packedGroup 6 0x35b2289c9db0646226222bcb6315822d944aa8a4e805f00bc28943f587ea115a3a7c02703a9092e058920080ef17fca0c842d0aea092c03b4733894a06cc27b8ba680e712bcb58807302ed1cb63fe92d887f707343c3876326c6453c41e82b5042a0e641fd4105820a459a388c01d156e1c4452047298e522a7c0964729929a53ac0758e4715a91c8e19d8048803b007439185e50e523254395d5c505911ca6301872588a20b22391c01d16460e0c590401d8bca187400e8c6315321c8c59082c9297e20a441087ab0f8a45dc1189417189a05541028199031a2bdc5778601084a011420984d5076e1342391c71105920c84a0b87810ea6570c615401d86760cc4024828116422b5c00e95b28e3b08c42f7968309b61e04414965d0c964b4a388c8410591011655885e100890dae341836a89a7162426946f586920122376c32102ae3b744918fd08c5b0a845aa416789da059a2e3d0452d5a43da2e2c4db03d116a62e385c50b864f3c316953c8a9b156ca4844d38be61534a089550897b20a4a5f448b89da061a171cb5b18ae15d40d581af036630ec54885ef27fa20a46b487d126c631141018c511a7e3032092d13908fa2c0a016c02d004a0494171444597c62f5c26c8bfa887f2a2c54b84d91565022626c85a880e70224041807307624bea0ecc6150be607621e1c1b328c50efe309924687230ecc0a8806e83fb1b2c20841c9824a134c0e481fc86a70a4c40f42a5854a560219fc5ef015d0a16272814d25c907a61de933f1052208496b881c82cf4b1c9be85228197032c19f40af815e13541428a6314d6122c53084db14ba126c8fc81670366148c44692cd088a10fc5368a67067e07a453440af94d602bc536835314ce17841428a63091629848eb8a5e86a70d4c53083bf0722297a1dfc2850366298a1c8c0af14da0a145318a6b23ba297424d92cc86a70a142458a62815f0a1453180af2cbe299a057c28514c629ac2f080af14c2297c235952d14690a161c88353050a0efc1c88a6b09ba136452e95c914c10efe14283910d360efc52f80c3048e0e443648a6b0dda1e94778888514b90a1653584e709e2298452e828514ce297c96087a707221a6c99483bfad7628d2142c285072329b453584c1148d0d4e533828594be0a1451a861b231229ac534867325925694530431189ca0f0a142ca6b1082291a04cc4d92c1e20a43e887ab0bc21094a1a880b0ca6561a035c7b90fa21fbc2f782310dea17f4343857b0d76532c9ad83112af61aac4218283050a0d4c04c84bd072204f41df806a85b70ee416d44ffa26213fc89246fb8b6a2d4a2e0c61b03b110d69b182cc82130424a4485c08793055490740d587920f1c06a85c085f71d6c17d440d8df60f3421a8711081910d60ce8a990fce13cc21a440d833a1bec00e819d25b220848bb840d0e3a30b2206d2d910521e8426e85ed285a0d74206846e8e23067438846fb8df620848bb913d033a1c8c90795c902aa20848bb82c905420c549618231064a2ae2391cbcf09ea300438ec4f92bba133c18c815525860b2237dc19d0e3a11d437d837514ea4584164471d85921a0c23293fc8df7067423a87f5281e531437d871189820b2237dcc7f0bce4ff4164419589ce1e5415382a503291bb61628a688d6f1adc9c246dba2c64b4465d87668da72a4c4918ad48d9f10943dd46c381aa1e5235fc72d22d6056c06a46b7839a17ac33e823105421e043bf8d690e9a1d8c8a7928d2dc620f415a83990422341a350d2ef19dd1a760e687870ec622fa347c3352ab1192633b93ff26c507c6b17942503e2232a1e1c3c3263217421f5c1b307d518ce19983452939145e5e38ab92b663252271d6df1925122e27984e3285219242719429036613cc31996c4843317b433994a70dad06c664c9046815f13cc27196c3015e18742798925043206c428b91a70915086684b924909e60f2c057c61d09c613cc4929429015e51ec10c91c08c9302bca3d8ba680331b4c36a86490c9616cc00c831481eb0ec407a806e8cd30fbc23740218bc20082333c02b095119960f282cc8cc7507c95b863a8cc3044c3d4465f8542335411895e08ae30eec2e543858d3e0e146b285708cb707945304253a1ee094c778450784e2141c4dc46559a1a2b4a2a3d05d20ee1aa4840450781260a520fec1fd09a50b365da8167859a141c5cd81672b6e2ec2283c167176219545db965f174a13642d481b6859b141c5db41678a8e2edc32f865b174a151c5db861d246a2ebc1668bb30b4615ec9658b9115a2030c0b392c71de90b362a38bb723122b441668bb48cb7151c5db865b0cbf0ccc19d8ad100920a040db465b8a8e318c5db42cd859a571459745478a8e2ed232ac5071769151e2ff83f3036d141e2608b2e866b44e40fa953109060cd2231cd47206d1076111806e82cb057c0b2846e861b0374145421b82c21902096c1e70259036e0a1821a807700dc01c803b1a4a3c64186854725a200dc01c803b1e3234941868547006a382c48880db12a21902186c9c111f2274206dc93f006e00ec01a8e0b1a4a272c3ab8f33083a25d201dc039006a05fc71c803b1cb2036ca7084630d8a0c0c54c40db82fe00d446d82eb006e05a470f83391ca2216c4e8830d13c1035e2f083bd0c0234fc212843d0826103c283850b0426035c1c980da8c9b)) (q (ReplayFast.packedGroup 6 0xe8205bc4930a36118c28296008013075c123801b05ea4ea43a7800880af039c5df81d704d6091c00d800709260bd49d4802b004a042c0649493010203b40fd851b08c64f8cb0085050e06002200dc0070926075c17a93a901ce016428182cf02861c2c5df81f700560094086826b276e0324a4993e30d3e03b4244851b08c6006cb008505208d006e0158db32152393c7e7902700a21c2400d80b720bd001e0eb80e7009a096415b82cf00ae085c23e804d1e56433c02681d7000e016c9f782ab0441085e10f847d1b99015e07381d704b20b7416b93a900ae016402e805b009a379c8898e6704de085c3568469220e0934894426f83ae039c12c82cf21b20adc003805b1e6a4fbc155870320e5098602b805900ba08fc695425983ae0bd49d480e7000a016c02681f7048e096423e90bb1cce098429c907284c31c0c0eb4259a166396ca13823f04431c0c835421788fa379c24341d78096426a0a7c05700b242a486490f31c9e417c87c8b31047e1aa4137405581ce11f429085131bf2151402a848708d2053c429891b0556141483941839112060c191893483070c6c444414f864a240a004c05700b20174715900f123600247ff411788ca1b5a07bcc81157607345c040eb96822d6426b8b6280fb208441591770dee142418a4069842e156c0eb807d01d60d1419d834900d231cc0a784d501ee045c0c18b25258e0c84011418383ae01f4149800d192503de26a8c9518e60d244c78989064203dc59282931926466489c8c8d29ae15ec5bb84a6829f09f4075807d03ae085c2ad80691702053c64a8c73068a0cec1a486a30306088423d828509ce1a0c236898906e65b9a110ca9325e22b520c1cb8115760d2464092b7039a09ec2ba968108ee151a0a7c2a1157608c462b93510ae21e049188c030e9a20b4278814d251a053a034c55b042e075c03e833b04fa33d40c1829304420a8412c8a452b8a14cc2328a9d00d209761428a9084b30a841a4874502aa0d4c096422194b622c4564823112be1d449958b508307075c2ad807d19ea09f40c18a5b16f62d942f7915f10521f4421e8b508307075c2ad807d19ea085c1108ab518da17bc8af95c510422c7c8bb81828443075c2ad807d19ea03ac10b82b7068a0cec13e88410442096454c86bb18ce53242418b0284b301f40eb855b042e33d44209707044220848bb88290fa2178413e843d150a060e14882a101d60d1419d834904fa0f5c3a2941702aa063456a812d1a9e407c94c826104ba0aac2a58f13030611ec23683f513110886b8388290fa2178413e8b07087a2bca10bc55b03ae01f41a2833b069209f4110825919262aec2f2821717010966146867304b2407c8658b49031a24f43a242598ce609645e180af0bc25c1c11883d710422cdc62682ab22ee0554a0b8ad5031a2efc789428d99ea145a12cc67305e256cc52d4221868a0cec14981372196088464a8b8104830bc45e44221826e33d428b822114b656cc59b422185e202bc9498ada842f08c45e4831d245a432c3c0874d04820aac7928bbf02d22b520ebc0eb042e0c941a2833b069209f4865822126ea1f44419915703ae17fc12c8117025a43d40aa86a9062616cc3ce42599b7609f416a85dd0c4e15d4006855083af09f419d8349064a40ac12c937510661bcc6dd81d70c960a8414691550da205542ee82d502590a365bc8293158d096619282210ea608cc8b8818b04b1075e9ba883322ae1a140eb9505061e16dc11894bd15660a4c5214217842e156c55b82c9054211440eb85ff16420a4c5584217864a0ed42ad82c8836310b42128bd080fb0ceca6892cb0362207c4288345069201f4075833b022e04b40b6810b053605a40b891af27b24b8c0148bb883634b2c19d8349129a1ca208bc47b152503ae1a4833b044e03ac19d8349022e5a94338411786760d240d840eb822e03ac9779648829f06dc99f8c8081c70cf40b180e32596304c9be847b0371038e0b1817d035e0cf4071964909a211ec94c81b881c70d1c0d9833d093e06bc0a7849d00de038c17082171a4e08040b1800d051a11f423f856b06b60c3418e8321065a13645e4842116490cb657d842117450c360b1817902ea0cb437a8e7121c23ce47f8830d026a537c3ac435b95320c945b28a9d18ce30ec63982a10cee1a1c25d8c16851b34747f84217835e053c24e806f02c605e40be8175036600341a38e6f1e6e1bd486f8135006e080406e82170eb21c849d893bf022a539c7da8f49000e088c23e8cbd0e01085e06e8201051a0a2c11f824f20fa085c84c42e1867a43ec071833d0366349a0f5ca99024b328462984d717fd038e0d7814f093a01bc100817902fa05d424f81b3001a0cf41a483470dea038c87d90f71ca23c9423d8477087e03747c090eb1abe1d2c111839321f9038e5808401056e1a8c321812503d60b8423e847b15522c6c79c90e10f7e038c9dd835a89e706cc64a82c9054233d455c85170e8a0cbc0aa8157044e13cc62a453b835a0d321cbd5d90b360e5a265c9330f861682210c2930c2a0cbc0f5828f0b7e47f42eb80a6883b06ac0d7806e874713c40a643578b120e8ca0894da81bf108406f40ab89960d5c05543078d8a0c1c29d841c8edf4a140db44318f9e20b4218476b8c1650ba3b3cca509b613745a9475b9dda141477540398072) (q (ReplayFast.packedGroup 6 0x7460e88070836b06d403844598c3a56fa229c6fd00e1113630e8a1e889726e4038417b82f601c2030c06100e10a6614c807083db07b403844498fee01c2223d63100e10f7e1ef8070888b56bc038423d8c3a08f2221c5cf00e11106b13807082c30584038443f921201c2214d67d00e11086b5d8070880f59c40384401a51e01c21fdd2cd00e10fd6b2f807087b7554403843d78c3a200a1e2d20100e10f0eb128070878357040384391abb201c21c7d59700e10dce3778070816302c4038436f8c3a1d5a03ac07500e10d869f3807086b7187495f4359a49601c21a9c45300e10ca61948070868b47fc03843358c3a4662196c61d0b550c8e2c480708637166c03843178b3201c2186c59100e10c262c7807085eb163403842e98c6201c2170c62b00e10b7630a807085b7184c03842d78c2201c216ac5f500e10b3e2f980708597111c038429b888601c214bc61d0b590a4e30e85a28523112c038428d888201c2144c44900e10a1e31f807084df18f4038426d8c7601c2130c64100e1096633b8673158d09365638a4319b64d8c587423b960a2be43668ae284432b3c56c8acb0caa2b5a10fc9cd138d085e2128412842b055c05a420789b216720fcc49b07b5029e10a80a680f708dc03d41ef8d06196202dc4ad00b503ae3b380ea83af1b242e041b98ce60ba20bbc4ed040d053e017922a829b0b5c2a94119810e155a088c02f2c5103960178cfe816f08a41c840b5a3060c4c2d98be4814f0e7c088409585aa029a03dc027242901c605a8071016e02540a6882102ae1f1403d84db2dea30a203dc0b5143201ec55a803f16f5025603884b9016e025426c84db01ca4a1413f814f088903960388157104245dc0728c6306320cc4990828881cb01c405b809509b6136425c89cf088a039462d8a97007e2d7a04ac07102ae02dc00c88210f8a45dcb7a8697040a0c646318c1080e7126c2768695033a2efc247849b09da1a04236807313f20102039c4af09da06cc039817706de025203dcbfd01ca31ea038c11903720adc0eb86950d02127c35e807109ce01ec4d78bbf0a5901c60dc81d7093e1394038807a83af131405b8ab10ce6241cad98ab4837304640dc82888393106c16d41b989ce05bc35180b516f602dc150867b1432139c365814d156a00fc3a28c7b02aa1a0c06a84d0816b02dc2608325123a02d20b7c3312bb904660b7811918a105be13f8c35016e2d540b7882122ee18b433d8c0713562a2ca0b803f0e8a30fc0c680e50ac22f5a0b7c0b7250a5cec61f80e517ad053e0728c5a829b02dc5bd9161156902d605a8a54823302dc2608b54821b2fdc16590e081cf1a0c24f8658816f043405b80e58d0617dc8b192d106ea13c432c8223076611d424f84a1190601bc34f80bb080e17541e283c10282042205bc0b7189e03946358bfb2c8e039c18c80b7189e1f343708c930f9e48c40ab828706661fa458e410d98f2039463580b7189e283450884611926043458e917d184d043619980e7821a0c94649831d1782039c1908b1d184e1acc5bc80b7189e0ef43518b9d02ae03946358ab30462172c18a84d509ae1e045fd8d69029a31e419a8c8526c5043605b8c4f01ce2ac461383bd016e313c0ab80e518d628445bc8ab3054219dc9618231020a1e043bf85cb24722fec3a687b909aa193c22c964b18f20fec12280dd2519039e00484611925039607280e7156204646498685016e313c967860b184d039e02f80e5978203943998c930d1a129434a80b7189e2de414f8c270786182c1de93350656106441b88351ad21eac3b6840f06f2039c17582bf023e123a073cb790d2a1b1436085750cfe2acc9b18c7881cb09fc2718ab0816f2de405b845b192502deb368c6b0d3613e45ce8b1d184e030c97295d3089a340cb3b40ab82de2852011c02321ee0c244c740a3871e433483482ab1e51002e19d800a80bb58ac36e4055a3de0152017c293052e0d24034836128c6110c27686370c6a18bc058851d00ba05a4103865d01561bc43368549005e08ea02ec069052e0d241b09463016218bc31a844309da0474245865d0ff5016e224946280b3263c2e3405788522e0202ac685191101465d49615062d01361cf91b0805b01a41a6401b8eb63ad2005cc6300d100263488a710012002c1a386d28017318c03480090d2229c41a6937d02c606e2004d33b0d921232003c1d701ce00240fb82d9019e009c066808103f24f8c963937d1246118c16b82dd056e006c003849305ea4ea424485650e9e01540a740098016001c24980e703ae002416e81ef00a2122400d826b005a00c41ac92b92d49002e003849301ce075c00482dd03de0144244801b04d600b40188355019203b4a49804d2ab24ea400580590392118c02b832502ae26f202bce1d1fa63eb41ec85052895014600d800903ae09ac07382dd009a556415b80070926017402d80290146072424494a1064a26f40ab8fc302223fba026c1d7001207d4026826b21d246b415b801b000e124c17a93a900a200a4a5082790e06053a028d0e52752393c003849300160164a4994a521de01441ec944a8013075c135824700360bd49d480e7177e002486490a91c9e3c8c130870320bd00260738bbf03ae09ac136800705ea4ea402b92b1024e021c042807f25de032407293e3001202dc0c384ed0c3e) (ReplayFast.packedGroup 6 0x1a8c06a42ad849a30043398b8b2b6629e2154c6a30aa109be1268be9011229e205ac26f02ae02d42ab85e125962b842358bcc816b1a6c13783c10a92108418c80b5179a2e1457080c308d62314648835717c102d6137815709b202d2137c4c504de0b141e08bd9170619cc154426f96762f4c1378b830cf60aa6ad98a6e84df0cc400489e9003a2cec420858915be00445ea424d864a09349aa826e849b09341da82c926ea20cc4af8a48854f1a0434e426f849a09bc25a8b390c1645d4524426f849a1304593424d84de093213cd4ab036243c2137cb4126aa2ffc4438a76849b2e2418f89df04de17fc5a0824d287109be5a08041080215d40bd8bf104f629da126c83322ae505c53b4249834606c4286423585aa1012092c125181503d61b180f4843f0c943ec41b183621162107c02f04dd07e690c832509ea4dd460f41cf85aa0f12098d5ab026105ae0b1920e826305ac273813082d70d1461b834508b21784ae2918511e10596348849f00120ce4b574131868a10b42128bd10bc2577427c8249063230dc26782c702aa4b82077c8d7119223ec0778902825700bc1a6411b815e0cac55d410f95fa2ab454a8a83089e2a6a085c3252c661f1c419865726c103ee16386d081d3274cad386a9039d031e49281f8814308d4571409d8c2e055c30083bd003a2bf423580a10462027426387cb24a203a462e40a195fa185c5218a9b14b206dc28e80e90b0221ac057409d8cae194c0ab8cb28107194c659407980f203a45f340118666185c0fa851d2a020e14008813080631a6c8bf803104fe04940ab8601077a020c0618b17158e14a41508a430bca32ca041c1570106009c0678ea0810718041de80830f4e104c10b8459160a336c57e846a8107055c8ed91570fbe5bd450480b909120932018c27f024a055c30083bd003a2d2c5398083014203ec04e837908ee46b401880c7082e046c3d3846f23b61354b7a408394e62d2c0928157077a007405080fb066611dc24191ad0712020c1d392ef0a9e323c0b2821e81f729cc5a5801d024a0ef40ab80a10d3645fc13f869b0d92248c04e803101f6046c65c810b0cde043c6478293091e176c22e911b1e763bd47ce9133221e04ac39384d70b21027613f827912461b24012809d0de2083c372816b0552030c3f18b1715b21a0c2bd831d052643f2107c27f001a083a13cc601077a17742358b05162e10942bd862510023444521420f866209fc300885102d6030c2c88b17084a08d457181ef09e22c3c29786c682d71bb45828b17084a15ec7758ef502bb0d8c1d8832c81431a6c5ce8ff11696248c050810b02ba02740b5957d291651ea0b5c69b173a09fc1bc91ad071209e4063816b1dd21464212840308b1031e0618591162e10942bd8687018d0716992967326ad0496092801d02ae09fc60a8b4f05422a0c118865f062a306c3c181ef0f9a1b345e841258d3612740928477041e185c9a3835b0d061f8c0e2923505a60ccc254420f803a3084343857b0926055c5a786770d564b2c40a8af122ae5732092c1570d36304c7f893170962055c0508b4b1fe103a621286010f561f4420792832cc901160fa87792a020a9c0748a7f2d461ae200ec2ad003a083c00e85e1136230243008425008a049416493fd192e15d49688c41007e2a32022c01d0bc21b54022882122ee2a3411882c9282e0634626455789b2155a00ec57d105e00722bec57d18c60ccc00e457d8afa314c644848915322adc2f28c2b077a599468888008afb2ffc629857d0b5232222bec5ab185508d62fe852902ae178c1dd842d0d9a1f2c3d087d12d0658fcb3f96570c4a08cc11a857d284d16ae2fe852918a6055c5ff85e308d62c8430d88ad15321b343e595fb156d16a634c8617185601e43e59647115a2a622d1c77b16450c26186830900dd027e04f846e8b430a8449543458d3613e41a2459d99d6400405742fb84220bea134c6c904d20efa2cdd24908d10d569ed846f091e0d5498d45999cea19ac7854591960a030c60a454d8d46021c250811d024611bc2a692e283932d3c5638b6303922d022c7c42d295613ec892458d975a56cc54e45898bfa15ec010457196e615dc5b5456b85d209a22b3c621153115961d883a08ab71a447d545578b2e159a00ec01d156d154e05781e5156d154634180d4886b10d4057454d86aa123a1b3c47102360d9c236454b8972136427d913080e358dc038405b80b601c21abc35700e10e5e1cb80708a935344038402f805e01c2265c4cb00e107660ec807086d70dac03844d389a601c22a2d4db00e114e62d480708497092c03840458c3a01120a7c14f00e10efe1df80708a5b198c03845219a5201c228ec61d0d1d0c4630e831081e703cc038451b8c3a1742283c50700e1086e10d807089bf137c03842c5858a01c208cc11900e10446088807088cf119c03843e787ce01c204fc09f00e1145e66980708a272af40384243848601c2068c0d100e11426b9f80708a0b47f4038434f869e01c2281c94b00e1139630e89d889c7337403842bb857601c2072c0e500e110ee21d8070895f1874ab244738c3a11ca10ec21d00e112b630e8870891b1874489448b8c3a289a244c61d1a010a5614a8070890f1534038447f8c3a2402101c20300e111f643c807088d324cc0384461a47601c222dc78900e1))))) (q (q (q (ReplayFast.packedGroup 6 0x2c9d4801a803b0024006800b00360084364848d258e53cc2b294a52956091c19991892b3a009c046809b014a075c5ef8363079a0fe42fb8a990c6612dc0ea820b1402007402180311f5e3f142708fda8087430485790110fb642d2018c0311cba39242708e2c806303746ad80b3047e1c3482d886f20d9007683a90bd1cd24fd47f24011999240d2004c00d0016006c01093a9002200248c483390662248c96380cd019e1b140fb893100fe009c0128d1700390046005801b27520034010801106720cc4199892303ee4b1c06680cf1262020403f80250e9e0076093859d0312013a008c00d0016006c05f95a9003a00c42f080fb058e20a43d587d1002218049648425231a34fcab184150b1202d42ba837903de567461e40118062178407d882122ee209c41482c7003a00645a2897112da29ec99695ef05422e34573806b00223012018c01d0db2032c092809d03de18042128a8f16b206e4021402ba82e06645c9401b80421b2400d8c63001248d40168a93025a19c406d841102e205a427c827104aa171c00e80b90d0611cc0158ef521fa064c824401b8672006c690833306620c6401080490e2209fc00684a701d21654043818b102e13e405485e5050209641c092d500622be2054c3391a420cc4057833306720c64010871104fe1a2400684a701d2047c2ca818b102e0b0c99084f904a248c451d8a390862290a043cd49262d006e13f81ff06660cc4006869b00362efc05486e50906021c34184af0526199c093408786660cc4298838d010d02a698b87470d060a4a00dc1ff00361a6c01d800d06660cc419c80210d92251c1d283cb091e05c40b48a7301521b9423f846f06aa345c1f7899d0ad2251c46695a7141e05b41cd94b90b39021e04380850659006e00681ff00920ccc1988339004209dc152801b001a47ec07281ef295503961998331004226240b8894709061a0c1c6401b8e2257e40ae8989123e006c26a8171030a4a9c65b82511232096411095b305e20392152c00d0042185c372815d11e509de14986172b4a0a4c98b8617095e0034199833100421b2413b894709061fc4093427782e205a45a580a9147a19a44c441ff8672156a0bacac705022962097c39b0929008619e802080871204621402b88162c244208c8e80430084965937c804300240ba817902fa0d2402480e3246a06bc0d980210ff2214447a871107ae02d402194ab2286261440284710d060d7452989ef2aba3162010c00902c604bc0bc817d246a09dc1a481af035606cc29892b10d3613e4965802b0dd2007447a81ff07ae1a0c12a804309ca23c40104277867a304a113c2310466290a04ec4b90db2032c27e869b024a00c40e1809c81570dbc0554197854a07520c8c19107fe089c0cb839c832331840c88277031a0e5213bc63907b238420c8c1910312249a13ac029169602f46734227a04238941ec9022821b0434113424d8cfe5aa2120c5f9061d088e25580b481bf0dc48b192d106ea088c0bb80de847713a4907896502b61b0a10fd2d9104245dc41487d10f4210b426e85e1063a58648e193210b6e16ecb2b872d07d2084c6ad41c78f02044c6b4845f08dd06c627880b48033055c26c85970031034634186cb02b2056c42c80d08197020c02180cb016a13f42c7419583163f02065c0cb016a020c21684fd0086178c61794ab1bba44942b98b25032a06bc1a480a1170232540b186cb292a17642e6929904ea335c13b80db05b2090486b419589ce2622065c08309fa0032050c52b0195020e02184c9008631cc02180b517020a840638c5702ae0eec2f180a1098e020c55d40a18f9e48c45c08b93157501e61998ad8808709fc965804301421a6c1988009098a2bc403c8af88143028402194ab036202d42f18331001206542628124814302d42f18c15098a071a021c4c52596010c10f8b0501422be210fc0b50bc605bc126821f0bc608ccafe416f974205bc5ca404383624b2c05a80430476093619385588087178c5828af919e22bc456c83bb0c02591c0b987cb0f421eacb3f83e30086085c20f92530e260fc211dc0b50476087e60a8c0b24de087a11dc1b1016a030c16f87af0df24db493781c5151d087e1198104838f11ac61c4195864236bc2b94079816a0ee42f1815708d600c411d861700f21f2a0b7c46b15b1039652c8ac70a3e2dca05ac24d016a300c0b783c117120a8c1a28bdb032a2f9c4b0895d25962f4457181c522fa10640728bf082df02d41268c03043e0cc41538bdb038e05ba153c4b9016a0934601821f066200240ca8bd103622d0415081c500620044571426f8c2e4bf210fc0b517120a8c12680b5180606549658ae317a206c4a5580c3038a2f6cadd84f918d1065612680b51806031c63195cf06662b8c5e884f7267902d605a827f049a06545a14209835a126c0304195854219ec12680c717ba055c3a28a78816b093405a821f04121b2c0ca8c01168652fc410917714f24cb45c9849905522e2a0cac21f049a29e45a1823104121784126867b189a56cc0aa8195171508261268be917ba051c104421f849a09bc9aa821f168616841538ae50a661dea153c24d168619ec9aa8b8b0a2e2fcc53c9619265a1354153877e84df09341378bdd0d9625a46008673055a2d0c1508a7922c21d1401f82a982aa2fcc154949481ab) (ReplayFast.packedGroup 6 0x27cc24f819d0d02254c35e83ad281e05a4a4a400b800a007400589db18e62d9454e80218bce03f2005c01d153219d434283250042179c82592b30542002a010cb63182a248454d401d80424d540028021009e2d941508c5f0d06007454c8673153a45841188745104205548bb935118761b2c27380d509a1013e002801d153219cc02985ef0da220848bb804f2bca115a027c021009e2a64342801d0ce6018c1a5801a80c7007402985ef153219cc368882122ee579437d405395321a1400e86732a3e293a027cb5d0542007454c86850ce60f4a018c11900dd008600e80210061011614f82f10d121d8c3b682af05620afc0dd82bc806300c454c80050ce61632018c00511d6001454c86850ce60a84b00904a80430074010800500622d9454e8401008a505c9188364808b0014b004031800a00c420085ff008a19ecb00950e808b45d45274031815e001420083831759008600282cd18be2d7425a801d98ba001400e8c730bfe2d8c2288a9a803b00145b18c73003a30e4010935515321a141508031160a055c6124031800a008400e8c3918e60e3c632860526aa2a6434292ce8043001401085170acd008654d800518e62c145d58c150ffe134c632401d859e00745d58021029e319460a8a9b0062145c5824031800a1ffc6394021800a159a00ec0050d962d8c639935515321a0c34282a100362c1406a800518e63394a4a401b8d061b2c167802f065e076400d85d9046e5254b79808a80370b7436585c9078e0502005c60b168d0026379895f0edd001600283f50012002c1628a9880170024005800507ea006c5b1400b8d36002400283f5068a0f04210800b17322b3c19f846b171d002e002869b0842152400d800907ea0d145a98b4715820a8c005401b8d3600142a4831907ea00241e08421003a0d140108af5159e08540ab80b92642006c031877e80430074002854906324544918882d228600142a4831922a21dfc3dc87810fde1eac3a9869b07ea00241e082a1084202d416a801b077e15d420c80212a262e3a010c233001200141fa83450c1e030c0e2825b082a338c0ef826e803b1a6c00283f500120d1461c8c1507821524210926f160a002e0e2800b08d50026002834507824b2c0228319001209a42ee82d5059e02d400e822700420a8c0828af91886149c2b98c0a804300141a2816e803b00740028045001209a416a80b5264e137441087c52c8e021a00ec005008a002413482d5016a0b3c96583c1058a0fd41a2801d03d600c4010805300d5002600282c5009e0d1402283c1003a0b2414f83192596169418787830f9a020404682c7042a0022046cc53263a30aa040c005068a011416283c1009e0074164829f06324b2c2d2830f246220b401783f505b607ac16a81c3050e10640408c53185607145904081858e3342027c04506324b2c00283c1068a0204027867309ba136405a8515003615d403c85a7102a544c566860d015d01e659595b31499013e0028345259602041fa804f11f623dc0758ac7169e2d640e1917d16d5013e002834507824b2c022804f067202043598319044e0c3c3bf876d0ec60fd404680b9148601e40e18033161d02360468ba1172a0f940d0408d85e2587444b40818102021e002834507824b2c28a804506320b141fa808703022d645478ba115f22154b218c490532310a043c67305ce29343cb8a388103011418c92cb000a0f041a280810d66089c18781050b961dfc05a85b1077a1d8c0e1816f169e2a0c0198c1a8103011418c821480870bc4021406b82e62902027c33d0089012e26e92e7264d0116002854880871a240f096be8077055c3e29177098e00d632b93508063314c0b98ab680432a346298949188100765cf8bc5011202ba00dc00505b600bc2144011a82602d2005c5dd08320efa004c005068a0f0445c8b9e800b002c010801b000a318c19883331246033c0b3802509ee46ec5fb40058d36059400280310dd50016004800d02ca2a64002815502e205a4237835d002211c4341801d1a322d8c32f8c5c803b20a44108d6922ee500c5c98b5c802305940028171001a00240b493db149e2a6c420917f147500160188005006a0084005800d008600740088131001200ec96f8c38807717940188009153203ec1638827104256cc3dc91770075010e7de90a7031a402a01dc231026200240068623050230c43288687061e4d445cc8af5008a30ca01ac021001a007401880110262002454c800b1536216c42f8a870bc203ec0ab882714fa3ea47de87b9084606fc31186b08063002419883330e4600c45278a9b108228ea018ca990502096458295b3159d001600e800500620084016403180160084364833915aa48d4208868305262a940c68cc4800b00c430b869919d2002400e800b00360084002833106661c8c7f1803b1f623f1c0fb839b027603840258fb8800b002401880430aaa2a6400e800b003600849d48a17009e3e9c7d08f9f1c2e04c41cd8211027a1a9c01a812f0f7a21d492f800513aa267c4bc80b309b60f72027c00b0042285c09d81a90e621cd439d9267025e3f0470d8fbb1f96084401a886f1fae11fc7db82b9049e10ca021c01d0016234a018c01d0016234c00e800d0016006c010823d05261a0c01880cd0192186c19980a503ae1f8c0f782730a8202d40a681908063)) (q (ReplayFast.packedGroup 6 0x1f444109177009e0cbc2f084fd018e020c00e81bb0126180400f800f0129020e1188083054233549a88078810704bc03389570191013e8fc8006801b001c027810509fa020c8fc80c70019013e0278ab70bfe1c92027c04f000e16d40638a8e809f001c34285ff018e02ac027823102ae042c5a740ab88a22d62022d51b0cee0112016cc5316b2221c547400d819e068407080d502ae197a003c24901c602ac09d8007068e122c1d4910d069201242cf80f5226a084c0d783352232113489683cd21c204f40bc8e7101ba1c62003c0ab027637e40718249079a002c82381a501b600b48708723042200347f8818b1de64ea41d080071ce20e2c056400d801605c4006893881b702ac09d80e306c6167c175830b021a53cc50283ca81570924071920f02b20964972800d29e613a41b1859f00160c4405581dd15fa01a40b480492d3e11bc14b83690116036c1a680e90e220b24206814b191e348a074c319094e03a42a183030a8e14048e08483135a08fc40c834329f628fa06dc249241e038c365825925ca0034274841906220d8c0ee816908de0da4045835d00d20124a79859f00160ce418585c7131e2a4cabb820501b606fc1928717044a01f212cc16b0491038e124825902d60964005813b02fa038c27f4259849213c412d4249801602d4a55842d04b22014065825b04ba435c1928349009208440058217016a10b42f196c10f7620dc41c87ab0dee092409e839f0d5228745108c2b083e4dca12ed4ab001602d42168259100a032c12d8341064a43c212dc00b001a262212cc00b016a10b4a5584e702764492077c49b06a9001600280ee84a300142d1411b800a046a0c7c005031d093e00284ac847b00142a54057800a015a07bc00501ed08ee00284f284430014171421f800a13aa10bc005099104de0028136811f00140474215800a14ca102c00505ed07fe0028cf483ef00146a941eb800a55020f0c005122d07660028b48828f00140a341d7800a32c20eac0050dcd070e002893c837f00144274183800a060a0ddc00510f906e60028a2e834300146404199800a28aa0c9c005166d06460028ada831300145de4185800a0cda0c0c005163105ee00288ba82df001445b4167800a2e5a0b2c005184505860028af282bb0014591414d800a30b20a0c00518a904ee00284fa82630014564412f800a2d6a096c00515f5049e0028c4a824b00145d1411f800a303208cc005179104160028c9481fb001459240eb800a3232072c005185d03860028aba81ab001462b40cf800a2e02064c00516a102e60028b748167001452d40a9800a2ae2052c0051489026e0028a90812b00145574093800a2202040c005183901f60028b1080f300146224067800a2db2031c2dd005e000c01f800b0592018c19795d700ce119403c80b5039e10a4165828d0a0e024c1d085d70a0901e626e88e280cf00bc19795d7071e0b3c0fc83c5065220cc18d86f3036a4c9c05a4063800a00fc00182c9058e00bc0058063072207e441986f3264e02d427886db0a9601e2031c03f00060b2434282c708ca5474b538b288007002c01f8063005e0b749aa85170006019c05a88652e75019e002802f00920d4c28b82dd0d4a091c16a81cf085214b4165828d074205ec0b08067138604a417d90e120ba13ec11f920f02da392a001c3530016292c0db82630cf2293416880b525ca483c16a842900061ad48a340638706178401f800b064a292c36786810d2a127c979403f8982001403185ef0cf6002c8b0882122ee01f44cc80892b660a843a29729181a2e5c0aa920f016a137444f842d007e006c60e407d800a018c8b0882122ee20a43e885ef0cf6002c04d8081016a0224ad982a104621d14a0b8155241e2e8c4de809500fa124c01f81ef1889025600289bd104245dca0b831909aa00fc622837519b601eca9c93a90d8d0206005806322c220848bb97290ac1018e0408095065e018a04ec49f0475025600280810016130404a846500c6006412e4095800a0a8400584c10102014c9fe8829104202743e88095017e026c116858504e233f42308703155e34fc21285770b1215d40db94f715710276002800b105220843d587c522ee0254102822d0b6e16ec548821708f90256002800b0f8a45dc102831507922a42040c0050016014c33d80b509ba17b416886d710521eac0408095231a16dc3038b61155e07d45a44095812a064c2b0409589ba19ec2f686d7104245dc961818b0ac102060058053016a17b426e867b0dae20a43e8809b048e025418c832f01022d8405780bf045a087c0384095801602d42f684dd0cf61b5c41487d1012a026e13e843d005d025626e867b0bda1b5c41487ab083609c405f918d0b6e2d84626818d113d0236a55802f05ba09c42df80ed0129021e890817102fa118a040c0050bda137433d8319065e02bc1509383150a2d849a985b70f4e4632035c06b19de05c42e9406b82c605f44124063800a19ec00582a109822d2498f8a91241e055497086db08c9014e00284c1150900760028a8480170074002800b187216d46394021816a1d849e18d0a803b0084029800b16a600745278231168e0ef430591e080a700145b2402180420074942882122ee579400585b5150d008600289db153a008400e404f8bfe1142005c6cb003a14d4273800b0d2a) (ReplayFast.packedGroup 6 0x1eafd87810055001606782a1064259d4b2e4003800a000c00680d502ae0014001800f000e1a04004849f270e033c33080e0801f001400180ca801b001400180cb000a000c07080050006003408c831d018e002c0728425042e483c0ad815902aa00242ef88ff0f021d4c3e895c301fa18940048535000a000c2ba81f103d5003604e80068013001400180cb000e039c0d040058006003c002800d008a002c004801101320202008c0030012003c002800d008a002c04c80112a320072008c00f0006001400680450016002404c80c8801b19e433d806680130024022800a8013000c0048005158605ec0b78007001e1a9426c8117105220ac3d587d10dee035c0b04005801e00240018007000a003405280b30cf6017c00580990039003600380050cfe00342c587ec801b0024001800d0262060400c84bc801b0a043018005001e001c02f800b09b200f4182842d00210016003800f000a136426d800b01be02d2002c003001e002400380230c8e19ec0068193026202cc18e860304ae1c7411180048047000c2f080090386001c36b8829104220ac3d087ab0fa245dc37b802305ce006400286930b164bec00780030012001c25580b503c6060c352800b049e035c01e8160803308c400785e10a5217f400c96830361008e05281d52cb900662fe8529001e178400382312c7e5a0c1db80b501be146a007c007093e001c295800f018e00240018007003206ac0d783490092023c0c2800d068e5bec0bc83071abe029200cc00b0012000c02c808f0046006202cc0090309008e00584e9205652ac6ab4019931206149638058801f0024001812d01360a04022806900910026022800b0012000c01f8019025d0026003849f00061784063800b00461b54004882906020cbc3e8803f0192180469f800f0aea02e4126857700cd008e063800b000e135426e80b50c9a483a004c0c70006178436a882122ee002200fd4170135002601f804e800b178400181810172097c0c44003800a0adc0014005800a0c640038695012616d4b6088371ad21f440048681093e1af42ba9419016a07bc00f84351655007e29580068013001418c80932d8220cc37988370fa2007c0038003001219fc01180b509ba4b6432280768047001c33f84e92ae21afa004c0070602002404e80b48013001418c80932d8220cc37988370fa21e8400f833b0bfe001c35284dd085a0acca0c83ab109a4e0448680f911ca06940d3845480070014049801f09fa001c0018184800b008c0048093016a10b400f84dd0bc217fc00386a5064a4e04261890d0f765b040d281a70f421f441cf849710660accb2b87c10de6084c906884d00090026003849f03de007c19296c1001220ca011c0230126001c04a842d016a13a4907815f033902560d18093064a007c2ff938109ba05ac05a40238126007c003849f064a263c25f401f864a008c04a87bb0aea007a04ac095000e1a5419296c11066455c2da85b30bbe179454780ab0cfe06da055d20f27f21dca011c093064a5b044199157084a01ca00fc09501260c94b60883322ae20dc3e880230b6a17fc00380ad121a124c12680db0bca114405580730f76007c2b8920f02b605640f840db8b6a2a3c04a84e901b502b604a85b509aa02b454780dba86e16d45478095241e05640aa815b0d96001c34a8093064a5b044199157004613f452c82a100a207c4087867f049a562c132847b032e2bb2056c095064a5b044199157106e1f442da85ff000e179422886290f7602ac0ba920f02b605540ac81f111fa15c414e83ae812b001c04983252d8220dc3e88023016a50642ba8d2080470c9419c8095000e024cb6088370fa2008c13e830109fa09e4274920f015a2a94a518ae8815b001c180930129e60d1c5494023812617fc37a80492cae0cec05a84e9004502562da85ff01562a3a049c00b018e16d42ff809307e61304526409380160c9400385b50bfe2d64252809322f247bc5d08c4906022b742b740938b6a2272039cb4f2bca2a0a022c007006b1a5402f80732d61007e0ba843714b1003605982810261001e00682c7000e0c9400684cd2d82001e00f800d058e001c0c995b30165001e00f80350386001c11d800d058e5c1c414882710421eac8bb80930f72076402280ae81274cb41188b9300564d440aa812502ce0b7c041d20f0169013e0c9932d016500d600682c7003e17840e18137006a013c07f8130809f007c09b800d0bc257149fe85a70322209c40a95b3008900d612882c8803f00342f0801f006a1cac0ae4035801a19cc00f9707105220843a987ab22ee00d405a804f014a04c40b0802b05bd013e2f095c5064202cc9b680c8806b001c006801f018e47e43399707104245dc4148d690bc2020c05295c50165007e0068007047619cc123801f016a5c1c41488270fa21ee401a81bb012602cc02780950d0e15ec2c486bb2af630c4217842b027a0bcc97a404fa79e15d42b6801c806b02d4339970710521eac41091770fa202b402793cf0aea15b41188035018e047a01ac157006a14fa056c0b50ce65c1c41487ab0fde20848bb80ad104e1ee419782b7036613f429485fd0b121aecabd827d050609c427693c3085e58fc1e783d11c525ca490540ad83be07d4abf8095009f02e401582df02c9007e003800d04760b1cb8388291ad2))) (q (q (ReplayFast.packedGroup 6 0x324004867322be20848bb8231002200bc0058207009e04bc00d82eb069a142418c813106261e940aa80828037000c009801900160024103812f0ce6457c4109177009e209c3dc801b02aa03443a283ed247a019c14e865102620c64981952f0171006e00184e7002200bc004800b241e525405a859b09ba34ba00cc003001219cc8af882122ee209c3b182310bde00bc0088c4d282e055418c834d05d621740e5818d007e079ca34900080270034164800d001200fc10282510bde02a2008c0030012004c031803f0346002c00880b50ac20322008c0030012004c03182dd002217bc0d1802f0016073c214841913ea05ac11040138006004c017800b001201240d780cd002205e419e816302fa0954129870309ba58d40fb80b48027002c0068009002217bc0d1808902c603ec410886302c204b42b080828023000c0d7800900220b7406680130032030c190833d1db900660298a4a802702942608a328023000c0d781ab0346003401780090016004c20c8011016a0b540da842907be080c0db801909e208f40b5809a80330024006881303f1004e0018261050e0d3c18482d5036e02d41d580111042106c89e81f90039004626e804b0a1602a43ea87d3064a1bcc89e92d90c8a1b7a006c49f001a000c340802f002206ac0d7936b04360ea403a401180224d5400580a1002604ec479401380061a041a9807f0e7e1354076813b00d50046005801300061a0401781ab035e086c0e8859300e90026001801126aa006405a82d5029e002409d8f5a8033002c00c8005064a1b843e696468033000c008868126aa00240028b5917420cac00c851718862a3c03686190d26312200ccaf9000a4d545d0868d0ea9004e09d8938802300442da8004802300240168004801f000c01783190a760782004c003001a00bc00486cb000a002c47b88fb169e0c94164805703ca0124351801116d6003c5b982d703da110420e801306e60aec09182ff02a5004e001800503920cbc28181f50119004600180050db6006c0e4400f86f64a9441c872f106a1ee4b72938d0ac60de409e82110dfe5ba40608493033e123a006c00309ce4d5434a868109be451c24f8f5b03fa1212004c00300124d543528005005e0034192800f125a579491886b710760b348f783911775003e002800f0efe20d499a8072801f001419295db00061db43b1829f000a1a34192917923de17ec243800f057a077c1ac883d18e9003e001800522f217ec243832523de4cd434687630f0e0a7c35282ef05da306c33e81cd0e364d8c8a782b5073204042c3878b02290026006800f2bb60022007c325000900360078003000a4d54057802f001600348c08aad106e0b5c17a843f0f5610a41bc8a830ed602d2007cab7000a003c0f280ae801f00141928009106e20cc3d5915700060a8400283251506003c05a920f02aa014496d822d08f9003e00180050c16002c0179329285e46345218379017e0cbc14a9139051e112c00d96b6801b02bc14f8005023647bc41a876d015e08bc0024009800a4dd43a440078c1618146024005800e00140018400800b000c00382cf0d0600140f7837509e21284a22821d036a554a002c00f000a046408280e1000e02d42f88009001a03f40f0801301d6004406740138006134a008c5290c12010c3b885bc801b000c082800700220d7400680eb0d3e0daa008c00305ba02d40038683005e0384002811909c6116c18b84490022141403893c3002603540b9800b02ee0e5a009c0030d96139c236856b08ea31dc23c81088023000c003868308b60b3ca2281c0801b000c00281190d12001c167800d0aea0ca2006c529016a002407085f1000e1a0c00780e50c0e5534ab987810f3e00342ec8239046e0044276849b06cd004607080b50be2001408c800b285a13540a383f709a1003e11880e0801b000c05a800901c217c4294802f000a046407286072a9a45143c087eb0aba20fc0ef80fd0a0a0c648e1400987720392003c00700120bac8a34009834200240028119019e0a7c07085750f6d0026020800781ee068400180050232041434480cf05e219f414f80e10bd6149c0dc81990066239c3db87650ebe15d42c185790e9a1da48bb80eb07b6077c16082bd03c2001c123823124fa040c38382452dc606f414583510122004a003c0cf17260382002c00301ca033c1508005018e13b424d81b301aa148c030805b08320f9c0e280fc800b001c05a80050d060a141d18cdb01aa29cc4db8858800b000c00284a1093a001c05a80e105aa124c0679355020a00bc0d0800901d607b40da852080131a1c2bc8648800f000c00580e508360f34002849d005e001c303860f01d603f41c7832f03ea44e40f9953d04e211dc2eb83a10042021a003c0e101ca002c06786a3001a463400380030a4e0022006c0030be208c41dc87a72466451438280098a5206841b580ea800b033c15080e5000a03541de8009028e1c3c070400981ca001406a83bd01c2000c0f781a105aa13c406782a126aa0414004835d08de044c08e8845020e03ac2ba82d703da06d410740098462453c01d87dc800b033c27380050db6483c0d0815501c21ea40e38b92800b000c273800b019e039405a800501fa0b7400d832f0342038403d80d30012181c0758779279e44e41c3941d12a5002611885272cc2) (ReplayFast.packedGroup 6 0x5a400a8008801700240d98b6f00060024003802f04c206cc2768339030a0ca4167800b003e53cc13594a5030e009c0ed822b023a02c200fc0090032000c19c81850016001c19482cf048e00bc1308511088604440d9807102421c0c105801f119a00ac0b484b305161d7439c81a9151200e466f837d073e0e4c65f81f3206100ae003818500160024001802f08860614038801f09da0444077401f801206142768bbf19ce470404280c7090629cca1281fa8017002400180070652170c16e802f04c214442768289052204440bf809e800f000c00481b3000e002c0a883fb0286052400ac4ed01de0022005c00909da0024001802f000e08a40588469005a06cc2918493076602dc00f800b059e0c8c21d83c50bf6007405a8015005617b42f88037156e290c345803b27164d7a015c02d006a326c01b85290d1600f401d802b103500f63aa8b208077001c17585750cee1aba01bcc892bc62c5a01ac00705d600b42ba867b006a26d401b8c47162a171455540378d16128a01ac02d297a307c2bf8aee802b000c0048007045202c401784690366148c05b801d016a002c191801f005a124c1758575000a085400a811f029a059426d86870431007600180bb046900560018009000e08a4058801f00160b3c1e28015013611ac0524015800600240168007045202c400f800b06460b3c1e2800503fe0a8400a812d02ba060434384ba802b000c0048575005a001c1758229036602c42918493003e002c191800503fe11ac0a081270d0e1abc40a91572bdd002e0018009003e00b40038229061606cc0588523076600bc2338de3016a140c00e80150016002400281b30aea09ec04d803b0149002e002807900fa136c005401d800600240038229016200b418581b30a46378c281802f0766119c05a85210bba007c00e8037036e00d45468ab7148200ee26d8536806f000c004802d000e08a418581b30162148c1d9801f005e14842ee8467016a378c281801d05d615d413d8409161e008c586403580060024016800704520c2c0d980b10a460ecc00f802f0a42177423380b51bc6140c00e860b13c500760168035001200b40d98575003a09ec3428c18806b2a0c53d8a371502136c46e401f818e002200ec009036615d43aa827b15d5005600481b30aea007413d8080801b0024042811d01b1001e00480c70012000c01a82890522005405a801f09aa0034003803b0a9a01ba003c009000606cc0068509006a0a4400a80b5003e13540958319005a19ec2f684db0a9a0c2400d800718122a342048af680371dec0964007800e0dfa006c003001206cc00a801f006a0a4426a812b001a09d4248400d8012000c0168015016a007c01a82910aea044c08e80b10406003426d82a1003600dc0838a8c806f0a84083865b013500d6004801f09aa00ce0d98034802f126c00440158012000c00c801f09aa06cc01783cd0536073c20382d727b2551c05d946902da05fca7091ad087200cc01b8743002a24a44f38ea7165a3e8480a8065012e19ac3d881290e2a1cf400b80c4806f00dc0998e7703163bfa01bc0090032000c0d9802f087206a439b8799006e00f48684037832a3b52019c009000606cc017829b039e007c26a840727b251a416b9547235a53840bf816d079a00cc01b813913da00640048003036600bc21c81a90e6e1e644be8064806f002400c8003079a0a6c0e7801f09aa00bc20393d928d206cc0b6817f2a8e538416b91ad00660f0c1fd87431252279c596859908f62502019c009000600640d9802f006e04d415580330e8624a44f38ea30cd63fe2019c0190012000c1558135036600bc21c81a90e6e1e640199071007b006400196cc80673ecc0c58eb8803f00240018019036600bc00f84ef0536073c20382d727b2551ca34817f29c246b402384391a120ff46078c9d1352028c8c7401f8012031c0018009016a06cc019831b0bd204ac18c802d0aea00ec33d86d7105220846b4913d22ee00f41978435265a00fc407801e807f4cd4676403d800600240d980b500660c6c2f4803b0cf61b5c410917702560c64a0b8003001206cc05a8033063617a401d867b0dae20848bb830d02560c6401e91f3147d00f600f80a508d6007201dc009000606cc18d85e9061a04ac18c802d000a326c8f8800d0a1258ac00888370057089c3f04011800a015402e400d8012000c002831b061a06cc0958319005a15d400680110056087a019c00909da00240d98033006b126c2914033800600240d9802f05220b8417480b100660d8428881450d42330a019c00909da37cc0048003036602c40958033027e05a4001856b084d00ce004800303660ba417087fb016204ac29e8ce7018e066a016c035001100ae2af91ee80372cd403c401989fa0022009c23101490046002866518f900362a980048017020403381e9036d00260018009001600bc0088013001a079400c834d05d6008c2ba801b016a13742f688e2804719cc10689b5102a16bc411401b80060b54017826104da0a3416585fb035a0cfca5e401980160024009800d03ca0c649ba83b51066476c8ab86f312be4c9c05a80af14960cbc5198a09149a5034907400d801a0b2400484c10027004c00480190166006c918803f004357bc052401b8ce6002c4168431264e334404d86db0169006600180130032)) (q (ReplayFast.packedGroup 5 0x24003802f02220984148800b02fe02f4014800d0012144400084d51951003600481b3000213548a4400b80060024003802f04c200940d9800d002a002c00983028017000c004800101e606cc005802f004a142400d812b06320a842d282408037182cb6a4015800600240068007005e098420c80250366002c2848111016a0004079801f0f021eac00a830302ba05340c783b92645005600480138a222dba006c009000600bc003802503660004005800d000a142408880b507c204ac18c84db018e006a006c0090006001c08880b500020f840d9802f004a04ac18c800d0f020a84009400d8012000c0038111016a00041f081b3005e00940958319054200349188013861e16dc009400d8012000c0038111016a00041f0802f0366002c012850901e620b400680fb2c55003600480031076001c017800d04da0b3c08880b500020f841ea81b3004a04ac18c80f300261f84a6685272ba206dc60d83771831004e0018009036600bc012812b0632002c284800101e6089c2d2867b06fd00360048003000e044405a800107c20f540d9802f004a04ac18c800b0a1217ec16b82a1001a0014113830f0b721e0491888330fc2533429495d118410036004800305420b5c2fd8007022202d400083e107aa06cc017802502560c64005850901e619ec006837f0b4a0c3c2dc8781246220cc3f094cd0a52574460f400d8012000c00a82d70bf6001c08880b500020f841ea81b3001600bc0128509001a007c3c087e10466004a00fc003001206cc017802502560c640058509282e0082006c0030012001c01782610522111c00084d50a52075c09384e3001a0db4018854503a6022c13340198f4e104a00ac00900060b5c2fd8007022202d400081b3005e0094005850901e6136c00280370d164b3a000c00909da009c0128003004e001c13080090366000c0048015000204fc05882010936009c00f80190e824ea46894019a1be006400582b7000e04e40d487350eea150c17c401f80160adc003901b2086029c81d40018012009c0d9801f1a5e00240018007001600540d9812b05b2009c38f801f00560a6c5518741000211ec898400180060024003800b088a342415b8543226615a489590df00020132015c003004e001c1304027800600ba00ac003005e0054012c0090006002c00382ff05fa02c413040158006002400a802f0366007e001800b000e14249638260802b000c01780090366000c004800704c201ac28785248017000c00481b3000e04440178261001604ac00a801f001213b45df818701e2009497c401f801206cc0058ad5002b002400180070366002c09581112602) (q (ReplayFast.packedGroup 4 0xe00185ed0009000e05a800100120034003800b00060014289811107f60b1c164857509264cca007c00d0c16002a006c00900060004002800b001a02d414d81cf1496255455f400d800a002c0008007000617b4006802d059207941af8b290a122afa006c007004e002400184ed00b6003405a829b09950036003800300020014005800900b6031c0068291168a06b4b6d8b28801b0004013800b0006001401682c905d609842ba802280170004064800b000202cc00180010012001c002801707f602d40168193058e031c09784db2c31002e00380090006002c02d84ed0411002e004849b000e00140008003001202cc0958319005a0b1c1fd80b50016070c17384db018e04ba005c0050012001c001800107f602d41dc84ed28c6106403080b3046217bc095831900b60f9c098860f018616e400c4005801213b40048003048600040038009004e000c00280570a120cbc17f82fd049602c4167853908a6148a002c00300020024563800f001a2d3c20c800b000a090c16486850dc5003e2768008801b00cc004400b8002002c05a83b9169d002e01380070012000c00080050a260444277829b039e0fac20383fb0aea11a416b83b3003a003c05b8011158e2dcc41b883308f61fbc8ab80570f5a59740ef82e4800f06cc00440018006) (ReplayFast.packedGroup 0 0xb400080030016003c00294bd0591)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31989 : (runProg 6 (evenMask 217) (s31989,get4 s31989 0) p31989).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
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
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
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
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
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
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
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
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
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
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h29 h47 h64 h78 h94 h96 h103 h106 h107 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u93 := (R u29 Z1447 29)
  have u30 := (R u94 Z1500 94)
  have u90 := (R u96 (R u94 (R u78 Z1538 78) 94) 96)
  have u86 := (R u96 (R u94 (R u78 Z1540 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u43 := (R u107 Z2189 107)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u29 Z3123 29) 53) 57)
  have u105 := (R u121 (R u107 (R u106 Z2112 106) 107) 121)
  have good : Claims4 f s31989 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3826,(R (R Z7410 u64 64) u128 128),(R u1 Z6 1)⟩,⟨Z970,Z4698,Z970,Z970⟩,⟨Z1972,Z5706,Z1972,Z1972⟩,⟨(R u53 Z2809 53),Z6725,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z169 68),(R Z4187 u86 86),(R (R Z7566 u64 64) u128 128),(R u68 Z169 68)⟩,⟨Z1186,(R (R Z5145 u86 86) u103 103),Z1186,Z1186⟩,⟨(R u107 Z2232 107),(R Z5862 u126 126),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6901,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4310 u90 90),(R Z7805 u47 47),(R u1 Z396 1)⟩,⟨(R u96 Z1427 96),Z5294,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2467,Z6178,Z2467,Z2467⟩,⟨Z3353,Z7062,Z3353,Z3353⟩⟩,⟨⟨(R u78 Z696 78),(R Z4534 u103 103),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R Z1789 u43 43),(R (R Z5417 u90 90) u126 126),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2677,(R (R Z6446 u64 64) u128 128),Z2677,Z2677⟩,⟨Z3594,(R (R Z7264 u64 64) u128 128),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3873,Z7453,(R u65 Z26 65)⟩,⟨(R u68 Z1010 68),(R Z4723 u126 126),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2035,(R (R Z5745 u103 103) u126 126),Z2035,Z2035⟩,⟨Z2875,Z6779,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z208 65),Z4232,Z7639,(R u65 Z208 65)⟩,⟨(R u57 (R u29 Z1242 29) 57),(R Z5179 u86 86),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨(R u107 (R u106 Z2272 106) 107),Z5974,(R u107 (R u106 Z2272 106) 107),(R u107 (R u106 Z2272 106) 107)⟩,⟨(R u121 Z3040 121),(R (R Z6931 u64 64) u128 128),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R Z517 u43 43),Z4354,(R Z7837 u47 47),(R Z517 u43 43)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z5310 u126 126),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R Z2505 u128 128),Z6246,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3415,(R (R Z7127 u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),Z4624,(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R u68 Z1848 68),(R Z5486 u126 126),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2710,Z6510,Z2710,Z2710⟩,⟨Z3675,Z7296,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3963,(R Z7483 u47 47),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1098 u30 30),(R Z5070 u86 86),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2068,Z5825,Z2068,Z2068⟩,⟨(R Z2910 u128 128),Z6825,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u15 Z290 15),(R Z4254 u90 90),Z7683,(R u15 Z290 15)⟩,⟨Z1365,(R Z5201 u90 90),Z1365,Z1365⟩,⟨(R (R Z2318 u47 47) u61 61),Z6042,(R (R Z2318 u47 47) u61 61),(R (R Z2318 u47 47) u61 61)⟩,⟨(R Z3101 u128 128),(R (R Z6958 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u68 Z577 68),Z4486,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1638 96),(R (R Z5361 u90 90) u126 126),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2598,Z6318,Z2598,Z2598⟩,⟨Z3498,Z7179,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z843 65),Z4649,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1903 117),(R Z5504 u126 126),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2738 117),(R (R Z6626 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3729,Z7347,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4164 u86 86),(R (R Z7538 u64 64) u128 128),(R u4 Z150 4)⟩,⟨Z1161,(R Z5094 u86 86),Z1161,Z1161⟩,⟨(R u106 Z2176 106),Z5843,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2934 121),(R Z6871 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4289 u90 90),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u4 Z351 4)⟩,⟨Z1389,Z5251,Z1389,Z1389⟩,⟨Z2376,Z6106,Z2376,Z2376⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R Z7015 u64 64) u128 128),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4507 u126 126),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1734 u42 42),(R Z5400 u90 90),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2645,Z6378,Z2645,Z2645⟩,⟨Z3564,(R (R Z7201 u64 64) u128 128),Z3564,Z3564⟩⟩,⟨⟨Z935,Z4676,Z935,Z935⟩,⟨Z1944,Z5688,Z1944,Z1944⟩,⟨(R u53 Z2755 53),(R (R Z6672 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3778,(R Z7385 u47 47),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3830,Z7428,(R u1 Z10 1)⟩,⟨(R u4 Z980 4),Z4706,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1976,(R Z5729 u103 103),Z1976,Z1976⟩,⟨(R u53 Z2819 53),Z6742,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z173 68),Z4195,Z7579,(R u68 Z173 68)⟩,⟨(R Z1204 u32 32),(R Z5166 u86 86),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u107 (R Z2236 u105 105) 107),(R Z5866 u126 126),(R u107 (R Z2236 u105 105) 107),(R u107 (R Z2236 u105 105) 107)⟩,⟨(R u57 Z3003 57),Z6909,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4326 u103 103),(R Z7812 u47 47),(R u65 Z421 65)⟩,⟨(R u96 Z1439 96),Z5298,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R Z2477 u47 47) u64 64),Z6206,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3372,Z7071,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z706 15),(R Z4541 u103 103),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1814 u103 103),(R Z5452 u126 126),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2693,Z6469,Z2693,Z2693⟩,⟨Z3620,(R Z7275 u47 47),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3877,Z7459,(R u65 Z30 65)⟩,⟨(R u68 Z1016 68),Z4728,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2040,(R Z5749 u103 103),Z2040,Z2040⟩,⟨(R Z2883 u64 64),Z6789,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z218 65),Z4240,(R Z7657 u47 47),(R u65 Z218 65)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5183 u86 86),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u107 Z2276 107),Z5994,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3072,Z6937,Z3072,Z3072⟩⟩,⟨⟨Z546,(R Z4361 u126 126),(R Z7843 u47 47),Z546⟩,⟨Z1571,(R (R Z5316 u90 90) u103 103),Z1571,Z1571⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6270,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3422,Z7154,Z3422,Z3422⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4634,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u68 Z1857 68),Z5491,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2716,(R (R Z6530 u64 64) u128 128),Z2716,Z2716⟩,⟨Z3683,Z7302,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4122 u86 86),(R (R Z7488 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1130,(R (R Z5076 u86 86) u90 90),Z1130,Z1130⟩,⟨Z2073,(R Z5830 u126 126),Z2073,Z2073⟩,⟨(R u57 Z2917 57),Z6837,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4267 u90 90),(R Z7702 u47 47),(R (R Z329 u79 79) u103 103)⟩,⟨Z1372,(R Z5207 u90 90),Z1372,Z1372⟩,⟨Z2325,Z6058,Z2325,Z2325⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z6970 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4491,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R (R Z5368 u90 90) u103 103),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2605,(R Z6338 u47 47),Z2605,Z2605⟩,⟨Z3527,Z7184,Z3527,Z3527⟩⟩,⟨⟨Z859,Z4656,Z859,Z859⟩,⟨(R u117 Z1917 117),(R Z5508 u126 126),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2742 117),Z6638,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3737,Z7362,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4170 u86 86),Z7548,(R u4 Z157 4)⟩,⟨Z1169,(R Z5099 u86 86),Z1169,Z1169⟩,⟨(R u106 Z2181 106),Z5847,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 Z2939 121),Z6876,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4294 u90 90),(R Z7779 u47 47),(R u68 Z365 68)⟩,⟨Z1393,(R Z5261 u103 103),Z1393,Z1393⟩,⟨(R u78 Z2383 78),Z6122,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R Z3259 u128 128),(R Z7024 u47 47),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u94 (R u78 Z684 78) 94),Z4511,(R u94 (R u78 Z684 78) 94),(R u94 (R u78 Z684 78) 94)⟩,⟨(R u106 Z1743 106),(R Z5404 u90 90),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2659,(R (R Z6400 u64 64) u128 128),Z2659,Z2659⟩,⟨Z3572,Z7220,Z3572,Z3572⟩⟩,⟨⟨Z942,Z4680,Z942,Z942⟩,⟨Z1948,Z5692,Z1948,Z1948⟩,⟨(R u53 Z2759 53),Z6682,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3784,(R Z7392 u47 47),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3854,Z7432,(R u1 Z16 1)⟩,⟨(R u4 Z987 4),(R Z4715 u126 126),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2000,(R Z5734 u103 103),Z2000,Z2000⟩,⟨(R u117 Z2833 117),Z6755,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4210 u103 103),(R (R Z7604 u64 64) u128 128),(R u1 Z180 1)⟩,⟨(R u96 Z1216 96),(R Z5171 u86 86),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u107 (R Z2241 u105 105) 107),Z5870,(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,⟨(R u121 Z3026 121),(R Z6914 u47 47),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R Z436 u105 105),Z4340,(R (R Z7822 u64 64) u128 128),(R Z436 u105 105)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),Z5302,(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨Z2485,(R Z6222 u47 47),Z2485,Z2485⟩,⟨Z3378,(R Z7079 u47 47),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z4546 u103 103) u126 126),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u4 Z1827 4),(R Z5458 u103 103),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2699,(R Z6482 u47 47),Z2699,Z2699⟩,⟨Z3641,(R Z7284 u47 47),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,Z7469,(R u65 Z34 65)⟩,⟨(R u53 (R u29 Z1032 29) 53),(R Z4732 u126 126),(R u53 (R u29 Z1032 29) 53),(R u53 (R u29 Z1032 29) 53)⟩,⟨Z2047,Z5817,Z2047,Z2047⟩,⟨Z2897,Z6798,Z2897,Z2897⟩⟩,⟨⟨(R Z249 u14 14),(R Z4245 u126 126),(R (R Z7666 u64 64) u128 128),(R Z249 u14 14)⟩,⟨(R Z1311 u30 30),(R Z5187 u86 86),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u106 Z2281 106),Z6014,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R Z3077 u64 64),(R Z6943 u47 47),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),Z4365,(R (R (R Z7850 u47 47) u64 64) u128 128),(R u4 Z555 4)⟩,⟨(R u96 Z1586 96),(R Z5323 u90 90),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6286,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3469,(R Z7160 u47 47),Z3469,Z3469⟩⟩,⟨⟨(R u78 Z799 78),Z4639,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u68 Z1863 68),Z5495,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2724 53),Z6578,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3689,(R (R Z7306 u64 64) u128 128),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4142 u86 86),Z7508,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1135,(R (R Z5082 u86 86) u90 90),Z1135,Z1135⟩,⟨(R Z2079 u103 103),Z5834,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z2922 57),(R (R Z6855 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z334,(R (R Z4272 u90 90) u103 103),(R (R Z7717 u64 64) u128 128),Z334⟩,⟨Z1377,Z5216,Z1377,Z1377⟩,⟨(R Z2346 u105 105),Z6078,(R Z2346 u105 105),(R Z2346 u105 105)⟩,⟨(R (R (R Z3180 u30 30) u61 61) u64 64),(R (R Z6981 u64 64) u128 128),(R (R (R Z3180 u30 30) u61 61) u64 64),(R (R (R Z3180 u30 30) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z592 68),Z4498,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u1 Z1668 1),(R (R Z5372 u90 90) u103 103),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2610,Z6350,Z2610,Z2610⟩,⟨Z3538,Z7193,Z3538,Z3538⟩⟩,⟨⟨Z887,(R Z4665 u126 126),Z887,Z887⟩,⟨Z1928,(R (R Z5661 u103 103) u126 126),Z1928,Z1928⟩,⟨(R u117 Z2747 117),(R (R Z6650 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3756,(R (R Z7369 u64 64) u128 128),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4177 u86 86),(R (R Z7556 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1176,(R Z5131 u86 86),Z1176,Z1176⟩,⟨(R u106 (R Z2185 u105 105) 106),Z5851,(R u106 (R Z2185 u105 105) 106),(R u106 (R Z2185 u105 105) 106)⟩,⟨Z2946,(R (R (R Z6882 u47 47) u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z373 68),(R Z4301 u90 90),(R (R Z7786 u64 64) u128 128),(R u68 Z373 68)⟩,⟨Z1398,(R (R Z5266 u103 103) u126 126),Z1398,Z1398⟩,⟨(R u106 (R u78 Z2392 78) 106),Z6145,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3319,(R (R Z7033 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R u94 (R u78 Z688 78) 94),(R Z4523 u103 103),(R u94 (R u78 Z688 78) 94),(R u94 (R u78 Z688 78) 94)⟩,⟨Z1750,(R Z5409 u90 90),Z1750,Z1750⟩,⟨Z2663,Z6416,Z2663,Z2663⟩,⟨Z3579,(R (R Z7237 u64 64) u128 128),Z3579,Z3579⟩⟩,⟨⟨Z956,Z4684,Z956,Z956⟩,⟨Z1952,(R Z5696 u126 126),Z1952,Z1952⟩,⟨(R u53 Z2763 53),(R (R Z6698 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3797,(R (R (R Z7396 u47 47) u64 64) u128 128),Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,Z7439,(R u65 Z22 65)⟩,⟨(R u68 Z1002 68),Z4719,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2030,(R Z5740 u103 103),Z2030,Z2030⟩,⟨(R u117 Z2845 117),Z6770,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z193 1),Z4227,(R (R Z7629 u64 64) u128 128),(R u1 Z193 1)⟩,⟨(R u96 Z1228 96),(R Z5175 u86 86),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2268 u42 42),Z5958,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 Z3036 121),Z6920,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4346,(R (R (R Z7831 u47 47) u64 64) u128 128),(R (R Z466 u14 14) u42 42)⟩,⟨Z1553,Z5306,Z1553,Z1553⟩,⟨(R Z2501 u128 128),(R (R Z6232 u64 64) u128 128),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3385,(R (R Z7094 u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨(R u15 Z719 15),(R Z4551 u103 103),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u4 Z1834 4),Z5481,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2704,(R (R Z6492 u64 64) u128 128),Z2704,Z2704⟩,⟨Z3647,(R Z7290 u47 47),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3885,(R (R Z7478 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1065 117),(R Z5065 u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2054,(R Z5821 u126 126),Z2054,Z2054⟩,⟨(R Z2906 u128 128),(R (R Z6805 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u78 Z263 78),Z4250,(R (R Z7677 u64 64) u128 128),(R u78 Z263 78)⟩,⟨Z1346,(R Z5191 u86 86),Z1346,Z1346⟩,⟨Z2295,(R (R Z6028 u64 64) u128 128),Z2295,Z2295⟩,⟨Z3093,Z6952,Z3093,Z3093⟩⟩,⟨⟨(R u4 Z563 4),(R Z4470 u103 103),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R (R Z5352 u90 90) u103 103),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨Z2581,Z6298,Z2581,Z2581⟩,⟨Z3473,(R (R (R Z7171 u47 47) u64 64) u128 128),Z3473,Z3473⟩⟩,⟨⟨Z811,Z4645,Z811,Z811⟩,⟨(R u53 Z1874 53),Z5499,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2732 53),(R (R Z6598 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3696,(R (R Z7331 u64 64) u128 128),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4158 u86 86),Z7518,(R u4 Z145 4)⟩,⟨Z1153,(R (R (R Z5086 u86 86) u90 90) u126 126),Z1153,Z1153⟩,⟨(R u57 Z2102 57),Z5838,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R u57 Z2929 57) u61 61),(R (R Z6862 u64 64) u128 128),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4284 u90 90),(R Z7724 u47 47),(R u4 Z341 4)⟩,⟨Z1384,(R Z5220 u126 126),Z1384,Z1384⟩,⟨Z2351,Z6094,Z2351,Z2351⟩,⟨Z3211,(R (R Z6991 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z632 78),Z4502,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u65 Z1698 65),(R (R Z5395 u90 90) u126 126),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2633,Z6368,Z2633,Z2633⟩,⟨Z3547,Z7197,Z3547,Z3547⟩⟩,⟨⟨(R Z914 u90 90),Z4670,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1937,Z5684,Z1937,Z1937⟩,⟨(R u117 Z2751 117),(R Z6662 u47 47),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3762,Z7379,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4182 u86 86) u126 126),(R Z7561 u47 47),(R u68 Z165 68)⟩,⟨Z1180,(R Z5137 u86 86),Z1180,Z1180⟩,⟨(R u107 Z2221 107),(R Z5858 u126 126),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u57 Z2951 57),Z6895,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z384,(R (R Z4306 u90 90) u126 126),(R Z7794 u47 47),Z384⟩,⟨(R Z1419 u32 32),(R Z5290 u126 126),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u107 Z2439 107),(R (R Z6166 u64 64) u128 128),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3339,Z7042,Z3339,Z3339⟩⟩,⟨⟨(R u94 (R u78 Z692 78) 94),(R Z4527 u103 103),(R u94 (R u78 Z692 78) 94),(R u94 (R u78 Z692 78) 94)⟩,⟨Z1765,(R (R Z5413 u90 90) u126 126),Z1765,Z1765⟩,⟨Z2668,Z6430,Z2668,Z2668⟩,⟨Z3586,Z7259,Z3586,Z3586⟩⟩,⟨⟨Z966,Z4689,Z966,Z966⟩,⟨Z1964,Z5702,Z1964,Z1964⟩,⟨(R (R Z2805 u86 86) u126 126),(R (R (R Z6708 u47 47) u64 64) u128 128),(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩,⟨Z3806,Z7404,Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3827,Z7412,(R u1 Z7 1)⟩,⟨(R u4 Z973 4),(R Z4701 u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1973,(R Z5707 u126 126),Z1973,Z1973⟩,⟨(R u53 Z2810 53),(R (R Z6730 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z170 68),(R Z4188 u86 86),Z7567,(R u68 Z170 68)⟩,⟨Z1195,(R (R (R Z5146 u86 86) u103 103) u126 126),Z1195,Z1195⟩,⟨(R u107 Z2233 107),Z5863,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6902,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4311 u90 90),Z7806,(R u1 Z398 1)⟩,⟨Z1429,Z5295,Z1429,Z1429⟩,⟨Z2469,Z6182,Z2469,Z2469⟩,⟨Z3355,(R (R Z7067 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R u94 (R u78 Z697 78) 94),(R Z4536 u103 103),(R u94 (R u78 Z697 78) 94),(R u94 (R u78 Z697 78) 94)⟩,⟨(R Z1790 u43 43),Z5446,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2681,(R (R Z6448 u64 64) u128 128),Z2681,Z2681⟩,⟨Z3595,(R Z7269 u47 47),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3874,Z7455,(R u65 Z27 65)⟩,⟨(R u68 Z1012 68),(R Z4724 u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2036,(R Z5746 u103 103),Z2036,Z2036⟩,⟨Z2878,Z6781,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z212 65),Z4234,Z7641,(R u65 Z212 65)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R Z5180 u86 86),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R u107 Z2273 107),Z5978,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u121 (R u107 Z3041 107) 121),Z6932,(R u121 (R u107 Z3041 107) 121),(R u121 (R u107 Z3041 107) 121)⟩⟩,⟨⟨(R u107 Z529 107),Z4355,(R (R Z7839 u64 64) u128 128),(R u107 Z529 107)⟩,⟨(R u29 Z1568 29),Z5311,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2506 u128 128),Z6250,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3417,(R Z7142 u47 47),Z3417,Z3417⟩⟩,⟨⟨Z758,Z4626,Z758,Z758⟩,⟨(R u68 Z1851 68),Z5487,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2713,Z6514,Z2713,Z2713⟩,⟨Z3677,Z7298,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z3966 u126 126),Z7484,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1099,(R (R Z5071 u86 86) u126 126),Z1099,Z1099⟩,⟨Z2070,(R Z5826 u126 126),Z2070,Z2070⟩,⟨(R Z2911 u128 128),(R (R Z6828 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4256 u90 90),(R (R Z7684 u64 64) u128 128),(R u15 Z301 15)⟩,⟨Z1367,(R Z5202 u90 90),Z1367,Z1367⟩,⟨(R (R Z2319 u47 47) u61 61),Z6046,(R (R Z2319 u47 47) u61 61),(R (R Z2319 u47 47) u61 61)⟩,⟨Z3102,Z6965,Z3102,Z3102⟩⟩,⟨⟨(R u68 Z580 68),Z4487,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1640 96),(R Z5362 u90 90),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2599,Z6322,Z2599,Z2599⟩,⟨Z3501,Z7180,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z845 65),Z4650,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1905 117),Z5505,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2739 117),(R (R Z6628 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3730,(R Z7350 u47 47),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4166 u86 86),Z7540,(R u4 Z153 4)⟩,⟨Z1163,(R Z5095 u86 86),Z1163,Z1163⟩,⟨(R u106 Z2177 106),Z5844,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2935 121),Z6872,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4290 u90 90),(R (R Z7732 u64 64) u128 128),(R u4 Z352 4)⟩,⟨Z1390,(R Z5256 u126 126),Z1390,Z1390⟩,⟨(R u78 Z2378 78),Z6110,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R (R Z3237 u47 47) u61 61),Z7018,(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R u94 (R u78 Z681 78) 94),(R Z4508 u126 126),(R u94 (R u78 Z681 78) 94),(R u94 (R u78 Z681 78) 94)⟩,⟨Z1735,(R (R Z5401 u90 90) u126 126),Z1735,Z1735⟩,⟨Z2646,Z6382,Z2646,Z2646⟩,⟨Z3566,(R Z7212 u47 47),Z3566,Z3566⟩⟩,⟨⟨Z938,Z4677,Z938,Z938⟩,⟨Z1945,Z5689,Z1945,Z1945⟩,⟨(R u53 Z2756 53),Z6674,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3780,(R (R Z7387 u64 64) u128 128),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3833,Z7429,(R u1 Z11 1)⟩,⟨(R u4 Z982 4),Z4708,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1984,(R (R Z5730 u103 103) u126 126),Z1984,Z1984⟩,⟨(R u53 Z2820 53),(R (R Z6747 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z174 68),Z4196,(R Z7585 u47 47),(R u68 Z174 68)⟩,⟨(R Z1207 u32 32),(R Z5168 u86 86),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u107 (R Z2237 u105 105) 107),Z5867,(R u107 (R Z2237 u105 105) 107),(R u107 (R Z2237 u105 105) 107)⟩,⟨(R u57 Z3010 57),Z6910,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4328 u103 103),(R (R Z7814 u64 64) u128 128),(R u65 Z424 65)⟩,⟨(R Z1444 u90 90),Z5299,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R (R Z2478 u47 47) u64 64),Z6210,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3373,Z7075,Z3373,Z3373⟩⟩,⟨⟨(R u15 Z707 15),(R Z4542 u103 103),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1818,Z5453,Z1818,Z1818⟩,⟨Z2694,Z6470,Z2694,Z2694⟩,⟨Z3633,(R (R Z7277 u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3878,(R (R Z7460 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z1018,(R Z4729 u126 126),Z1018,Z1018⟩,⟨Z2042,(R (R Z5750 u103 103) u126 126),Z2042,Z2042⟩,⟨Z2891,(R Z6790 u47 47),Z2891,Z2891⟩⟩,⟨⟨(R u65 Z219 65),Z4241,(R (R Z7659 u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1302,(R Z5184 u86 86),Z1302,Z1302⟩,⟨(R u107 Z2278 107),Z6002,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R Z3073 u64 64),Z6940,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4362 u126 126),(R (R Z7845 u64 64) u128 128),(R u4 Z548 4)⟩,⟨(R u15 Z1572 15),(R Z5319 u90 90),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6274,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3424,(R Z7155 u47 47),Z3424,Z3424⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4635,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u68 Z1859 68),(R Z5492 u126 126),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2717,(R (R Z6532 u64 64) u128 128),Z2717,Z2717⟩,⟨Z3684,Z7303,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4124 u86 86),Z7494,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1131,(R (R (R Z5077 u86 86) u90 90) u103 103),Z1131,Z1131⟩,⟨Z2076,Z5831,Z2076,Z2076⟩,⟨(R u57 Z2918 57),(R (R Z6838 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z330 u103 103),(R Z4268 u90 90),(R (R Z7704 u64 64) u128 128),(R Z330 u103 103)⟩,⟨Z1373,(R Z5211 u103 103),Z1373,Z1373⟩,⟨Z2336,Z6070,Z2336,Z2336⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6976,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4492,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1649 96),(R (R Z5369 u90 90) u103 103),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2607,Z6342,Z2607,Z2607⟩,⟨Z3530,(R (R Z7187 u64 64) u128 128),Z3530,Z3530⟩⟩,⟨⟨Z864,Z4657,Z864,Z864⟩,⟨(R Z1919 u103 103),(R Z5655 u103 103),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2743 117),(R Z6642 u47 47),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3738,Z7364,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4174 u86 86),(R Z7549 u47 47),(R u4 Z158 4)⟩,⟨Z1172,(R (R Z5100 u86 86) u126 126),Z1172,Z1172⟩,⟨(R u106 Z2182 106),(R Z5848 u126 126),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2941 121),(R (R Z6877 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4297 u90 90),(R (R Z7781 u64 64) u128 128),(R u68 Z366 68)⟩,⟨Z1394,(R Z5262 u103 103),Z1394,Z1394⟩,⟨(R u106 Z2385 106),Z6126,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R Z3260 u128 128),(R (R Z7026 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u78 Z685 78),Z4512,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1744,(R (R Z5406 u90 90) u126 126),Z1744,Z1744⟩,⟨Z2660,Z6402,Z2660,Z2660⟩,⟨Z3574,(R Z7224 u47 47),Z3574,Z3574⟩⟩,⟨⟨Z948,Z4681,Z948,Z948⟩,⟨Z1949,Z5693,Z1949,Z1949⟩,⟨(R u53 Z2760 53),(R (R Z6686 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3786,Z7393,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3858,(R (R Z7433 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u4 Z989 4),(R Z4716 u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2001 u47 47),(R Z5735 u103 103),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2834 117),(R Z6761 u47 47),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4212 u103 103),(R (R Z7617 u64 64) u128 128),(R u1 Z181 1)⟩,⟨(R u96 Z1217 96),(R Z5172 u86 86),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2242,(R Z5871 u126 126),Z2242,Z2242⟩,⟨(R u121 Z3027 121),Z6915,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z440,Z4342,(R Z7824 u47 47),Z440⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z5303,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨Z2489,(R Z6224 u47 47),Z2489,Z2489⟩,⟨Z3380,(R (R Z7081 u64 64) u128 128),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z4548 u103 103) u126 126),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u4 Z1828 4),(R Z5460 u103 103),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2700,Z6486,Z2700,Z2700⟩,⟨Z3642,(R (R Z7286 u64 64) u128 128),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z35,Z3882,(R (R Z7473 u64 64) u128 128),Z35⟩,⟨(R u53 (R u29 Z1038 29) 53),(R (R Z5057 u86 86) u90 90),(R u53 (R u29 Z1038 29) 53),(R u53 (R u29 Z1038 29) 53)⟩,⟨Z2051,Z5818,Z2051,Z2051⟩,⟨Z2898,Z6800,Z2898,Z2898⟩⟩,⟨⟨(R Z250 u14 14),(R Z4246 u126 126),(R Z7670 u47 47),(R Z250 u14 14)⟩,⟨Z1312,(R (R Z5188 u86 86) u126 126),Z1312,Z1312⟩,⟨(R u106 Z2282 106),(R Z6018 u47 47),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3078 u64 64),Z6944,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4366,(R (R Z7851 u64 64) u128 128),(R u4 Z557 4)⟩,⟨(R u96 Z1588 96),(R Z5324 u90 90),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6290 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3470,(R (R Z7162 u64 64) u128 128),Z3470,Z3470⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4640,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u68 Z1864 68),Z5496,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2725 53),(R Z6592 u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3690,Z7313,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4143 u86 86),Z7510,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1137,(R (R Z5083 u86 86) u90 90),Z1137,Z1137⟩,⟨(R Z2080 u103 103),(R Z5835 u126 126),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u57 Z2926 57),Z6858,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4281 u90 90),Z7719,(R u4 Z335 4)⟩,⟨Z1378,Z5217,Z1378,Z1378⟩,⟨(R Z2347 u105 105),Z6082,(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨(R (R (R Z3181 u30 30) u61 61) u64 64),Z6983,(R (R (R Z3181 u30 30) u61 61) u64 64),(R (R (R Z3181 u30 30) u61 61) u64 64)⟩⟩,⟨⟨Z595,Z4499,Z595,Z595⟩,⟨(R u1 Z1672 1),(R Z5390 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2611,Z6354,Z2611,Z2611⟩,⟨Z3540,Z7194,Z3540,Z3540⟩⟩,⟨⟨Z894,(R Z4666 u126 126),Z894,Z894⟩,⟨Z1931,Z5680,Z1931,Z1931⟩,⟨(R u117 Z2748 117),(R (R Z6652 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3758,(R Z7374 u47 47),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4178 u86 86),(R Z7558 u47 47),(R u68 Z162 68)⟩,⟨Z1177,(R Z5132 u86 86),Z1177,Z1177⟩,⟨(R u106 (R Z2186 u105 105) 106),(R Z5852 u126 126),(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨(R u57 Z2947 57),(R (R Z6883 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4302 u90 90),(R Z7788 u47 47),(R u68 Z377 68)⟩,⟨Z1409,(R Z5267 u103 103),Z1409,Z1409⟩,⟨(R u107 Z2428 107),Z6146,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3331,(R (R (R Z7035 u47 47) u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u78 Z689 78),(R Z4524 u103 103),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u106 Z1752 106),(R (R Z5410 u90 90) u126 126),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2665,Z6422,Z2665,Z2665⟩,⟨Z3581,Z7243,Z3581,Z3581⟩⟩,⟨⟨Z958,(R Z4685 u126 126),Z958,Z958⟩,⟨Z1961,Z5697,Z1961,Z1961⟩,⟨(R u117 Z2780 117),(R (R Z6700 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3799,(R (R Z7397 u64 64) u128 128),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3862,Z7440,(R u65 Z23 65)⟩,⟨(R u68 Z1004 68),Z4720,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2032,(R (R Z5741 u103 103) u126 126),Z2032,Z2032⟩,⟨(R u117 Z2847 117),Z6773,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z202 65),Z4228,(R (R (R Z7631 u47 47) u64 64) u128 128),(R u65 Z202 65)⟩,⟨(R Z1231 u86 86),(R (R Z5176 u86 86) u126 126),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u107 (R u106 Z2269 106) 107),Z5962,(R u107 (R u106 Z2269 106) 107),(R u107 (R u106 Z2269 106) 107)⟩,⟨(R u121 (R u107 Z3037 107) 121),Z6923,(R u121 (R u107 Z3037 107) 121),(R u121 (R u107 Z3037 107) 121)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4350,(R (R Z7832 u64 64) u128 128),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u29 Z1564 29),Z5307,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2502,Z6234,Z2502,Z2502⟩,⟨Z3388,Z7112,Z3388,Z3388⟩⟩,⟨⟨(R u15 Z722 15),(R Z4552 u103 103),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u4 Z1836 4),Z5482,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2705,Z6498,Z2705,Z2705⟩,⟨Z3651,(R (R (R Z7291 u47 47) u64 64) u128 128),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3886,Z7479,(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z5066 u86 86),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2055,Z5822,Z2055,Z2055⟩,⟨(R Z2907 u128 128),Z6812,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u78 Z269 78),Z4251,(R Z7679 u47 47),(R u78 Z269 78)⟩,⟨Z1349,(R (R Z5192 u86 86) u126 126),Z1349,Z1349⟩,⟨Z2302,Z6030,Z2302,Z2302⟩,⟨Z3098,Z6953,Z3098,Z3098⟩⟩,⟨⟨(R u4 Z564 4),(R Z4472 u103 103),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R Z5355 u90 90),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2582,Z6302,Z2582,Z2582⟩,⟨Z3483,(R (R Z7172 u64 64) u128 128),Z3483,Z3483⟩⟩,⟨⟨(R u1 Z814 1),Z4646,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u53 Z1879 53),(R Z5501 u126 126),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2735 53),(R (R Z6600 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3725,Z7337,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4161 u86 86),Z7520,(R u4 Z146 4)⟩,⟨Z1155,(R (R Z5087 u86 86) u90 90),Z1155,Z1155⟩,⟨(R u106 Z2173 106),Z5839,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2930 121),(R Z6866 u47 47),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4285 u90 90),(R (R Z7726 u64 64) u128 128),(R u4 Z345 4)⟩,⟨Z1386,Z5221,Z1386,Z1386⟩,⟨Z2356,(R (R Z6098 u64 64) u128 128),Z2356,Z2356⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z7007,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z634 78),Z4504,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1706 u105 105),(R Z5396 u90 90),(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2634,Z6370,Z2634,Z2634⟩,⟨Z3548,Z7198,Z3548,Z3548⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z4671,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1939,(R Z5685 u126 126),Z1939,Z1939⟩,⟨(R u117 Z2752 117),Z6666,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3763,Z7381,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4184 u86 86) u126 126),Z7562,(R u68 Z166 68)⟩,⟨Z1181,(R (R Z5140 u86 86) u103 103),Z1181,Z1181⟩,⟨(R u107 Z2222 107),Z5859,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u57 Z2953 57),Z6897,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z387,(R (R Z4307 u90 90) u126 126),(R (R (R Z7795 u47 47) u64 64) u128 128),Z387⟩,⟨(R Z1420 u32 32),Z5291,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2451 u79 79) u103 103),(R (R Z6168 u64 64) u128 128),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3341,(R Z7050 u47 47),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z693 78),(R Z4528 u103 103),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1771,(R Z5414 u90 90),Z1771,Z1771⟩,⟨Z2671,Z6434,Z2671,Z2671⟩,⟨Z3589,Z7260,Z3589,Z3589⟩⟩,⟨⟨Z967,Z4690,Z967,Z967⟩,⟨Z1966,(R Z5703 u126 126),Z1966,Z1966⟩,⟨Z2806,(R (R Z6710 u64 64) u128 128),Z2806,Z2806⟩,⟨Z3808,Z7405,Z3808,Z3808⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3828,(R (R Z7422 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R u4 Z976 4),(R Z4702 u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1974,(R Z5727 u103 103),Z1974,Z1974⟩,⟨(R u53 Z2817 53),Z6734,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4190 u90 90),Z7576,(R u68 Z171 68)⟩,⟨Z1198,(R (R Z5147 u86 86) u103 103),Z1198,Z1198⟩,⟨(R u107 Z2234 107),(R Z5864 u126 126),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u57 Z3000 57),Z6905,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4312 u90 90),(R (R Z7807 u64 64) u128 128),(R u65 Z415 65)⟩,⟨Z1430,(R Z5296 u126 126),Z1430,Z1430⟩,⟨Z2472,Z6186,Z2472,Z2472⟩,⟨Z3357,Z7068,Z3357,Z3357⟩⟩,⟨⟨(R u94 (R u78 Z698 78) 94),(R Z4538 u103 103),(R u94 (R u78 Z698 78) 94),(R u94 (R u78 Z698 78) 94)⟩,⟨(R u107 Z1799 107),Z5447,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2690,Z6450,Z2690,Z2690⟩,⟨Z3596,(R (R Z7271 u64 64) u128 128),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3875,Z7456,(R u65 Z28 65)⟩,⟨(R u68 Z1013 68),Z4725,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2038,(R Z5747 u103 103),Z2038,Z2038⟩,⟨(R Z2880 u64 64),Z6784,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z213 65),Z4236,(R (R Z7642 u64 64) u128 128),(R u65 Z213 65)⟩,⟨(R u121 Z1276 121),(R (R Z5181 u86 86) u126 126),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2274 107),Z5982,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3052,Z6934,Z3052,Z3052⟩⟩,⟨⟨(R u107 Z535 107),Z4356,(R (R (R Z7841 u47 47) u64 64) u128 128),(R u107 Z535 107)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z5312 u126 126),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨Z2507,Z6258,Z2507,Z2507⟩,⟨Z3418,(R (R Z7144 u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z765 15),Z4628,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u68 Z1853 68),Z5488,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2714,Z6518,Z2714,Z2714⟩,⟨Z3680,Z7299,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z88,(R Z3967 u126 126),(R (R Z7485 u64 64) u128 128),Z88⟩,⟨(R Z1101 u30 30),(R Z5072 u86 86),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2071,Z5827,Z2071,Z2071⟩,⟨(R u57 Z2914 57),Z6831,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z304,(R Z4265 u90 90),(R (R (R Z7686 u47 47) u64 64) u128 128),Z304⟩,⟨Z1368,(R Z5205 u90 90),Z1368,Z1368⟩,⟨(R Z2320 u61 61),Z6050,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R Z3103 u128 128),Z6967,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u68 Z581 68),Z4488,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 (R u94 Z1643 94) 96),(R (R Z5365 u90 90) u103 103),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨Z2601,Z6326,Z2601,Z2601⟩,⟨Z3503,Z7182,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z851 65),Z4652,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1907 117),(R Z5506 u126 126),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2740 117),Z6630,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3733,Z7351,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4167 u86 86),Z7542,(R u4 Z154 4)⟩,⟨Z1165,(R Z5096 u86 86),Z1165,Z1165⟩,⟨(R u106 Z2178 106),(R Z5845 u126 126),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2936 121),(R (R Z6873 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4291 u90 90),(R Z7773 u47 47),(R u4 Z353 4)⟩,⟨Z1391,Z5257,Z1391,Z1391⟩,⟨(R u106 Z2379 106),Z6116,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3257,(R (R Z7021 u64 64) u128 128),Z3257,Z3257⟩⟩,⟨⟨(R u78 Z682 78),Z4509,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R Z1736 u42 42),(R Z5402 u90 90),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2649,Z6394,Z2649,Z2649⟩,⟨Z3568,(R (R Z7214 u64 64) u128 128),Z3568,Z3568⟩⟩,⟨⟨Z940,Z4678,Z940,Z940⟩,⟨Z1946,Z5690,Z1946,Z1946⟩,⟨(R u53 Z2757 53),(R Z6678 u47 47),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3782,Z7390,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3837,Z7430,(R u1 Z12 1)⟩,⟨(R u4 Z984 4),(R Z4713 u126 126),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1990,(R Z5731 u103 103),Z1990,Z1990⟩,⟨(R u53 Z2821 53),Z6748,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z175,Z4206,Z7586,Z175⟩,⟨(R Z1208 u32 32),(R Z5169 u86 86),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u107 (R Z2238 u105 105) 107),(R Z5868 u126 126),(R u107 (R Z2238 u105 105) 107),(R u107 (R Z2238 u105 105) 107)⟩,⟨(R u57 Z3012 57),Z6912,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4337,(R (R (R Z7816 u47 47) u64 64) u128 128),(R u65 Z427 65)⟩,⟨(R u29 Z1459 29),Z5300,(R u29 Z1459 29),(R u29 Z1459 29)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6214,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3375,Z7076,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z708 15),(R Z4544 u103 103),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u4 Z1822 4),(R Z5456 u103 103),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2697,Z6474,Z2697,Z2697⟩,⟨Z3635,(R Z7280 u47 47),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3879,Z7463,(R u65 Z32 65)⟩,⟨Z1023,(R Z4730 u126 126),Z1023,Z1023⟩,⟨Z2044,(R Z5751 u103 103),Z2044,Z2044⟩,⟨Z2892,Z6791,Z2892,Z2892⟩⟩,⟨⟨Z225,Z4242,Z7661,Z225⟩,⟨Z1308,(R (R Z5185 u86 86) u126 126),Z1308,Z1308⟩,⟨(R u106 Z2279 106),Z6006,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z3074 u64 64),Z6941,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4363 u126 126),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u4 Z551 4)⟩,⟨(R u15 Z1573 15),(R Z5320 u90 90),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6278,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3462,(R (R Z7157 u64 64) u128 128),Z3462,Z3462⟩⟩,⟨⟨(R u78 Z797 78),Z4637,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u68 Z1860 68),Z5493,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2718,Z6574,Z2718,Z2718⟩,⟨Z3686,(R Z7304 u47 47),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4126 u86 86) u90 90),Z7501,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1132,(R (R Z5080 u86 86) u90 90),Z1132,Z1132⟩,⟨(R Z2077 u103 103),Z5832,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u57 Z2920 57),Z6850,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R (R Z4269 u90 90) u103 103),Z7714,(R (R Z332 u79 79) u103 103)⟩,⟨Z1374,Z5214,Z1374,Z1374⟩,⟨(R Z2342 u105 105),Z6074,(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3175,Z6978,Z3175,Z3175⟩⟩,⟨⟨(R u68 Z589 68),Z4494,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z5370 u90 90) u103 103),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2608,(R (R Z6346 u64 64) u128 128),Z2608,Z2608⟩,⟨Z3531,Z7190,Z3531,Z3531⟩⟩,⟨⟨Z882,Z4658,Z882,Z882⟩,⟨Z1924,(R Z5656 u103 103),Z1924,Z1924⟩,⟨(R u117 Z2744 117),(R Z6644 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3739,Z7365,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4175 u86 86),Z7550,(R u68 Z159 68)⟩,⟨Z1174,(R Z5101 u86 86),Z1174,Z1174⟩,⟨(R u106 (R Z2183 u105 105) 106),Z5849,(R u106 (R Z2183 u105 105) 106),(R u106 (R Z2183 u105 105) 106)⟩,⟨(R u121 Z2943 121),(R Z6878 u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4298 u90 90),Z7782,(R u68 Z367 68)⟩,⟨Z1396,(R Z5263 u103 103),Z1396,Z1396⟩,⟨(R u106 (R u78 Z2387 78) 106),Z6134,(R u106 (R u78 Z2387 78) 106),(R u106 (R u78 Z2387 78) 106)⟩,⟨(R Z3261 u128 128),(R (R Z7030 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u94 (R u78 Z686 78) 94),(R Z4521 u103 103),(R u94 (R u78 Z686 78) 94),(R u94 (R u78 Z686 78) 94)⟩,⟨(R u106 Z1746 106),(R Z5407 u90 90),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2661,Z6406,Z2661,Z2661⟩,⟨Z3575,(R (R Z7226 u64 64) u128 128),Z3575,Z3575⟩⟩,⟨⟨Z952,Z4682,Z952,Z952⟩,⟨Z1950,Z5694,Z1950,Z1950⟩,⟨(R u53 Z2761 53),(R (R Z6688 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3787,(R (R Z7394 u64 64) u128 128),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3859,Z7437,(R u65 Z20 65)⟩,⟨(R u4 Z990 4),Z4717,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2002 u47 47),(R (R Z5736 u103 103) u126 126),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u117 Z2836 117),(R (R Z6763 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u1 Z182 1),Z4224,(R (R Z7622 u64 64) u128 128),(R u1 Z182 1)⟩,⟨Z1218,(R Z5173 u86 86),Z1218,Z1218⟩,⟨(R (R Z2264 u42 42) u43 43),(R Z5872 u126 126),(R (R Z2264 u42 42) u43 43),(R (R Z2264 u42 42) u43 43)⟩,⟨(R u121 (R u107 Z3028 107) 121),(R (R Z6916 u64 64) u128 128),(R u121 (R u107 Z3028 107) 121),(R u121 (R u107 Z3028 107) 121)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4344,(R (R Z7826 u64 64) u128 128),(R (R Z462 u14 14) u42 42)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z5304,(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨Z2491,Z6226,Z2491,Z2491⟩,⟨Z3382,Z7087,Z3382,Z3382⟩⟩,⟨⟨(R u15 Z716 15),(R Z4549 u103 103),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u4 Z1831 4),(R (R Z5462 u103 103) u126 126),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2701,(R (R Z6489 u64 64) u128 128),Z2701,Z2701⟩,⟨Z3644,(R Z7287 u47 47),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3883,Z7474,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 (R u29 Z1043 29) 53),(R Z5058 u86 86),(R u53 (R u29 Z1043 29) 53),(R u53 (R u29 Z1043 29) 53)⟩,⟨Z2052,Z5819,Z2052,Z2052⟩,⟨Z2901,Z6802,Z2901,Z2901⟩⟩,⟨⟨(R Z253 u14 14),(R Z4248 u126 126),Z7671,(R Z253 u14 14)⟩,⟨(R Z1313 u30 30),(R Z5189 u86 86),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2285,Z6022,Z2285,Z2285⟩,⟨Z3087,(R (R Z6945 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u4 Z560 4),Z4367,(R (R (R Z7852 u47 47) u64 64) u128 128),(R u4 Z560 4)⟩,⟨Z1597,(R (R Z5325 u90 90) u126 126),Z1597,Z1597⟩,⟨Z2560,(R (R Z6292 u64 64) u128 128),Z2560,Z2560⟩,⟨Z3471,(R Z7164 u47 47),Z3471,Z3471⟩⟩,⟨⟨(R u96 Z803 96),(R Z4641 u126 126),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1865,(R Z5497 u126 126),Z1865,Z1865⟩,⟨(R u53 Z2728 53),Z6594,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3691,Z7316,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4146 u86 86) u103 103),(R (R Z7511 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1146,(R (R Z5084 u86 86) u90 90),Z1146,Z1146⟩,⟨(R Z2081 u103 103),Z5836,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u57 Z2927 57),(R Z6860 u47 47),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4282 u90 90),(R Z7720 u47 47),(R u4 Z339 4)⟩,⟨Z1379,Z5218,Z1379,Z1379⟩,⟨Z2348,Z6086,Z2348,Z2348⟩,⟨(R (R (R Z3182 u30 30) u61 61) u64 64),Z6986,(R (R (R Z3182 u30 30) u61 61) u64 64),(R (R (R Z3182 u30 30) u61 61) u64 64)⟩⟩,⟨⟨Z599,Z4500,Z599,Z599⟩,⟨(R u65 Z1689 65),(R Z5393 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,Z6358,Z2613,Z2613⟩,⟨Z3543,Z7195,Z3543,Z3543⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R Z4667 u126 126),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1933,Z5682,Z1933,Z1933⟩,⟨(R u117 Z2749 117),Z6654,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3759,(R (R Z7376 u64 64) u128 128),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4179 u86 86),Z7559,(R u68 Z163 68)⟩,⟨Z1178,(R Z5135 u86 86),Z1178,Z1178⟩,⟨(R u106 (R Z2187 u105 105) 106),(R Z5855 u126 126),(R u106 (R Z2187 u105 105) 106),(R u106 (R Z2187 u105 105) 106)⟩,⟨(R u57 Z2948 57),Z6886,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4303 u90 90),(R (R Z7790 u64 64) u128 128),(R u68 Z378 68)⟩,⟨Z1410,Z5285,Z1410,Z1410⟩,⟨Z2430,Z6150,Z2430,Z2430⟩,⟨Z3335,(R (R Z7036 u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨(R u94 (R u78 Z690 78) 94),(R Z4525 u103 103),(R u94 (R u78 Z690 78) 94),(R u94 (R u78 Z690 78) 94)⟩,⟨(R u106 Z1755 106),(R Z5411 u90 90),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2666,Z6425,Z2666,Z2666⟩,⟨Z3583,(R (R Z7247 u64 64) u128 128),Z3583,Z3583⟩⟩,⟨⟨Z961,(R Z4686 u126 126),Z961,Z961⟩,⟨Z1962,Z5698,Z1962,Z1962⟩,⟨(R u117 Z2782 117),(R Z6702 u47 47),(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3801,Z7399,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R Z7441 u47 47),(R u65 Z24 65)⟩,⟨(R u68 Z1006 68),(R Z4721 u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2033,(R Z5742 u103 103),Z2033,Z2033⟩,⟨Z2859,(R Z6776 u47 47),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z206 65),Z4229,(R (R Z7632 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1235,(R Z5177 u86 86),Z1235,Z1235⟩,⟨(R u107 (R u106 Z2270 106) 107),Z5966,(R u107 (R u106 Z2270 106) 107),(R u107 (R u106 Z2270 106) 107)⟩,⟨(R u121 Z3038 121),Z6924,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4352,(R Z7834 u47 47),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z5308 u126 126),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R Z2503 u128 128),Z6238,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3412,(R (R Z7117 u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),Z4622,(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R u4 Z1837 4),Z5484,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2706,Z6506,Z2706,Z2706⟩,⟨Z3670,(R (R Z7292 u64 64) u128 128),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3907,(R Z7480 u47 47),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1082,(R Z5067 u86 86),Z1082,Z1082⟩,⟨Z2056,Z5823,Z2056,Z2056⟩,⟨Z2908,(R (R Z6817 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R Z277 u86 86),Z4252,Z7680,(R Z277 u86 86)⟩,⟨Z1363,(R Z5193 u90 90),Z1363,Z1363⟩,⟨Z2313,Z6034,Z2313,Z2313⟩,⟨(R Z3099 u128 128),Z6955,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u4 Z566 4),Z4482,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R Z5356 u90 90),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2583,Z6306,Z2583,Z2583⟩,⟨Z3491,Z7173,Z3491,Z3491⟩⟩,⟨⟨Z833,Z4647,Z833,Z833⟩,⟨(R u53 Z1885 53),Z5502,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R (R u53 Z2736 53) u61 61),Z6606,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3726,Z7338,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4162 u86 86),(R (R Z7521 u64 64) u128 128),(R u4 Z147 4)⟩,⟨Z1158,(R Z5090 u86 86),Z1158,Z1158⟩,⟨(R u106 Z2174 106),(R Z5841 u126 126),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2931 121),Z6867,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4286 u90 90),Z7728,(R u4 Z346 4)⟩,⟨Z1387,(R Z5247 u103 103),Z1387,Z1387⟩,⟨Z2362,(R (R Z6100 u64 64) u128 128),Z2362,Z2362⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7008 u64 64) u128 128),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z4505 u126 126),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1712,(R Z5397 u90 90),Z1712,Z1712⟩,⟨Z2635,Z6374,Z2635,Z2635⟩,⟨Z3550,(R Z7199 u47 47),Z3550,Z3550⟩⟩,⟨⟨(R (R Z916 u86 86) u90 90),Z4672,(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z1942,Z5686,Z1942,Z1942⟩,⟨Z2753,(R (R Z6669 u64 64) u128 128),Z2753,Z2753⟩,⟨Z3775,(R (R Z7382 u64 64) u128 128),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4185 u86 86),(R (R Z7563 u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1182,(R (R Z5141 u86 86) u103 103),Z1182,Z1182⟩,⟨(R u107 Z2224 107),(R Z5860 u126 126),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u57 Z2955 57),Z6899,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4308 u90 90) u126 126),(R (R Z7796 u64 64) u128 128),(R u1 Z389 1)⟩,⟨(R u96 Z1425 96),Z5292,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2454,Z6170,Z2454,Z2454⟩,⟨Z3351,(R (R Z7052 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R u94 (R u78 Z694 78) 94),(R Z4530 u103 103),(R u94 (R u78 Z694 78) 94),(R u94 (R u78 Z694 78) 94)⟩,⟨Z1777,(R (R Z5415 u90 90) u126 126),Z1777,Z1777⟩,⟨Z2673,(R Z6438 u47 47),Z2673,Z2673⟩,⟨Z3591,(R Z7262 u47 47),Z3591,Z3591⟩⟩,⟨⟨Z968,Z4692,Z968,Z968⟩,⟨Z1968,Z5704,Z1968,Z1968⟩,⟨(R u53 Z2807 53),Z6716,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3809,Z7407,Z3809,Z3809⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3829,Z7423,(R u1 Z9 1)⟩,⟨(R u4 Z978 4),(R Z4704 u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1975,(R Z5728 u103 103),Z1975,Z1975⟩,⟨(R u53 Z2818 53),Z6740,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z172 68),Z4194,(R (R Z7577 u64 64) u128 128),(R u68 Z172 68)⟩,⟨(R Z1203 u32 32),(R Z5165 u86 86),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u107 Z2235 107),Z5865,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u57 Z3001 57),Z6908,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4322,(R Z7809 u47 47),(R u65 Z418 65)⟩,⟨(R u96 Z1438 96),Z5297,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R (R Z2475 u47 47) u64 64),Z6198,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3359,Z7070,Z3359,Z3359⟩⟩,⟨⟨(R u78 Z700 78),(R Z4540 u103 103),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u107 Z1805 107),Z5450,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2691,Z6458,Z2691,Z2691⟩,⟨Z3613,Z7274,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3876,(R Z7458 u47 47),(R u65 Z29 65)⟩,⟨(R u68 Z1015 68),Z4726,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2039,(R (R Z5748 u103 103) u126 126),Z2039,Z2039⟩,⟨(R Z2881 u64 64),Z6787,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z214 65),Z4238,Z7655,(R u65 Z214 65)⟩,⟨(R u121 Z1277 121),(R Z5182 u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2275 107),Z5986,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3068,Z6935,Z3068,Z3068⟩⟩,⟨⟨(R Z540 u79 79),Z4357,(R (R Z7842 u64 64) u128 128),(R Z540 u79 79)⟩,⟨(R u15 Z1570 15),(R Z5315 u90 90),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6266,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3420,(R (R Z7151 u64 64) u128 128),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z767 15),Z4632,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u68 Z1854 68),Z5490,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2715,Z6526,Z2715,Z2715⟩,⟨Z3682,Z7301,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3970,(R (R (R Z7487 u47 47) u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1129,(R (R Z5073 u86 86) u90 90),Z1129,Z1129⟩,⟨Z2072,Z5829,Z2072,Z2072⟩,⟨(R u57 Z2916 57),Z6833,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4266 u90 90),(R (R Z7687 u64 64) u128 128),(R Z328 u79 79)⟩,⟨Z1370,(R (R Z5206 u90 90) u126 126),Z1370,Z1370⟩,⟨(R (R Z2321 u47 47) u61 61),Z6054,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨(R Z3104 u128 128),Z6969,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u68 Z583 68),Z4490,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R (R Z5366 u90 90) u103 103),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨Z2602,Z6330,Z2602,Z2602⟩,⟨Z3505,Z7183,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z854 65),Z4654,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 Z1914 117),Z5507,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2741 117),Z6634,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3735,(R (R Z7352 u64 64) u128 128),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4169 u86 86),(R Z7543 u47 47),(R u4 Z155 4)⟩,⟨Z1167,(R Z5098 u86 86),Z1167,Z1167⟩,⟨(R u106 Z2180 106),Z5846,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2938 121),(R Z6875 u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4293 u90 90),(R (R Z7775 u64 64) u128 128),(R u68 Z361 68)⟩,⟨Z1392,(R Z5260 u103 103),Z1392,Z1392⟩,⟨(R u106 (R u78 Z2381 78) 106),Z6118,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨(R Z3258 u128 128),Z7023,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u78 Z683 78),Z4510,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1738 u42 42),(R Z5403 u90 90),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2658,(R (R Z6398 u64 64) u128 128),Z2658,Z2658⟩,⟨Z3570,Z7216,Z3570,Z3570⟩⟩,⟨⟨Z941,Z4679,Z941,Z941⟩,⟨Z1947,(R Z5691 u126 126),Z1947,Z1947⟩,⟨(R u53 Z2758 53),(R Z6680 u47 47),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3783,(R (R Z7391 u64 64) u128 128),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3839,(R Z7431 u47 47),(R u1 Z14 1)⟩,⟨(R u4 Z986 4),(R Z4714 u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1998 u47 47),(R Z5732 u103 103),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2822 53),Z6749,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z176 1),Z4208,(R (R Z7587 u64 64) u128 128),(R u1 Z176 1)⟩,⟨(R u96 Z1213 96),(R (R Z5170 u86 86) u126 126),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u107 (R Z2239 u105 105) 107),(R Z5869 u126 126),(R u107 (R Z2239 u105 105) 107),(R u107 (R Z2239 u105 105) 107)⟩,⟨(R u57 Z3014 57),Z6913,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4338,(R (R Z7817 u64 64) u128 128),(R u65 Z430 65)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),(R Z5301 u126 126),(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨Z2482,Z6218,Z2482,Z2482⟩,⟨Z3376,Z7078,Z3376,Z3376⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z4545 u103 103) u126 126),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u4 Z1825 4),(R Z5457 u103 103),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2698,Z6478,Z2698,Z2698⟩,⟨Z3637,(R (R Z7282 u64 64) u128 128),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3880,(R (R Z7467 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u53 Z1027 53),(R Z4731 u126 126),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2046,(R (R Z5752 u103 103) u126 126),Z2046,Z2046⟩,⟨Z2895,(R (R Z6792 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨Z228,Z4244,Z7665,Z228⟩,⟨(R Z1310 u30 30),(R Z5186 u86 86),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u106 Z2280 106),Z6010,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3076,Z6942,Z3076,Z3076⟩⟩,⟨⟨(R u4 Z554 4),(R Z4364 u126 126),(R (R Z7848 u64 64) u128 128),(R u4 Z554 4)⟩,⟨(R u96 Z1584 96),(R Z5321 u90 90),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6284 u47 47),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3465,Z7159,Z3465,Z3465⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4638,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u68 Z1862 68),Z5494,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2721 53),Z6577,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3688,Z7305,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4130 u86 86),Z7506,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1134,(R (R Z5081 u86 86) u90 90),Z1134,Z1134⟩,⟨(R Z2078 u103 103),(R Z5833 u126 126),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u57 Z2921 57),(R Z6853 u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R (R Z4270 u90 90) u103 103),(R Z7715 u47 47),(R (R Z333 u79 79) u103 103)⟩,⟨Z1375,Z5215,Z1375,Z1375⟩,⟨(R Z2344 u105 105),Z6077,(R Z2344 u105 105),(R Z2344 u105 105)⟩,⟨(R (R Z3179 u61 61) u64 64),Z6980,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z590 68),Z4496,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u1 Z1663 1),(R (R (R Z5371 u90 90) u103 103) u126 126),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2609,(R (R Z6348 u64 64) u128 128),Z2609,Z2609⟩,⟨Z3534,Z7191,Z3534,Z3534⟩⟩,⟨⟨Z885,Z4659,Z885,Z885⟩,⟨Z1926,(R Z5660 u103 103),Z1926,Z1926⟩,⟨(R u117 Z2745 117),Z6646,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3741,(R Z7367 u47 47),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4176 u86 86),Z7553,(R u68 Z160 68)⟩,⟨Z1175,(R Z5130 u86 86),Z1175,Z1175⟩,⟨(R u106 (R Z2184 u105 105) 106),(R Z5850 u126 126),(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,⟨(R u121 (R Z2945 u105 105) 121),(R (R Z6880 u64 64) u128 128),(R u121 (R Z2945 u105 105) 121),(R u121 (R Z2945 u105 105) 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4300 u90 90),(R Z7784 u47 47),(R u68 Z372 68)⟩,⟨Z1397,(R Z5265 u103 103),Z1397,Z1397⟩,⟨(R u78 Z2389 78),Z6142,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3263,(R Z7031 u47 47),Z3263,Z3263⟩⟩,⟨⟨(R u78 Z687 78),(R Z4522 u103 103),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u106 Z1749 106),(R Z5408 u90 90),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2662,Z6414,Z2662,Z2662⟩,⟨Z3577,(R Z7235 u47 47),Z3577,Z3577⟩⟩,⟨⟨Z954,Z4683,Z954,Z954⟩,⟨Z1951,Z5695,Z1951,Z1951⟩,⟨(R u53 Z2762 53),Z6694,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3789,(R Z7395 u47 47),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,Z7438,(R u65 Z21 65)⟩,⟨(R u68 Z999 68),Z4718,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2003 u47 47),(R Z5737 u103 103),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2843 117),Z6764,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z186 1),Z4226,(R (R Z7626 u64 64) u128 128),(R u1 Z186 1)⟩,⟨(R u96 Z1226 96),(R Z5174 u86 86),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R (R Z2266 u42 42) u43 43),Z5954,(R (R Z2266 u42 42) u43 43),(R (R Z2266 u42 42) u43 43)⟩,⟨(R u121 Z3029 121),Z6917,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R Z464 u42 42),Z4345,(R (R Z7829 u64 64) u128 128),(R Z464 u42 42)⟩,⟨(R (R u29 Z1473 29) u61 61),(R Z5305 u126 126),(R (R u29 Z1473 29) u61 61),(R (R u29 Z1473 29) u61 61)⟩,⟨Z2498,(R (R Z6230 u64 64) u128 128),Z2498,Z2498⟩,⟨Z3384,Z7091,Z3384,Z3384⟩⟩,⟨⟨(R u15 Z717 15),(R Z4550 u103 103),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u4 Z1833 4),(R Z5463 u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2703,(R (R Z6490 u64 64) u128 128),Z2703,Z2703⟩,⟨Z3645,(R (R Z7289 u64 64) u128 128),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3884,(R Z7476 u47 47),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1062 117),(R (R Z5062 u86 86) u103 103),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2053,Z5820,Z2053,Z2053⟩,⟨Z2904,(R Z6803 u47 47),Z2904,Z2904⟩⟩,⟨⟨(R Z254 u14 14),Z4249,(R (R Z7672 u64 64) u128 128),(R Z254 u14 14)⟩,⟨Z1341,(R (R Z5190 u86 86) u126 126),Z1341,Z1341⟩,⟨Z2287,(R (R Z6026 u64 64) u128 128),Z2287,Z2287⟩,⟨Z3092,Z6946,Z3092,Z3092⟩⟩,⟨⟨(R u4 Z561 4),Z4368,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1605 u79 79) u93 93),(R Z5326 u90 90),(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,⟨Z2576,Z6294,Z2576,Z2576⟩,⟨Z3472,(R (R Z7169 u64 64) u128 128),Z3472,Z3472⟩⟩,⟨⟨(R u96 Z804 96),(R Z4642 u126 126),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1871,Z5498,Z1871,Z1871⟩,⟨(R u53 Z2729 53),(R (R Z6597 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3692,Z7326,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4148 u86 86) u103 103),Z7516,(R u4 Z144 4)⟩,⟨Z1151,(R (R Z5085 u86 86) u90 90),Z1151,Z1151⟩,⟨Z2082,(R Z5837 u126 126),Z2082,Z2082⟩,⟨(R u57 Z2928 57),Z6861,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4283 u90 90),(R (R Z7722 u64 64) u128 128),(R u4 Z340 4)⟩,⟨Z1381,Z5219,Z1381,Z1381⟩,⟨Z2350,(R Z6090 u47 47),Z2350,Z2350⟩,⟨(R (R Z3183 u30 30) u61 61),Z6990,(R (R Z3183 u30 30) u61 61),(R (R Z3183 u30 30) u61 61)⟩⟩,⟨⟨(R u29 (R u15 Z615 15) 29),Z4501,(R u29 (R u15 Z615 15) 29),(R u29 (R u15 Z615 15) 29)⟩,⟨(R u65 Z1692 65),(R Z5394 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2623,Z6366,Z2623,Z2623⟩,⟨Z3546,Z7196,Z3546,Z3546⟩⟩,⟨⟨(R Z913 u86 86),(R Z4668 u126 126),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1935,Z5683,Z1935,Z1935⟩,⟨(R u117 Z2750 117),Z6658,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3760,Z7377,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4181 u86 86) u126 126),(R (R Z7560 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1179,(R (R Z5136 u86 86) u126 126),Z1179,Z1179⟩,⟨(R u107 Z2220 107),Z5856,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u57 Z2950 57),Z6890,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4305 u90 90) u126 126),(R (R Z7793 u64 64) u128 128),(R u68 Z379 68)⟩,⟨(R Z1415 u32 32),Z5289,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u107 Z2433 107),Z6162,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3337,Z7038,Z3337,Z3337⟩⟩,⟨⟨(R u78 Z691 78),(R Z4526 u103 103),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1761,(R Z5412 u90 90),Z1761,Z1761⟩,⟨Z2667,Z6426,Z2667,Z2667⟩,⟨Z3585,Z7257,Z3585,Z3585⟩⟩,⟨⟨Z964,(R Z4688 u126 126),Z964,Z964⟩,⟨Z1963,Z5699,Z1963,Z1963⟩,⟨(R u117 Z2785 117),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3803,Z7400,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R (R Z7443 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u68 Z1008 68),(R Z4722 u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2034,(R Z5744 u103 103),Z2034,Z2034⟩,⟨Z2872,(R (R Z6778 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z207 65),Z4230,Z7634,(R u65 Z207 65)⟩,⟨(R u57 Z1239 57),(R Z5178 u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 (R u106 Z2271 106) 107),Z5970,(R u107 (R u106 Z2271 106) 107),(R u107 (R u106 Z2271 106) 107)⟩,⟨(R u121 (R u107 Z3039 107) 121),Z6928,(R u121 (R u107 Z3039 107) 121),(R u121 (R u107 Z3039 107) 121)⟩⟩,⟨⟨Z493,Z4353,(R (R Z7836 u64 64) u128 128),Z493⟩,⟨(R u29 Z1566 29),Z5309,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2504 u128 128),Z6242,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3413,Z7124,Z3413,Z3413⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),Z4623,(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R u4 Z1838 4),Z5485,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2709,Z6509,Z2709,Z2709⟩,⟨Z3671,Z7295,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3915,(R (R Z7482 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1088,(R Z5068 u86 86),Z1088,Z1088⟩,⟨Z2067,Z5824,Z2067,Z2067⟩,⟨(R Z2909 u128 128),Z6823,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z281,(R Z4253 u90 90),(R (R Z7681 u64 64) u128 128),Z281⟩,⟨Z1364,(R (R Z5197 u90 90) u103 103),Z1364,Z1364⟩,⟨(R (R Z2316 u47 47) u61 61),Z6038,(R (R Z2316 u47 47) u61 61),(R (R Z2316 u47 47) u61 61)⟩,⟨(R Z3100 u128 128),Z6957,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u68 Z574 68),Z4485,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1637 96),(R Z5360 u90 90),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2585,Z6314,Z2585,Z2585⟩,⟨Z3495,Z7176,Z3495,Z3495⟩⟩,⟨⟨(R u65 Z840 65),Z4648,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1893,Z5503,Z1893,Z1893⟩,⟨(R u117 Z2737 117),Z6622,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3727,(R (R Z7342 u64 64) u128 128),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4163 u86 86),(R Z7536 u47 47),(R u4 Z149 4)⟩,⟨Z1160,(R (R Z5091 u86 86) u103 103),Z1160,Z1160⟩,⟨(R u106 Z2175 106),Z5842,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2932 121),(R (R Z6868 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4288 u90 90),(R (R Z7729 u64 64) u128 128),(R u4 Z347 4)⟩,⟨Z1388,Z5250,Z1388,Z1388⟩,⟨(R u106 Z2375 106),Z6102,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z7010,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4506 u126 126),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1724,(R Z5399 u90 90),Z1724,Z1724⟩,⟨Z2639,Z6377,Z2639,Z2639⟩,⟨Z3563,Z7200,Z3563,Z3563⟩⟩,⟨⟨Z917,Z4674,Z917,Z917⟩,⟨Z1943,Z5687,Z1943,Z1943⟩,⟨(R u53 Z2754 53),(R (R Z6670 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3776,Z7383,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4186 u86 86),(R (R (R Z7565 u47 47) u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1185,(R (R Z5142 u86 86) u103 103),Z1185,Z1185⟩,⟨(R u107 Z2225 107),Z5861,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u121 Z2974 121),(R (R Z6900 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4309 u90 90),(R (R Z7802 u64 64) u128 128),(R u1 Z392 1)⟩,⟨(R u96 Z1426 96),Z5293,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2465,Z6174,Z2465,Z2465⟩,⟨Z3352,Z7057,Z3352,Z3352⟩⟩,⟨⟨(R u94 (R u78 Z695 78) 94),(R Z4532 u103 103),(R u94 (R u78 Z695 78) 94),(R u94 (R u78 Z695 78) 94)⟩,⟨(R Z1787 u43 43),(R Z5416 u90 90),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2674,Z6442,Z2674,Z2674⟩,⟨Z3593,Z7263,Z3593,Z3593⟩⟩,⟨⟨Z969,Z4694,Z969,Z969⟩,⟨Z1971,(R Z5705 u126 126),Z1971,Z1971⟩,⟨(R u53 Z2808 53),Z6719,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3823,(R Z7408 u47 47),Z3823,Z3823⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31989 ok31989)
