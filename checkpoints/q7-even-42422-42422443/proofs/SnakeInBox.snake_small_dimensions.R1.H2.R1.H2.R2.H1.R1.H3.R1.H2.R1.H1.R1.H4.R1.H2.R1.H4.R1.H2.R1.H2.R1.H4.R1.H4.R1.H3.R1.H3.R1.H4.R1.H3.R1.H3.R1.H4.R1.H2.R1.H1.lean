import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s33823 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3440955) (lf 936831191234117654) (lf 548869)) (node (lf 127005875298467) (lf 17046741118) (lf 127005875298467) (lf 127005875298467)) (node (lf 5973286981) (lf 126457528238156) (lf 5973286981) (lf 5973286981)) (node (lf 136905372803273) (lf 107758783856700) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1384601) (lf 3424615) (lf 999883785980313626) (lf 1384601)) (node (lf 3288653839) (lf 1144050653854679160) (lf 3288653839) (lf 3288653839)) (node (lf 132505178579089) (lf 1117019159478976596) (lf 132505178579089) (lf 132505178579089)) (node (lf 7583965233) (lf 6051198665889813790732) (lf 7583965233) (lf 7583965233))) (node (node (lf 10403111059) (lf 918828890909671468) (lf 7674674287159932289060) (lf 10403111059)) (node (lf 105015777091735) (lf 8043600170231632674868) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711885015) (lf 1022425976594284558) (lf 16711885015) (lf 16711885015)) (node (lf 7986798679) (lf 7674521152677973508110) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214813719) (lf 1080963975187660854) (lf 8117504248913009967172) (lf 2214813719)) (node (lf 516151) (lf 9150503894947532996662) (lf 516151) (lf 516151)) (node (lf 1876069) (lf 15234203680) (lf 1876069) (lf 1876069)) (node (lf 3211529) (lf 5682272796012252938260) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597575) (lf 3227975) (lf 7674638250666331865110) (lf 1597575)) (node (lf 7046897705) (lf 136347495596037) (lf 7046897705) (lf 7046897705)) (node (lf 1663051) (lf 9150566957436944203852) (lf 1663051) (lf 1663051)) (node (lf 614443) (lf 138003608223804) (lf 614443) (lf 614443))) (node (node (lf 13624369291) (lf 3375473) (lf 990883183660941344) (lf 13624369291)) (node (lf 16174686353) (lf 8486322023603420708908) (lf 16174686353) (lf 16174686353)) (node (lf 51133264076869) (lf 8486529214475047567450) (lf 51133264076869) (lf 51133264076869)) (node (lf 958547) (lf 882782497342226444) (lf 958547) (lf 958547))) (node (node (lf 84023517546404981246148614) (lf 1116987274648551468) (lf 8560081975002093977638) (lf 84023517546404981246148614)) (node (lf 66524279136309) (lf 7896125296833490157620) (lf 66524279136309) (lf 66524279136309)) (node (lf 122610379350227) (lf 1022421578950361108) (lf 122610379350227) (lf 122610379350227)) (node (lf 8121032793) (lf 792711602964267022) (lf 8121032793) (lf 8121032793))) (node (node (lf 4228046863) (lf 1026922978682372154) (lf 4228046863) (lf 4228046863)) (node (lf 4765294659) (lf 8412697182392592056374) (lf 4765294659) (lf 4765294659)) (node (lf 9003056068993060733092) (lf 124805576097828) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211543) (lf 936830091722489876) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1613957) (lf 3473749) (lf 999881586957058070) (lf 1613957)) (node (lf 352267) (lf 1144031962157006934) (lf 352267) (lf 352267)) (node (lf 51132458639373) (lf 16107044948) (lf 51132458639373) (lf 51132458639373)) (node (lf 9224444023323630321834) (lf 1022439174357893188) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 122891) (lf 3219847) (lf 107756703416352) (lf 122891)) (node (lf 6863008549520194945170) (lf 9371864818334892130348) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 52232641372183) (lf 9372063014101892137072) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023635) (lf 7674638245168773726220) (lf 2023635) (lf 2023635))) (node (node (lf 5972893717) (lf 981883683739484212) (lf 8560172052492199690288) (lf 5972893717)) (node (lf 16711622837) (lf 1116991671688134708) (lf 16711622837) (lf 16711622837)) (node (lf 1810651) (lf 82470016352278) (lf 1810651) (lf 1810651)) (node (lf 2089211) (lf 747675607495917582) (lf 2089211) (lf 2089211))) (node (node (lf 8338730055520019054755) (lf 981896878013235276) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926090784102505085681668) (lf 9371864826031473524794) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8781695141208057757862) (lf 1022424878693253158) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3211559) (lf 8560117993903508357140) (lf 3211559) (lf 3211559)))) (node (node (node (lf 335897) (lf 3440987) (lf 84666422132762) (lf 335897)) (node (lf 90673421184014633310388236) (lf 1080989263955099748) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130306960629901) (lf 136354877866086) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906480301) (lf 1044959922616074328) (lf 15906480301) (lf 15906480301))) (node (node (lf 9731956877) (lf 3309953) (lf 972891874627551264) (lf 9731956877)) (node (lf 134702322458773) (lf 9150548925446248644652) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804653068439) (lf 1022438071088152588) (lf 135804653068439) (lf 135804653068439)) (node (lf 958517) (lf 666610812324053006) (lf 958517) (lf 958517))) (node (node (lf 14698111123) (lf 918834388602028086) (lf 8191327247407931654200) (lf 14698111123)) (node (lf 1126004372998078618) (lf 9150620987438333214772) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14832836817) (lf 1022413882771505178) (lf 14832836817) (lf 14832836817)) (node (lf 1148555360443678910) (lf 936826793187835918) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 125905692598437) (lf 14630469637) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217821732469624815622) (lf 9150548933142830039098) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807456308923179341512744) (lf 1022435874480783408) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3309873) (lf 693636810013884438) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 155659) (lf 3195197) (lf 1044917583901622294) (lf 155659)) (node (lf 1035927981128999046) (lf 117656804573268) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 7047159881) (lf 963882476215369804) (lf 7047159881) (lf 7047159881)) (node (lf 8855486620552901755048) (lf 124807857881148) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1138699) (lf 3178857) (lf 8560289133987883630618) (lf 1138699)) (node (lf 11142328850567661961230) (lf 98967589650476) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 1728595) (lf 1144050653250650196) (lf 1728595) (lf 1728595)) (node (lf 132507191877809) (lf 6124994649384040972300) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14161240211) (lf 94563637493765) (lf 855774093315112996) (lf 14161240211)) (node (lf 100617327796375) (lf 9371765743541136310324) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711885001) (lf 1022438071222370318) (lf 16711885001) (lf 16711885001)) (node (lf 16712130791) (lf 8559964868217642598414) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214780943) (lf 1144014369836744758) (lf 8560280149878373056580) (lf 2214780943)) (node (lf 12819325111) (lf 119858981978166) (lf 12819325111) (lf 12819325111)) (node (lf 107598678076773038304280612) (lf 124807857881120) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326217) (lf 675621311992741908) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335443) (lf 3375437) (lf 828744798835245078) (lf 1335443)) (node (lf 15637749927) (lf 139646903238740) (lf 15637749927) (lf 15637749927)) (node (lf 13758980235) (lf 9150611993433217990732) (lf 13758980235) (lf 13758980235)) (node (lf 2056429) (lf 1022424880303865918) (lf 2056429) (lf 2056429))) (node (node (lf 9887797105876965343236) (lf 3391859) (lf 936845484885409824) (lf 9887797105876965343236)) (node (lf 3959857203) (lf 837764094328520748) (lf 3959857203) (lf 3959857203)) (node (lf 102762974726248130400632900) (lf 9150621008329054142554) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 974899) (lf 999876089398689804) (lf 974899) (lf 974899))) (node (node (lf 819738705199775878) (lf 819754097153851444) (lf 882796790993616934) (lf 819738705199775878)) (node (lf 11511308765289616048152) (lf 12080283700) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9224371956933029675210) (lf 1022431474555158548) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 113643491687329514818043960) (lf 882783596853854222) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10551960982613441822734) (lf 1080966174210916410) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 14161584323) (lf 8486529194683838267446) (lf 14161584323) (lf 14161584323)) (node (lf 65427989127239) (lf 1130511269615927332) (lf 65427989127239) (lf 65427989127239)) (node (lf 3244321) (lf 1044916484389994516) (lf 3244321) (lf 3244321)))) (node (node (node (lf 581639) (lf 3424599) (lf 8117423158830949711894) (lf 581639)) (node (lf 11611234443) (lf 1035947770123173978) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939107644646129676) (lf 126458199326806) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584194637) (lf 1022438074980466758) (lf 7584194637) (lf 7584194637))) (node (node (lf 9597698182) (lf 3441021) (lf 127550328635424) (lf 9597698182)) (node (lf 31339638464533) (lf 125355869110316) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110882003) (lf 124803965255692) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056371) (lf 7674674273965792755724) (lf 2056371) (lf 2056371))) (node (node (lf 10268893333) (lf 1035926879402246196) (lf 8560289146082511536176) (lf 10268893333)) (node (lf 16711622809) (lf 8855401024664405458996) (lf 16711622809) (lf 16711622809)) (node (lf 69825364451415) (lf 1022425977131155478) (lf 69825364451415) (lf 69825364451415)) (node (lf 958525) (lf 7010555459613533536270) (lf 958525) (lf 958525))) (node (node (lf 55528894308389) (lf 1035940073541779532) (lf 55528894308389) (lf 55528894308389)) (node (lf 125907571876035) (lf 125356808634426) (lf 125907571876035) (lf 125907571876035)) (node (lf 62129454243941) (lf 1022435873809694758) (lf 62129454243941) (lf 62129454243941)) (node (lf 3375405) (lf 990873288056471572) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1106053) (lf 3195229) (lf 972862187813208090) (lf 1106053)) (node (lf 97318390292645) (lf 1144039658604183652) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132620) (lf 139654620758136) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 925807) (lf 1130531064717836382) (lf 925807) (lf 925807))) (node (node (lf 14026940557) (lf 112159112134663) (lf 990910671452045344) (lf 14026940557)) (node (lf 9002839869819446395028) (lf 8855419034664868462636) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571222) (lf 1130485979371716622) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712114405) (lf 7010429358823966933006) (lf 16712114405) (lf 16712114405))) (node (node (lf 120409073868939) (lf 100061195714565) (lf 999903577189630012) (lf 120409073868939)) (node (lf 33539064504365) (lf 9372062981116543303732) (lf 33539064504365) (lf 33539064504365)) (node (lf 14899970256) (lf 1022421579353014298) (lf 14899970256) (lf 14899970256)) (node (lf 1040505) (lf 1044913185855340558) (lf 1040505) (lf 1040505))) (node (node (lf 8412490009117514285188) (lf 15301910628) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127008023044291) (lf 9150566947541339553850) (lf 127008023044291) (lf 127008023044291)) (node (lf 132506789404901) (lf 1044959919931719728) (lf 132506789404901) (lf 132506789404901)) (node (lf 3522869) (lf 7674539171474529533974) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359043) (lf 8191093041535610290198) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 125351037140997) (lf 3288670247) (lf 3288670247)) (node (lf 15638012103) (lf 1080976068271833164) (lf 15638012103) (lf 15638012103)) (node (lf 893027) (lf 118753900298300) (lf 893027) (lf 893027))) (node (node (lf 9597722763) (lf 3309929) (lf 90163980304416) (lf 9597722763)) (node (lf 7583703085) (lf 8855247897879028072492) (lf 7583703085) (lf 7583703085)) (node (lf 6107586627) (lf 8486529212276024311894) (lf 6107586627) (lf 6107586627)) (node (lf 132506789224625) (lf 7674521151578461880332) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10182981044251920580612) (lf 981879285692973100) (lf 1044925280483246116) (lf 10182981044251920580612)) (node (lf 135801968320663) (lf 7896044232040197341236) (lf 135801968320663) (lf 135801968320663)) (node (lf 52233044189267) (lf 124804502126612) (lf 52233044189267) (lf 52233044189267)) (node (lf 17114783959) (lf 693632411967373326) (lf 17114783959) (lf 17114783959))) (node (node (lf 6375612431) (lf 12483338298) (lf 8560262142076933308496) (lf 6375612431)) (node (lf 139650796044470) (lf 139650191573046) (lf 139650796044470) (lf 139650796044470)) (node (lf 134705812644037) (lf 122052435230752) (lf 134705812644037) (lf 134705812644037)) (node (lf 3260685) (lf 8117243013746342936596) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1089541) (lf 3178833) (lf 8191183113528157863958) (lf 1089541)) (node (lf 12416589993) (lf 1026938369496236037) (lf 12416589993) (lf 12416589993)) (node (lf 1679437) (lf 9371981929517390020684) (lf 1679437) (lf 1679437)) (node (lf 2056431) (lf 990896378270679102) (lf 2056431) (lf 2056431))) (node (node (lf 11610988683) (lf 3539315) (lf 101159096746016) (lf 11610988683)) (node (lf 12550840499) (lf 8855274919476792344620) (lf 12550840499) (lf 12550840499)) (node (lf 102762974726246480931749908) (lf 9372063002007264231514) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13651122103079349665842) (lf 7010501415318493364236) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 963870385950048390) (lf 918833288956182580) (lf 7969849215037097885734) (lf 963870385950048390)) (node (lf 136901614297269) (lf 131953475846196) (lf 136901614297269) (lf 136901614297269)) (node (lf 9224371956382669815962) (lf 1044959918052671508) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905641238713) (lf 999877188910317582) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3422855203) (lf 1144016568994218042) (lf 3422855203) (lf 3422855203)) (node (lf 8338874188302428700867) (lf 9371981917422762115126) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563297027211302) (lf 1044959919126413348) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3359011) (lf 7010501419716539875348) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1630343) (lf 3178841) (lf 8560226081394077073430) (lf 1630343)) (node (lf 1417261) (lf 1117012563415990362) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 126458467762266) (lf 112713566560397) (lf 112713566560397)) (node (lf 893005) (lf 1022435876628267088) (lf 893005) (lf 893005))) (node (node (lf 3288473615) (lf 3359103) (lf 1044939574134423584) (lf 3288473615)) (node (lf 93091568007182266614972436) (lf 139649520484396) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 135804653084887) (lf 1022418279878557708) (lf 135804653084887) (lf 135804653084887)) (node (lf 9224480056518695862450) (lf 8560172032700990390284) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14563877013) (lf 1116991672695062580) (lf 1044936275599523896) (lf 14563877013)) (node (lf 11584834534455804051498) (lf 8855419039062914973748) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 14967070935) (lf 1022438071759241238) (lf 14967070935) (lf 14967070935)) (node (lf 1711431637323710524) (lf 8560081961807954444302) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 88255274414891845003001860) (lf 1144026464464650316) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412634141899923931268) (lf 139650460008506) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454243881) (lf 1044959919260631078) (lf 62129454243881) (lf 62129454243881)) (node (lf 3522861) (lf 8560172037099036901396) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1646727) (lf 3375461) (lf 6789149501329412243482) (lf 1646727)) (node (lf 130304007577765) (lf 1117019160485757030) (lf 130304007577765) (lf 130304007577765)) (node (lf 62127843418185) (lf 1080983764853276756) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194343) (lf 6789041407241773760524) (lf 16175194343) (lf 16175194343))) (node (node (lf 1543675923) (lf 810742499852582956) (lf 1044957166320730144) (lf 1543675923)) (node (lf 31339772698647) (lf 9150620983040286703660) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 1022407284896333838) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 675618011578810382) (lf 2023543) (lf 2023543))) (node (node (lf 14832328845) (lf 963870384875814966) (lf 999913472794427452) (lf 14832328845)) (node (lf 1423171021246464044) (lf 7896044233139708969014) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 827491) (lf 1022439171539320858) (lf 827491) (lf 827491)) (node (lf 3162371) (lf 7305793436785970806798) (lf 3162371) (lf 3162371))) (node (node (lf 1368103) (lf 15436144742) (lf 1368103) (lf 1368103)) (node (lf 1035945575462789254) (lf 9371972912422530613306) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 132506789404841) (lf 1022424879901212728) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522871) (lf 8559982887014198624278) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1597573) (lf 3260741) (lf 7231871356900223533078) (lf 1597573)) (node (lf 3825541157) (lf 126452897726548) (lf 3825541157) (lf 3825541157)) (node (lf 14564335817) (lf 8855401037858544992332) (lf 14564335817) (lf 14564335817)) (node (lf 909387) (lf 124809334456380) (lf 909387) (lf 909387))) (node (node (lf 10403045515) (lf 3457387) (lf 91263491948576) (lf 10403045515)) (node (lf 11879686289) (lf 7527091331768779194412) (lf 11879686289) (lf 11879686289)) (node (lf 14430134419) (lf 9150621006130030886998) (lf 14430134419) (lf 14430134419)) (node (lf 1085498367919390896) (lf 8559964867118130970636) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 810731505810817156) (lf 1035922481221517356) (lf 8117504231320823922724) (lf 810731505810817156)) (node (lf 9076626847213796245654) (lf 9150422829054728552500) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765570287955625000986) (lf 1022418280415428628) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 16577650871) (lf 7969687072256372719630) (lf 16577650871) (lf 16577650871))) (node (node (lf 6375563287) (lf 963872580610506757) (lf 8560289168072744091736) (lf 6375563287)) (node (lf 1556656) (lf 1144014369366638646) (lf 1556656) (lf 1556656)) (node (lf 134705543946405) (lf 1022408385884373028) (lf 134705543946405) (lf 134705543946405)) (node (lf 3277077) (lf 747678904554356756) (lf 3277077) (lf 3277077)))) (node (node (node (lf 565253) (lf 3342673) (lf 891795194289553430) (lf 565253)) (node (lf 368683) (lf 1035945571099918422) (lf 368683) (lf 368683)) (node (lf 51132458688525) (lf 14362001492) (lf 51132458688525) (lf 51132458688525)) (node (lf 1859755) (lf 1022425980218163268) (lf 1859755) (lf 1859755))) (node (node (lf 13758505101) (lf 3424633) (lf 990893079265738784) (lf 13758505101)) (node (lf 12282388643) (lf 7896125292435443646508) (lf 12282388643) (lf 12282388643)) (node (lf 52232775721031) (lf 9372063007504822370404) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007251) (lf 7010510422517748121612) (lf 2007251) (lf 2007251))) (node (node (lf 3825410071) (lf 98961684070405) (lf 8560280133385698639910) (lf 3825410071)) (node (lf 136901614297257) (lf 981883680853753908) (lf 136901614297257) (lf 136901614297257)) (node (lf 6241869901) (lf 1022408384944848918) (lf 6241869901) (lf 6241869901)) (node (lf 1121531563521933496) (lf 7010501416418004992014) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12013838499) (lf 112159112200268) (lf 12013838499) (lf 12013838499)) (node (lf 46734412161093) (lf 918836584202731578) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108608413863) (lf 124805710315558) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227941) (lf 7010510426915794632724) (lf 3227941) (lf 3227941)))) (node (node (node (lf 598021) (lf 3293529) (lf 8560280124589605617686) (lf 598021)) (node (lf 33538393350157) (lf 1035953267681312868) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912724033677) (lf 126459138850916) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175177933) (lf 1130531063778312272) (lf 16175177933) (lf 16175177933))) (node (node (lf 5435957261) (lf 3473791) (lf 990899676335603744) (lf 5435957261)) (node (lf 99517816152213) (lf 1116987273641623596) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415255) (lf 1022424876948422668) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121131093) (lf 8560262104693537964044) (lf 8121131093) (lf 8121131093))) (node (node (lf 6107389979) (lf 1144013270459334708) (lf 8117450199120411656248) (lf 6107389979)) (node (lf 11584834533905444192282) (lf 8855464075059188760628) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 139652943790294) (lf 124804904779802) (lf 139652943790294) (lf 139652943790294)) (node (lf 140204310388959) (lf 8191183109130111352846) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 99517413499043) (lf 1106004) (lf 99517413499043) (lf 99517413499043)) (node (lf 1630279) (lf 1080966172667183162) (lf 1630279) (lf 1630279)) (node (lf 66527500738633) (lf 1022424879364341808) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457327) (lf 693636808134836246) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1646725) (lf 3506533) (lf 8560081968405024210970) (lf 1646725)) (node (lf 8707655931444491223180) (lf 1144046255673950320) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396716465226405969936) (lf 1080989262411497556) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1974385) (lf 7674485122781442850828) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 819749699241558060) (lf 8560036937906308562980) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 6863008549512073887796) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103972048106303450790821912) (lf 78071969841166) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8121147447) (lf 675618013457858574) (lf 8121147447) (lf 8121147447))) (node (node (lf 14765211796) (lf 1026920779659116598) (lf 8117504245614475083838) (lf 14765211796)) (node (lf 69823216705591) (lf 9371783759039157452854) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876195) (lf 124805710135328) (lf 1876195) (lf 1876195)) (node (lf 3514795) (lf 8560226076996030562318) (lf 3514795) (lf 3514795))) (node (node (lf 6912663591) (lf 16643981317) (lf 6912663591) (lf 6912663591)) (node (lf 5436416071) (lf 9372062984415078187066) (lf 5436416071) (lf 5436416071)) (node (lf 132506789388489) (lf 1044959920468590648) (lf 132506789388489) (lf 132506789388489)) (node (lf 3309881) (lf 82467398877206) (lf 3309881) (lf 3309881)))))) (node (node (node (node (node (lf 90119) (lf 3473723) (lf 972859988789952534) (lf 90119)) (node (lf 819747502366670982) (lf 17046683655) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 7047028805) (lf 131955086458956) (lf 7047028805) (lf 7047028805)) (node (lf 136905372803241) (lf 124807723647036) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1646745) (lf 3457383) (lf 8191210137324945391642) (lf 1646745)) (node (lf 4228177935) (lf 6715425585324827770924) (lf 4228177935) (lf 4228177935)) (node (lf 16174948553) (lf 1144040757645852756) (lf 16174948553) (lf 16174948553)) (node (lf 111225344864161882050265136) (lf 7231790286609372577804) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 12013723795) (lf 11543085061) (lf 7969822192339821985828) (lf 12013723795)) (node (lf 101717107859607) (lf 8412535051706494795828) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564384921) (lf 1130512367651176462) (lf 14564384921) (lf 14564384921)) (node (lf 7986798647) (lf 7969669057857863204878) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214813711) (lf 1116992772072472630) (lf 8560226106682844512324) (lf 2214813711)) (node (lf 8523341879) (lf 9371864823832450269238) (lf 8523341879) (lf 8523341879)) (node (lf 59930430971941) (lf 124807320944672) (lf 59930430971941) (lf 59930430971941)) (node (lf 3227913) (lf 675621310113693716) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1204363) (lf 3260743) (lf 8117360108436166410262) (lf 1204363)) (node (lf 11342766245) (lf 136348368306260) (lf 11342766245) (lf 11342766245)) (node (lf 6107537483) (lf 9371927886321861476428) (lf 6107537483) (lf 6107537483)) (node (lf 13355938164704931299370) (lf 127550328954940) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 7453250302387237781643) (lf 3457393) (lf 999890383049900064) (lf 7453250302387237781643)) (node (lf 1080961228892078224) (lf 9150404810258172526636) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 51133264076821) (lf 8855464095949909688410) (lf 51133264076821) (lf 51133264076821)) (node (lf 958515) (lf 891789696731185164) (lf 958515) (lf 958515))) (node (node (lf 118207768879251) (lf 1144008871808172037) (lf 7010591501604692099110) (lf 118207768879251)) (node (lf 11511025036863824265240) (lf 8855355988668131672116) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122610379350171) (lf 1022424877485293588) (lf 122610379350171) (lf 122610379350171)) (node (lf 8121032761) (lf 828740400520101902) (lf 8121032761) (lf 8121032761))) (node (node (lf 6375530511) (lf 1035930177802911802) (lf 6375530511) (lf 6375530511)) (node (lf 97322144410151951708749891) (lf 8486484158687564480566) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9003074083391570215076) (lf 137999715631140) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522847) (lf 972858889278324756) (lf 3522847) (lf 3522847)))) (node (node (node (lf 122887) (lf 3490133) (lf 1044917583901851670) (lf 122887)) (node (lf 3959775243) (lf 1026940568519524357) (lf 3959775243) (lf 3959775243)) (node (lf 100344827939109294114947140) (lf 16643981396) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 1044959921273897028) (lf 1941613) (lf 1941613))) (node (node (lf 79174434898054) (lf 3375485) (lf 114354578489376) (lf 79174434898054)) (node (lf 1482805) (lf 11543412780) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151174) (lf 16845135932) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023603) (lf 8560081960708442816524) (lf 2023603) (lf 2023603))) (node (node (lf 3825475609) (lf 1026919680013271092) (lf 8117504237917893689392) (lf 3825475609)) (node (lf 136901614280873) (lf 1144013269855010868) (lf 136901614280873) (lf 136901614280873)) (node (lf 14832853197) (lf 124804636573718) (lf 14832853197) (lf 14832853197)) (node (lf 2056411) (lf 7010510423617259749390) (lf 2056411) (lf 2056411))) (node (node (lf 1351717) (lf 1026932874152804428) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 12482936890) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076843046387410583718) (lf 1022425978204897318) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227943) (lf 882786895388966932) (lf 3227943) (lf 3227943)))) (node (node (node (lf 598041) (lf 3473755) (lf 855768595756744730) (lf 598041)) (node (lf 90673421238059478307651596) (lf 1117018060839911524) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898132676) (lf 139653412798566) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080994217999302828) (lf 1022439175968505948) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 11879456911) (lf 3342721) (lf 990906273405468704) (lf 11879456911)) (node (lf 828761849185206420) (lf 9371909854331165917228) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 135804116066455) (lf 1022439170599796748) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852564565) (lf 6051198666989325418510) (lf 7852564565) (lf 7852564565))) (node (node (lf 12550627467) (lf 12214255621) (lf 8560280143281303289912) (lf 12550627467)) (node (lf 1126004372998013082) (lf 9371981916323250487348) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 122060556402896) (lf 1130504671874973722) (lf 122060556402896) (lf 122060556402896)) (node (lf 1148555360443547838) (lf 972855590743670798) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 125906229469349) (lf 14630821978) (lf 125906229469349) (lf 125906229469349)) (node (lf 12027736550504451858438) (lf 9371909862027747311674) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 108807751456828358694338600) (lf 1022438073504071728) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3375413) (lf 7010456384819777716246) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548875) (lf 3244349) (lf 6125057705276382412822) (lf 548875)) (node (lf 1035927981061849222) (lf 119852807913477) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13490512069) (lf 981896874993287244) (lf 13490512069) (lf 13490512069)) (node (lf 9150634525732254580904) (lf 138001997414460) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1006739467) (lf 3211625) (lf 747687700647411744) (lf 1006739467)) (node (lf 11142328850567259275278) (lf 810742496564248620) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 5839167571) (lf 8855419057754612645974) (lf 5839167571) (lf 5839167571)) (node (lf 132507057856721) (lf 6789077436038792790028) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7748434236364146507923) (lf 94566926155820) (lf 882795691481989156) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 7527109350565335220276) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711884953) (lf 1130525561790906382) (lf 16711884953) (lf 16711884953)) (node (lf 16712130775) (lf 693632410088325134) (lf 16712130775) (lf 16712130775))) (node (node (lf 4228128791) (lf 1144014369970962486) (lf 8117504250012521594950) (lf 4228128791)) (node (lf 17114325179) (lf 125356540198966) (lf 17114325179) (lf 17114325179)) (node (lf 107598678076771388835266596) (lf 124808529051680) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178765) (lf 7010438369321756573716) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597587) (lf 3440973) (lf 7010591492808599076886) (lf 1597587)) (node (lf 11879653541) (lf 139646433132551) (lf 11879653541) (lf 11879653541)) (node (lf 14698504387) (lf 9371972922318135263308) (lf 14698504387) (lf 14698504387)) (node (lf 1941707) (lf 1130512370872401982) (lf 1941707) (lf 1941707))) (node (node (lf 81000834017446539126980612) (lf 3424627) (lf 990888681219162144) (lf 81000834017446539126980612)) (node (lf 3959873587) (lf 7896044227642150830124) (lf 3959873587) (lf 3959873587)) (node (lf 102762089264516544363790356) (lf 9371981937213971415130) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 811091) (lf 1044912086343483404) (lf 811091) (lf 811091))) (node (node (lf 963853893275631750) (lf 819754097288069172) (lf 1044926379994873894) (lf 963853893275631750)) (node (lf 12416639157) (lf 117659824472116) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956933029675162) (lf 1022435872601735188) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905775456473) (lf 936826793187606542) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 158331889188880) (lf 1116994971095728186) (lf 158331889188880) (lf 158331889188880)) (node (lf 13624729795) (lf 8855464076158700388406) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 1022431475628900388) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277089) (lf 6125057704176870785044) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1171591) (lf 3473751) (lf 8191210135125922136086) (lf 1171591)) (node (lf 12550758563) (lf 1080983766262743130) (lf 12550758563) (lf 12550758563)) (node (lf 100344827939109294114897932) (lf 131955757547606) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 893029) (lf 1130524466037358662) (lf 893029) (lf 893029))) (node (node (lf 1187857) (lf 3473789) (lf 936853181466918944) (lf 1187857)) (node (lf 33538661720085) (lf 126455380754476) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441748167) (lf 1022407284762116108) (lf 119311441748167) (lf 119311441748167)) (node (lf 1859795) (lf 7969822179145682452492) (lf 1859795) (lf 1859795))) (node (node (lf 12416393367) (lf 1080962875541815348) (lf 936849882932019256) (lf 12416393367)) (node (lf 9150418326558640242840) (lf 9150548929844295155764) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 6376087639) (lf 1022431474689376278) (lf 6376087639) (lf 6376087639)) (node (lf 893021) (lf 7674638246268285353998) (lf 893021) (lf 893021))) (node (node (lf 55528894341157) (lf 1080976069815566412) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840311491) (lf 126456320278586) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500755045) (lf 1022438072832983078) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391789) (lf 1044916484390223892) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1187975) (lf 3342685) (lf 990876586591125530) (lf 1187975)) (node (lf 97318390292621) (lf 1144039658738401380) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854107422429315212) (lf 1080981565829988436) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735143) (lf 5534662810227242549260) (lf 8523735143) (lf 8523735143))) (node (node (lf 14027202705) (lf 1105925) (lf 999917870841004064) (lf 14027202705)) (node (lf 1098977826827436180) (lf 9150566939844758159404) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076770979996205891734) (lf 1022401787338113038) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712114357) (lf 7674512145478718750734) (lf 16712114357) (lf 16712114357))) (node (node (lf 981886983751221386) (lf 100064484294710) (lf 972885277557686332) (lf 981886983751221386)) (node (lf 4094124085) (lf 7527109351664846848054) (lf 4094124085) (lf 4094124085)) (node (lf 14899937488) (lf 1130507970409906202) (lf 14899937488) (lf 14899937488)) (node (lf 1040497) (lf 7674701296663068655630) (lf 1040497) (lf 1040497))) (node (node (lf 8412526037914533249156) (lf 15301927012) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 963880284776317062) (lf 9371927876426256826426) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 136904835916005) (lf 101161714024504) (lf 136904835916005) (lf 136904835916005)) (node (lf 3408183) (lf 7969687076654419230742) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 6789149499130388987926) (lf 1138821)) (node (lf 3825541159) (lf 125353251864660) (lf 3825541159) (lf 3825541159)) (node (lf 14027399365) (lf 1117004865827668044) (lf 14027399365) (lf 14027399365)) (node (lf 893003) (lf 124809065988156) (lf 893003) (lf 893003))) (node (node (lf 10403029131) (lf 3342697) (lf 999889283538255904) (lf 10403029131)) (node (lf 11216124826914660876304) (lf 9150395803058917769260) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 6107586579) (lf 9150611998930776129622) (lf 6107586579) (lf 6107586579)) (node (lf 1085498367919587536) (lf 7969669056758351577100) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10182981059645284720644) (lf 981879285827190828) (lf 7231979450987862016036) (lf 10182981059645284720644)) (node (lf 7010591510958326464662) (lf 8043618184630142189620) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52233044189211) (lf 1022407285298987028) (lf 52233044189211) (lf 52233044189211)) (node (lf 17114783927) (lf 7010456380421731205134) (lf 17114783927) (lf 17114783927))) (node (node (lf 6375858209) (lf 12483354682) (lf 8560280156475442823248) (lf 6375858209)) (node (lf 12819308721) (lf 963870381587464246) (lf 12819308721) (lf 12819308721)) (node (lf 134705812644005) (lf 124809468690464) (lf 134705812644005) (lf 134705812644005)) (node (lf 3326221) (lf 8191029990041315360788) (lf 3326221) (lf 3326221)))) (node (node (node (lf 106501) (lf 3211601) (lf 8560117995003019984918) (lf 106501)) (node (lf 15637815465) (lf 1026938371710943318) (lf 15637815465) (lf 15637815465)) (node (lf 44535388921925) (lf 9150666036628746534988) (lf 44535388921925) (lf 44535388921925)) (node (lf 1958091) (lf 1130525565012131902) (lf 1958091) (lf 1958091))) (node (node (lf 13758472331) (lf 3252619) (lf 855785088431357984) (lf 13758472331)) (node (lf 12148170915) (lf 9150422824656682041388) (lf 12148170915) (lf 12148170915)) (node (lf 102762974726248130400518164) (lf 9150621013826612281444) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023669) (lf 7231862344203410636812) (lf 2023669) (lf 2023669))) (node (node (lf 1253401) (lf 12080021509) (lf 8117423167627042734118) (lf 1253401)) (node (lf 12416639145) (lf 136351522422836) (lf 12416639145) (lf 12416639145)) (node (lf 1810525) (lf 1022401787874983958) (lf 1810525) (lf 1810525)) (node (lf 136905641107641) (lf 1044913185855111182) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 87650737709102135901454371) (lf 13690830853) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1613893) (lf 9372026953419035902006) (lf 1613893) (lf 1613893)) (node (lf 131407277777095) (lf 1022413883576811558) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457315) (lf 7231862348601457147924) (lf 3457315) (lf 3457315)))) (node (node (node (lf 139269) (lf 3211609) (lf 8117540252421261557782) (lf 139269)) (node (lf 24741897609229) (lf 1144034161046044762) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793849485) (lf 131956025983066) (lf 121509793849485) (lf 121509793849485)) (node (lf 892973) (lf 1022438075651555408) (lf 892973) (lf 892973))) (node (node (lf 5435957263) (lf 3383707) (lf 891820483057057824) (lf 5435957263)) (node (lf 93091568025196665124454420) (lf 963864884029325356) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610110881943) (lf 76972458213388) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007157) (lf 7969885229540465754124) (lf 2007157) (lf 2007157))) (node (node (lf 14564139161) (lf 1144013269854748677) (lf 7305793459875714990136) (lf 14564139161)) (node (lf 11584834534455804051482) (lf 9150566944242804670516) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 17114587355) (lf 999881587292880918) (lf 17114587355) (lf 17114587355)) (node (lf 2089087) (lf 828740400788733966) (lf 2089087) (lf 2089087))) (node (node (lf 88255274414894044227608580) (lf 1144026464598868044) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1026930679425286276) (lf 963872580610719802) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642341) (lf 96763667513392) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359023) (lf 8117540251321749930004) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1187973) (lf 3391845) (lf 8191102050933888303130) (lf 1187973)) (node (lf 130304007577741) (lf 1144040758115811430) (lf 130304007577741) (lf 130304007577741)) (node (lf 62127843418129) (lf 1117012562409111636) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114734831) (lf 639588116927201292) (lf 17114734831) (lf 17114734831))) (node (node (lf 1812111379) (lf 810742494416699399) (lf 747687702123823140) (lf 1812111379)) (node (lf 34638307581975) (lf 9371981911925203976236) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882133) (lf 1022408384407977998) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523817079) (lf 6124994650483552600078) (lf 8523817079) (lf 8523817079))) (node (node (lf 14832279693) (lf 981884783385329718) (lf 1044949469739221052) (lf 14832279693)) (node (lf 1564735) (lf 8043618185729653817398) (lf 1564735) (lf 1564735)) (node (lf 843875) (lf 1130525562596212762) (lf 843875) (lf 843875)) (node (lf 3195139) (lf 8560181040999756775438) (lf 3195139) (lf 3195139))) (node (node (lf 3691323431) (lf 16107044869) (lf 3691323431) (lf 3691323431)) (node (lf 1035945575395639430) (lf 8855473085556978401338) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136904835915977) (lf 1022431476971077688) (lf 136904835915977) (lf 136904835915977)) (node (lf 3211577) (lf 747680004065984534) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1138823) (lf 3293509) (lf 7674593214670058078230) (lf 1138823)) (node (lf 7046766629) (lf 131948912214021) (lf 7046766629) (lf 7046766629)) (node (lf 15638077641) (lf 9371909871923351961676) (lf 15638077641) (lf 15638077641)) (node (lf 909355) (lf 138003473989692) (lf 909355) (lf 909355))) (node (node (lf 11476787339) (lf 3506539) (lf 855775192826560544) (lf 11476787339)) (node (lf 16174686381) (lf 100067101294636) (lf 16174686381) (lf 16174686381)) (node (lf 14698569923) (lf 9150666042126304673878) (lf 14698569923) (lf 14698569923)) (node (lf 1085498367650955440) (lf 747674506507845644) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1237015) (lf 1035922481355735084) (lf 8117540260117842952228) (lf 1237015)) (node (lf 9076653869361651826838) (lf 9371783757939645825076) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765570287955624935450) (lf 81370504724500) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 9372063017957162926262) (lf 8117261024846317568014) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 4228079631) (lf 963872583899070522) (lf 4228079631) (lf 4228079631)) (node (lf 12752191664) (lf 8486466144289054965814) (lf 12752191664) (lf 12752191664)) (node (lf 9003074085041039229124) (lf 1022413883442593828) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3293461) (lf 828743699054985236) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1155205) (lf 3375445) (lf 936831191234347030) (lf 1155205)) (node (lf 3959791659) (lf 1080981567373705302) (lf 3959791659) (lf 3959791659)) (node (lf 51132727140421) (lf 14630469716) (lf 51132727140421) (lf 51132727140421)) (node (lf 2056395) (lf 1022431477776384068) (lf 2056395) (lf 2056395))) (node (node (lf 13758734477) (lf 3449251) (lf 999900278654697504) (lf 13758734477)) (node (lf 12282388627) (lf 8043699245025388494892) (lf 12282388627) (lf 12282388627)) (node (lf 52232775720983) (lf 9150666050922397696102) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007219) (lf 7231871351402665394188) (lf 2007219) (lf 2007219))) (node (node (lf 5972893719) (lf 98964972666932) (lf 8560118009296671146032) (lf 5972893719)) (node (lf 136901614297241) (lf 1026919677798547508) (lf 136901614297241) (lf 136901614297241)) (node (lf 6241820749) (lf 1130494776001740822) (lf 6241820749) (lf 6241820749)) (node (lf 1121531563521802424) (lf 8191093037137563779086) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 11476983971) (lf 112159246417996) (lf 11476983971) (lf 11476983971)) (node (lf 55530505183301) (lf 8043699252721969889338) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143297191) (lf 137999849848870) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260709) (lf 7231871355800711905300) (lf 3260709) (lf 3260709)))) (node (node (node (lf 204817) (lf 3342681) (lf 8560289131788860375062) (lf 204817)) (node (lf 33538124849165) (lf 1080989262411497477) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306155323533) (lf 136354743648356) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177901) (lf 1022438076188426328) (lf 16175177901) (lf 16175177901))) (node (node (lf 3288604689) (lf 3506559) (lf 1044942872669356064) (lf 3288604689)) (node (lf 101716973625493) (lf 1144008871808499756) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976631447) (lf 1130511268005314572) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121131061) (lf 8560280119092047478796) (lf 8121131061) (lf 8121131061))) (node (node (lf 50031738707987) (lf 837769595174993974) (lf 7674737348549831868472) (lf 50031738707987)) (node (lf 105015911276699) (lf 9150611980239078457396) (lf 105015911276699) (lf 105015911276699)) (node (lf 14967087321) (lf 137999044313114) (lf 14967087321) (lf 14967087321)) (node (lf 140204310257855) (lf 8560117990604973473806) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 125905692565667) (lf 14362001413) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630687883331) (lf 1116994970223018042) (lf 56630687883331) (lf 56630687883331)) (node (lf 66527500738601) (lf 1130512369932877872) (lf 66527500738601) (lf 66527500738601)) (node (lf 3522863) (lf 6125012669280108625942) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1253521) (lf 3539301) (lf 828746997858500634) (lf 1253521)) (node (lf 1062946280693907596) (lf 1144046255204073479) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027432137) (lf 1117018059967332436) (lf 14027432137) (lf 14027432137)) (node (lf 7584161873) (lf 7969633027961332547596) (lf 7584161873) (lf 7584161873))) (node (node (lf 10403094675) (lf 837764097616855084) (lf 6789194542823244169252) (lf 10403094675)) (node (lf 93696104730988573316399126) (lf 7527091336166825705524) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12691900403601495359512) (lf 137998239236110) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8523800679) (lf 7010438366023221690382) (lf 8523800679) (lf 8523800679))) (node (node (lf 14765211788) (lf 1035927978779656246) (lf 8560226103384309628990) (lf 14765211788)) (node (lf 516155) (lf 112162400469046) (lf 516155) (lf 516155)) (node (lf 1892579) (lf 124806381305888) (lf 1892579) (lf 1892579)) (node (lf 3547567) (lf 8191327224318187470862) (lf 3547567) (lf 3547567))) (node (node (lf 88859811120682653817520134) (lf 16644087928) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973286983) (lf 13690896460) (lf 5973286983) (lf 5973286983)) (node (lf 132506789388457) (lf 104460248924220) (lf 132506789388457) (lf 132506789388457)) (node (lf 3326265) (lf 855766396733489174) (lf 3326265) (lf 3326265)))))) (node (node (node (node (node (lf 155655) (lf 3506491) (lf 990874387567869974) (lf 155655)) (node (lf 1035920284480454790) (lf 17046757502) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5973352521) (lf 136353133035596) (lf 5973352521) (lf 5973352521)) (node (lf 9150666052579048063176) (lf 138001863180348) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1646761) (lf 3506535) (lf 8191246166121964421146) (lf 1646761)) (node (lf 7449600039) (lf 6862999537914772619308) (lf 7449600039) (lf 7449600039)) (node (lf 16174948497) (lf 1117024657037197396) (lf 16174948497) (lf 16174948497)) (node (lf 132507192074449) (lf 7674512144379207122956) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14161207443) (lf 11543814188) (lf 8117396144929766834212) (lf 14161207443)) (node (lf 135802102669463) (lf 8855256909476329340980) (lf 135802102669463) (lf 135802102669463)) (node (lf 136903762043081) (lf 1022431474152505358) (lf 136903762043081) (lf 136903762043081)) (node (lf 7986667575) (lf 8117243010447808053262) (lf 7986667575) (lf 7986667575))) (node (node (lf 4228128795) (lf 1116992772206690358) (lf 8117540277710028996676) (lf 4228128795)) (node (lf 8523341879) (lf 12214501430) (lf 8523341879) (lf 8523341879)) (node (lf 57731139018789) (lf 138001460477984) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260681) (lf 6124994653782087483412) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335435) (lf 3293511) (lf 8191147084731138834454) (lf 1335435)) (node (lf 11879653543) (lf 136348502523988) (lf 11879653543) (lf 11879653543)) (node (lf 13758980291) (lf 8486529206778466173004) (lf 13758980291) (lf 13758980291)) (node (lf 1958125) (lf 127558583386172) (lf 1958125) (lf 1958125))) (node (node (lf 1155085) (lf 3482023) (lf 1044926379994693664) (lf 1155085)) (node (lf 1466419) (lf 9371765739143089799212) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 9150612001129799385178) (lf 48933972254741) (lf 48933972254741)) (node (lf 974947) (lf 936825693675978764) (lf 974947) (lf 974947))) (node (node (lf 118209782161559) (lf 1144008872278605868) (lf 8560118003799113007142) (lf 118209782161559)) (node (lf 94300641405253634983526424) (lf 9150503893848021368884) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 122610245066907) (lf 1130511268542185492) (lf 122610245066907) (lf 122610245066907)) (node (lf 8120901689) (lf 78069352366094) (lf 8120901689) (lf 8120901689))) (node (node (lf 6375858199) (lf 1035930177937129530) (lf 6375858199) (lf 6375858199)) (node (lf 13356277955) (lf 9150566945342316298294) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 1130507971080994852) (lf 1892455) (lf 1892455)) (node (lf 3178785) (lf 990873288056242196) (lf 3178785) (lf 3178785)))) (node (node (node (lf 188423) (lf 3359063) (lf 7305766419586253045782) (lf 188423)) (node (lf 11611234467) (lf 1026940570734198874) (lf 11611234467) (lf 11611234467)) (node (lf 100344237589254090412032012) (lf 17046683732) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584194661) (lf 1022431477910601798) (lf 7584194661) (lf 7584194661))) (node (node (lf 79174434898054) (lf 3391869) (lf 120952453562400) (lf 79174434898054)) (node (lf 33538930286629) (lf 117659287601196) (lf 33538930286629) (lf 33538930286629)) (node (lf 103367511432038939215151126) (lf 1022395190134030348) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056419) (lf 7231952416195958210572) (lf 2056419) (lf 2056419))) (node (node (lf 5972959257) (lf 1026919680147488820) (lf 8191291214212866113584) (lf 5972959257)) (node (lf 136901614280857) (lf 8043744285419708792884) (lf 136901614280857) (lf 136901614280857)) (node (lf 1810637) (lf 137998776107030) (lf 1810637) (lf 1810637)) (node (lf 2056379) (lf 7305658328797149446158) (lf 2056379) (lf 2056379))) (node (node (lf 55528894275619) (lf 1026932874287022156) (lf 55528894275619) (lf 55528894275619)) (node (lf 97926681115941660810297348) (lf 117660227125306) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870067985174806694) (lf 1130512369261789222) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309863) (lf 936830091722719252) (lf 3309863) (lf 3309863)))) (node (node (node (lf 598057) (lf 3490139) (lf 882790193923620890) (lf 598057)) (node (lf 90673421238057828838834188) (lf 1117018060974129252) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8117504253868195217548) (lf 136355548954736) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1957999) (lf 1044959922884509788) (lf 1957999) (lf 1957999))) (node (node (lf 14026940559) (lf 100064618266629) (lf 999913472794427424) (lf 14026940559)) (node (lf 1098979476296319140) (lf 8412697176895033917484) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9076798002144061571270) (lf 1044959917515800588) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852564533) (lf 6124985643284297842702) (lf 7852564533) (lf 7852564533))) (node (node (lf 14698111115) (lf 12214902838) (lf 8560289150480558047288) (lf 14698111115)) (node (lf 1126002723126591642) (lf 9150666023434607001652) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 122060556402896) (lf 84669039607834) (lf 122060556402896) (lf 122060556402896)) (node (lf 1148555359906676926) (lf 990869989521588238) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 125906229502117) (lf 14630838362) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736550504384708614) (lf 8412697184591615311930) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 108807751488355205487591464) (lf 1022439173015715888) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3424565) (lf 7231817313704694988822) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 286739) (lf 3350935) (lf 6789140491931134230550) (lf 286739)) (node (lf 1384489) (lf 119855693643860) (lf 1384489) (lf 1384489)) (node (lf 14027399367) (lf 1026932871938080844) (lf 14027399367) (lf 14027399367)) (node (lf 9150666052579047833768) (lf 114355853721660) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1812045835) (lf 3228009) (lf 792723697592205344) (lf 1812045835)) (node (lf 1450033) (lf 8043591158634331406380) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 9150566962934502342742) (lf 6107603027) (lf 6107603027)) (node (lf 132507057856689) (lf 675616913946230796) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1220629) (lf 94567060373548) (lf 936838887815741476) (lf 1220629)) (node (lf 135802505322663) (lf 102266661453876) (lf 135802505322663) (lf 135802505322663)) (node (lf 1117012018962432152) (lf 1044959917650018318) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16712130743) (lf 6493947546356924235790) (lf 16712130743) (lf 16712130743))) (node (node (lf 6375612439) (lf 918836587491065914) (lf 8560226107782356140102) (lf 6375612439)) (node (lf 17114325175) (lf 131953610063926) (lf 17114325175) (lf 17114325175)) (node (lf 130307766132933) (lf 124809065988128) (lf 130307766132933) (lf 130307766132933)) (node (lf 3195149) (lf 7674521155976508391444) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597603) (lf 3457357) (lf 7674674279463350894614) (lf 1597603)) (node (lf 12416524453) (lf 139647037456468) (lf 12416524453) (lf 12416524453)) (node (lf 14698504331) (lf 8855473095452583051340) (lf 14698504331) (lf 14698504331)) (node (lf 1941675) (lf 1022431477373730878) (lf 1941675) (lf 1941675))) (node (node (lf 9887797121270329483268) (lf 3473779) (lf 999895880608120864) (lf 9887797121270329483268)) (node (lf 3691405331) (lf 8043618180232095678508) (lf 3691405331) (lf 3691405331)) (node (lf 102762974726248130400632852) (lf 9150666044325327929434) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 811059) (lf 6125057699778824273932) (lf 811059) (lf 811059))) (node (node (lf 7896026202252887867526) (lf 837768495663366196) (lf 7231979452087373643814) (lf 7896026202252887867526)) (node (lf 101717107974313) (lf 119858847760436) (lf 101717107974313) (lf 101717107974313)) (node (lf 9224371956933029609626) (lf 1022438071625023508) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905775325369) (lf 972855590743441422) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1335331) (lf 1116994971229945914) (lf 1335331) (lf 1335331)) (node (lf 14161600707) (lf 9371972910223507357750) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798918) (lf 1022435873675477028) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293473) (lf 6493992585651732906004) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1237127) (lf 3490135) (lf 8560145016600784257046) (lf 1237127)) (node (lf 12550758539) (lf 1080983766396960858) (lf 12550758539) (lf 12550758539)) (node (lf 114912724082885) (lf 136353804124246) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315693645) (lf 1022439174492110918) (lf 7315693645) (lf 7315693645))) (node (node (lf 1140973581) (lf 3506557) (lf 990896377800671264) (lf 1140973581)) (node (lf 93091568025198314593337380) (lf 131952938975276) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441748119) (lf 1022408384273760268) (lf 119311441748119) (lf 119311441748119)) (node (lf 1859763) (lf 8117396131735627300876) (lf 1859763) (lf 1859763))) (node (node (lf 14563877015) (lf 1080962875676033076) (lf 972878680487854136) (lf 14563877015)) (node (lf 1531963) (lf 9371909858729212428340) (lf 1531963) (lf 1531963)) (node (lf 8523604059) (lf 1022435872735952918) (lf 8523604059) (lf 8523604059)) (node (lf 892989) (lf 8117360104038119899150) (lf 892989) (lf 892989))) (node (node (lf 88253503491431971867082756) (lf 1117004866700378188) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125907840344261) (lf 131953878499386) (lf 125907840344261) (lf 125907840344261)) (node (lf 66528037642343) (lf 1130524463889874982) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440941) (lf 7305793440084505690132) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1253511) (lf 3318163) (lf 999883785980084250) (lf 1253511)) (node (lf 95119232770189) (lf 1080990363466727526) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898083468) (lf 1117010363385823316) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 909415) (lf 639588115048153100) (lf 909415) (lf 909415))) (node (node (lf 936845489248256140) (lf 9060384773) (lf 999920069864292384) (lf 936845489248256140)) (node (lf 1098979476296204436) (lf 9371927868729675431980) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9076798002144061472918) (lf 1130488178395004942) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16443547829) (lf 8117234003248553295886) (lf 16443547829) (lf 16443547829))) (node (node (lf 10403094669) (lf 963870381587218437) (lf 990899676335603772) (lf 10403094669)) (node (lf 4094124077) (lf 102266795671606) (lf 4094124077) (lf 4094124077)) (node (lf 14765719760) (lf 1022424877887946778) (lf 14765719760) (lf 14765719760)) (node (lf 991345) (lf 8117423154432903200782) (lf 991345) (lf 991345))) (node (node (lf 8412526040113556504708) (lf 15435874309) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035937878814244998) (lf 8855464078357723643962) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136905372803303) (lf 124806918275128) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424567) (lf 8117261029244364079126) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 747680005542428694) (lf 1204357)) (node (lf 7046766631) (lf 125353386082388) (lf 7046766631) (lf 7046766631)) (node (lf 14564270277) (lf 1144026463994544204) (lf 14564270277) (lf 14564270277)) (node (lf 892971) (lf 138003205521468) (lf 892971) (lf 892971))) (node (node (lf 11476770955) (lf 3359083) (lf 792724797103849504) (lf 11476770955)) (node (lf 11879686313) (lf 9371756731943835041836) (lf 11879686313) (lf 11879686313)) (node (lf 14698602707) (lf 9371972927815693402198) (lf 14698602707) (lf 14698602707)) (node (lf 1085498367919587504) (lf 8117243009348296425484) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12147925139) (lf 1026915281966759980) (lf 8117450188125295378468) (lf 12147925139)) (node (lf 9076653869361651925158) (lf 8412553066105004310580) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909905947) (lf 1022408384810631188) (lf 52232909905947) (lf 52232909905947)) (node (lf 16577781975) (lf 7231817309306648477710) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812127759) (lf 102260219002885) (lf 8560289163674697580624) (lf 1812127759)) (node (lf 12752191664) (lf 1026920777310175286) (lf 12752191664) (lf 12752191664)) (node (lf 128108474179749) (lf 138003608223776) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178773) (lf 693635708623208468) (lf 3178773) (lf 3178773)))) (node (node (node (lf 172037) (lf 3244369) (lf 855766396733718550) (lf 172037)) (node (lf 15637881001) (lf 1026938371845161046) (lf 15637881001) (lf 15637881001)) (node (lf 51132458688581) (lf 9372026965513663807564) (lf 51132458688581) (lf 51132458688581)) (node (lf 1958059) (lf 1044959920871243838) (lf 1958059) (lf 1958059))) (node (node (lf 112711552835723) (lf 3375481) (lf 882806686598234144) (lf 112711552835723)) (node (lf 12148170899) (lf 9371783753541599313964) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 9371981942711529554020) (lf 1761367) (lf 1761367)) (node (lf 2056437) (lf 7674584201973245181964) (lf 2056437) (lf 2056437))) (node (node (lf 1677910037) (lf 12080685108) (lf 8560226090190170095654) (lf 1677910037)) (node (lf 12416639129) (lf 139650057355316) (lf 12416639129) (lf 12416639129)) (node (lf 51133398294605) (lf 124804636344342) (lf 51133398294605) (lf 51133398294605)) (node (lf 136904835801273) (lf 6125057700878335901710) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11208532131) (lf 13691297868) (lf 11208532131) (lf 11208532131)) (node (lf 55530236715075) (lf 9372062982216054931510) (lf 55530236715075) (lf 55530236715075)) (node (lf 131407277777063) (lf 1022418281623388198) (lf 131407277777063) (lf 131407277777063)) (node (lf 3178789) (lf 7674584206371291693076) (lf 3178789) (lf 3178789)))) (node (node (node (lf 204805) (lf 3227993) (lf 8191327228716233981974) (lf 204805)) (node (lf 33538393350181) (lf 1144034161180262490) (lf 33538393350181) (lf 33538393350181)) (node (lf 121510062301381) (lf 136354072559706) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315497005) (lf 1022439175163199568) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214731789) (lf 3408255) (lf 936856480001851424) (lf 2214731789)) (node (lf 101716973740197) (lf 981879282807242796) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415303) (lf 124803965485068) (lf 135804250415303) (lf 135804250415303)) (node (lf 991349) (lf 8560181039900245147660) (lf 991349) (lf 991349))) (node (node (lf 972878684850667668) (lf 1144013270325116980) (lf 7674728341350577111096) (lf 972878684850667668)) (node (lf 11584834534455803985946) (lf 9371927873127721943092) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 17114587351) (lf 1022439171270885398) (lf 17114587351) (lf 17114587351)) (node (lf 8523604031) (lf 7010591488410552565774) (lf 8523604031) (lf 8523604031))) (node (node (lf 95119098552483) (lf 688133) (lf 95119098552483) (lf 95119098552483)) (node (lf 1026932878448541828) (lf 981886979388637242) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129454227529) (lf 124806381404208) (lf 62129454227529) (lf 62129454227529)) (node (lf 3408175) (lf 8560262109091584475156) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1253509) (lf 3424613) (lf 7010555466210603302938) (lf 1253509)) (node (lf 792728653582860428) (lf 1144040758250029158) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1513254010118275088) (lf 1144034160575987796) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 17114718439) (lf 7231763265011608305676) (lf 17114718439) (lf 17114718439))) (node (node (lf 3422724115) (lf 810742499986800684) (lf 7010510435711887654948) (lf 3422724115)) (node (lf 93696104730989123407855654) (lf 9372026947921477763116) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106603545) (lf 1022413881966198798) (lf 48934106603545) (lf 48934106603545)) (node (lf 8121147495) (lf 6493929531958414721038) (lf 8121147495) (lf 8121147495))) (node (node (lf 10335977612) (lf 1026920777309929477) (lf 990910671452045372) (lf 10335977612)) (node (lf 4228341815) (lf 8412553067204515938358) (lf 4228341815) (lf 4228341815)) (node (lf 811075) (lf 1044959918455324698) (lf 811075) (lf 811075)) (node (lf 3227907) (lf 8117504219226196017166) (lf 3227907) (lf 3227907))) (node (node (lf 6912548903) (lf 16107217008) (lf 6912548903) (lf 6912548903)) (node (lf 1646665) (lf 9150666026733141884986) (lf 1646665) (lf 1646665)) (node (lf 136904835915945) (lf 1022435875017654328) (lf 136904835915945) (lf 136904835915945)) (node (lf 3227961) (lf 792716001010778134) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 792716001816215574) (lf 1204359)) (node (lf 3825606697) (lf 131950321729620) (lf 3825606697) (lf 3825606697)) (node (lf 15638143177) (lf 8412697194487219961932) (lf 15638143177) (lf 15638143177)) (node (lf 811083) (lf 122052435230780) (lf 811083) (lf 811083))) (node (node (lf 13624270987) (lf 3539307) (lf 882796790993436704) (lf 13624270987)) (node (lf 132503030833297) (lf 819749695819005996) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569875) (lf 9372026971011221946454) (lf 14698569875) (lf 14698569875)) (node (lf 1085497268139327664) (lf 828739301008474124) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 3691175955) (lf 1080958477495304236) (lf 8560280132286187012132) (lf 3691175955)) (node (lf 9076653868811560468630) (lf 112162266251316) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765561280206010400794) (lf 124804502355988) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 2039929) (lf 8191048001141289992206) (lf 2039929) (lf 2039929))) (node (node (lf 6375563279) (lf 1026922976333217797) (lf 6375563279) (lf 6375563279)) (node (lf 1507504) (lf 9150548930943806783542) (lf 1507504) (lf 1507504)) (node (lf 9003074085041039229092) (lf 1022418281489170468) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326229) (lf 81367887249428) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1220741) (lf 3391829) (lf 972859988790181910) (lf 1220741)) (node (lf 352291) (lf 1144031961552699397) (lf 352291) (lf 352291)) (node (lf 44535388872717) (lf 15301640276) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056363) (lf 1022435875822960708) (lf 2056363) (lf 2056363))) (node (node (lf 7527046280383705464964) (lf 3506553) (lf 1044936275599491104) (lf 7527046280383705464964)) (node (lf 12550824099) (lf 8486421102795223040044) (lf 12550824099) (lf 12550824099)) (node (lf 48934106488855) (lf 9372026979807314968678) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056439) (lf 7969741114352389636108) (lf 2056439) (lf 2056439))) (node (node (lf 2214797333) (lf 98965106884660) (lf 990888681219260464) (lf 2214797333)) (node (lf 12416622761) (lf 1035926877187506228) (lf 12416622761) (lf 12416622761)) (node (lf 1567303803656110156) (lf 1022413882503069718) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 1121531562716496056) (lf 8560027918612425900046) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 12013854883) (lf 963882479503720524) (lf 12013854883) (lf 12013854883)) (node (lf 55531042054213) (lf 8855355991966666555450) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870068535266394310) (lf 1022421580158320678) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3309861) (lf 7674674278363839266836) (lf 3309861) (lf 3309861)))) (node (node (node (lf 335889) (lf 3359067) (lf 792718200034033690) (lf 335889)) (node (lf 90671650296583557193433100) (lf 1080989263820882020) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 121509793800333) (lf 139653278580836) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906676941) (lf 999917871176597592) (lf 15906676941) (lf 15906676941))) (node (node (lf 5436088337) (lf 3211649) (lf 936857579513495584) (lf 5436088337)) (node (lf 134702591025317) (lf 8043744281021662281772) (lf 134702591025317) (lf 134702591025317)) (node (lf 118211661586583) (lf 1022431474018287628) (lf 118211661586583) (lf 118211661586583)) (node (lf 958565) (lf 5534689832924518449166) (lf 958565) (lf 958565))) (node (node (lf 50031738707979) (lf 837769595309211702) (lf 8117504242315940200504) (lf 50031738707979)) (node (lf 105015911211163) (lf 9371972909123995729972) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967087313) (lf 1022408385213284378) (lf 14967087313) (lf 14967087313)) (node (lf 140203773386943) (lf 855761998687207438) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 125906229436579) (lf 14362386518) (lf 125906229436579) (lf 125906229436579)) (node (lf 12027664485213765386246) (lf 1144016568389894202) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 66528037642313) (lf 1022431476434206768) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211569) (lf 6493947550754970746902) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1384593) (lf 3359079) (lf 855768595756974106) (lf 1384593)) (node (lf 1062944631225090188) (lf 1144046255808168048) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16174948557) (lf 1144039658134208596) (lf 16174948557) (lf 16174948557)) (node (lf 7584161841) (lf 8117206980551277395980) (lf 7584161841) (lf 7584161841))) (node (node (lf 12013707411) (lf 837764092583575559) (lf 8560081973902582349860) (lf 12013707411)) (node (lf 101717107957911) (lf 100067638165556) (lf 101717107957911) (lf 101717107957911)) (node (lf 12691900403601361141784) (lf 1022421578547707918) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 8523800663) (lf 7231799294908138962958) (lf 8523800663) (lf 8523800663))) (node (node (lf 120956615032972) (lf 1035927978913873974) (lf 7674737355146901635140) (lf 120956615032972)) (node (lf 8523341883) (lf 918834385179476022) (lf 8523341883) (lf 8523341883)) (node (lf 1859779) (lf 124806918242336) (lf 1859779) (lf 1859779)) (node (lf 3383707) (lf 8191345238716696985614) (lf 3383707) (lf 3383707))) (node (node (lf 100616656707747) (lf 16644104312) (lf 100616656707747) (lf 100616656707747)) (node (lf 7047028807) (lf 117661435084876) (lf 7047028807) (lf 7047028807)) (node (lf 136904835899593) (lf 124807320944700) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359035) (lf 882787994900365334) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 548871) (lf 3522875) (lf 999881586956828694) (lf 548871)) (node (lf 8486322021408760414342) (lf 117653516222469) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7047094345) (lf 139651667968076) (lf 7047094345) (lf 7047094345)) (node (lf 9150666052579048063144) (lf 108858295500860) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 7379454317793767374980) (lf 3539303) (lf 8560226083593100328986) (lf 7379454317793767374980)) (node (lf 11142328850567661961254) (lf 7527082324569524437036) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 1080978823225868432) (lf 1144046255204073556) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 132507192074417) (lf 675616912067182604) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12013756563) (lf 11543830572) (lf 8560118002699601379364) (lf 12013756563)) (node (lf 105015642841239) (lf 9150404814656219037748) (lf 105015642841239) (lf 105015642841239)) (node (lf 136903762043033) (lf 1022435872199081998) (lf 136903762043033) (lf 136903762043033)) (node (lf 17114800375) (lf 8191029986742780477454) (lf 17114800375) (lf 17114800375))) (node (node (lf 6375612443) (lf 1144014369366392837) (lf 8560262135479863541828) (lf 6375612443)) (node (lf 1040447) (lf 117659958689846) (lf 1040447) (lf 1040447)) (node (lf 107598678076773038304280644) (lf 124807723647008) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293449) (lf 6789077440436839301140) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597579) (lf 3342663) (lf 8560081966206000955414) (lf 1597579)) (node (lf 12416524455) (lf 139646433132549) (lf 12416524455) (lf 12416524455)) (node (lf 14698520779) (lf 8855464088253328293964) (lf 14698520779) (lf 14698520779)) (node (lf 1941731) (lf 138004279394364) (lf 1941731) (lf 1941731))) (node (node (lf 9887652990688889487364) (lf 3359091) (lf 855780690384781344) (lf 9887652990688889487364)) (node (lf 3691421747) (lf 102266124582956) (lf 3691421747) (lf 3691421747)) (node (lf 51132995510293) (lf 9371972930014716657754) (lf 51132995510293) (lf 51132995510293)) (node (lf 974931) (lf 990868890009731084) (lf 974931) (lf 974931))) (node (node (lf 118209782145171) (lf 1144008872412823596) (lf 855775192826740774) (lf 118209782145171)) (node (lf 11511308765289750265880) (lf 9371864822732938641460) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 122610245001371) (lf 1022425976996937748) (lf 122610245001371) (lf 122610245001371)) (node (lf 66527500640313) (lf 855761998686978062) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6375858191) (lf 1080966174076698682) (lf 6375858191) (lf 6375858191)) (node (lf 13624713411) (lf 9371927874227233570870) (lf 13624713411) (lf 13624713411)) (node (lf 65428391796839) (lf 1022424878559035428) (lf 65428391796839) (lf 65428391796839)) (node (lf 3211553) (lf 999880487445200916) (lf 3211553) (lf 3211553)))) (node (node (node (lf 319495) (lf 3408215) (lf 7674701301061115166742) (lf 319495)) (node (lf 12550774955) (lf 1026940570868416602) (lf 12550774955) (lf 12550774955)) (node (lf 100344827939109294114947084) (lf 119861129461846) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 925805) (lf 1022435875957178438) (lf 925805) (lf 925805))) (node (node (lf 9664848006) (lf 3416479) (lf 122052099407904) (lf 9664848006)) (node (lf 33538930286613) (lf 119858310889516) (lf 33538930286613) (lf 33538930286613)) (node (lf 103367511432038389123694614) (lf 1022398488668962828) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056403) (lf 7305739392490930634764) (lf 2056403) (lf 2056403))) (node (node (lf 5973155865) (lf 1035926879268028468) (lf 8560280138883256778800) (lf 5973155865)) (node (lf 16711622825) (lf 8486466143189543338036) (lf 16711622825) (lf 16711622825)) (node (lf 1826911) (lf 1022424877619511318) (lf 1826911) (lf 1826911)) (node (lf 958557) (lf 8560036925811680657422) (lf 958557) (lf 958557))) (node (node (lf 55528357437477) (lf 1035940073407561804) (lf 55528357437477) (lf 55528357437477)) (node (lf 97926681115943860034904068) (lf 119859250413626) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1908841) (lf 1022431475763118118) (lf 1908841) (lf 1908841)) (node (lf 3326247) (lf 972858889278554132) (lf 3326247) (lf 3326247)))) (node (node (node (lf 79791760605869320014184452) (lf 3539291) (lf 936833390257373210) (lf 79791760605869320014184452)) (node (lf 90673421238059478307602444) (lf 1144039658134208517) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707800064226900869260) (lf 139654083887216) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584211047) (lf 1044959923018727518) (lf 7584211047) (lf 7584211047))) (node (node (lf 11879456909) (lf 100064484048903) (lf 1044949469739221024) (lf 11879456909)) (node (lf 1098979476296319124) (lf 8486484153190006341676) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8191327264458147414166) (lf 1022399588314824718) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7852433461) (lf 666610814203101198) (lf 7852433461) (lf 7852433461))) (node (node (lf 14698373275) (lf 12214919222) (lf 990896377800671292) (lf 14698373275)) (node (lf 9224227823600260169882) (lf 9372026952319524274228) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14899970264) (lf 124804905009178) (lf 14899970264) (lf 14899970264)) (node (lf 9408965512754617893054) (lf 999877188910546958) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6641602578041397330052) (lf 15301640197) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023060679) (lf 8855419042361449857082) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807751488355205353373736) (lf 1130525564072607792) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3473717) (lf 7305604289999667413014) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548883) (lf 3547567) (lf 738672806287671318) (lf 548883)) (node (lf 2751782949) (lf 119855827861588) (lf 2751782949) (lf 2751782949)) (node (lf 14564270279) (lf 1035940071327039564) (lf 14564270279) (lf 14564270279)) (node (lf 9150666052578913616040) (lf 124808529051708) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1812062219) (lf 3260777) (lf 828752495148040224) (lf 1812062219)) (node (lf 3288702993) (lf 8412526040109193527340) (lf 3288702993) (lf 3288702993)) (node (lf 6107619411) (lf 9371927891819419615318) (lf 6107619411) (lf 6107619411)) (node (lf 132507057660081) (lf 7231799293808627335180) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10182836929063844724740) (lf 963864887183458348) (lf 990882084149493796) (lf 10182836929063844724740)) (node (lf 135802505322647) (lf 837768492375031860) (lf 135802505322647) (lf 135802505322647)) (node (lf 1794139) (lf 1022399588717477908) (lf 1794139) (lf 1794139)) (node (lf 17114783975) (lf 6789095451536813932558) (lf 17114783975) (lf 17114783975))) (node (node (lf 4228128783) (lf 12482723845) (lf 8560280150977884684358) (lf 4228128783)) (node (lf 140200551866551) (lf 136351656640566) (lf 140200551866551) (lf 140200551866551)) (node (lf 130307766132901) (lf 124809334456352) (lf 130307766132901) (lf 130307766132901)) (node (lf 3244301) (lf 7969669061156398088212) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7158066364012550996100) (lf 3490125) (lf 8117396137233185439766) (lf 7158066364012550996100)) (node (lf 15637749925) (lf 981902372551442437) (lf 15637749925) (lf 15637749925)) (node (lf 981896882577490058) (lf 9150621000632472748108) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1958115) (lf 1022435875420307518) (lf 1958115) (lf 1958115))) (node (node (lf 112709673787531) (lf 3506547) (lf 1044931877552914464) (lf 112709673787531)) (node (lf 12282405043) (lf 8412553061706957799468) (lf 12282405043) (lf 12282405043)) (node (lf 102762974708232082422267924) (lf 9372026973210245202010) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 679987) (lf 738667308729532428) (lf 679987) (lf 679987))) (node (node (lf 963870386017198214) (lf 837768495797583924) (lf 7305766428382346068006) (lf 963870386017198214)) (node (lf 101717107974297) (lf 126455917625396) (lf 101717107974297) (lf 101717107974297)) (node (lf 9224362949183415074970) (lf 1022439171136667668) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 136905641238745) (lf 990869989521358862) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 2617548835) (lf 1144016568860000314) (lf 2617548835) (lf 2617548835)) (node (lf 14161633475) (lf 9150620988537844842550) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798886) (lf 1022438072698765348) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326241) (lf 738671706776043540) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1368199) (lf 3539287) (lf 7305793441184017317910) (lf 1368199)) (node (lf 837764100167843978) (lf 1117012563281772634) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912724082829) (lf 139652339056726) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315693613) (lf 1044959921408114758) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214731791) (lf 3539325) (lf 999903577189629984) (lf 2214731791)) (node (lf 93091568025198314593337364) (lf 136350985551916) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122610110881991) (lf 1022413881831981068) (lf 122610110881991) (lf 122610110881991)) (node (lf 1728691) (lf 7969876222341210996748) (lf 1728691) (lf 1728691))) (node (node (lf 12416393365) (lf 1116991672560844852) (lf 990893079265771576) (lf 12416393365)) (node (lf 33539064487979) (lf 8486484157588052852788) (lf 33539064487979) (lf 33539064487979)) (node (lf 8523604055) (lf 990874388038123542) (lf 8523604055) (lf 8523604055)) (node (lf 761917) (lf 8191147080333092323342) (lf 761917) (lf 761917))) (node (node (lf 88255274378863047984037892) (lf 1117004866834595916) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 918844288368394372) (lf 136351925076026) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 62129454243913) (lf 1130525563401519142) (lf 62129454243913) (lf 62129454243913)) (node (lf 3457325) (lf 8117450179329202356244) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1384583) (lf 3514795) (lf 1044919782924877850) (lf 1384583)) (node (lf 97318390243469) (lf 1117019160351539302) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 1144031961552699476) (lf 1712209) (lf 1712209)) (node (lf 1040495) (lf 6124958620587021942796) (lf 1040495) (lf 1040495))) (node (node (lf 1204243) (lf 131950455947269) (lf 1044956066809085984) (lf 1204243)) (node (lf 1499191) (lf 9371972904725949218860) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 124804099473422) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136355885383860) (lf 5682272792713718054926) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 14832328853) (lf 963870384741597238) (lf 1044942872669356092) (lf 14832328853)) (node (lf 4094074925) (lf 837769591886659638) (lf 4094074925) (lf 4094074925)) (node (lf 1859683) (lf 1130522264061280282) (lf 1859683) (lf 1859683)) (node (lf 211114689233008) (lf 8191210130727875624974) (lf 211114689233008) (lf 211114689233008))) (node (node (lf 8412526040113757855876) (lf 15436128358) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8486466154191170060422) (lf 9150611983537613340730) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404873) (lf 138001057808440) (lf 132506789404873) (lf 132506789404873)) (node (lf 3473719) (lf 8191048005539336503318) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 7010510428015306260502) (lf 1335429)) (node (lf 3288670245) (lf 126452763508820) (lf 3288670245) (lf 3288670245)) (node (lf 15638012101) (lf 8486466156383682871372) (lf 15638012101) (lf 15638012101)) (node (lf 909411) (lf 120952923586620) (lf 909411) (lf 909411))) (node (node (lf 13624254603) (lf 3391851) (lf 828753594659684384) (lf 13624254603)) (node (lf 132503030833321) (lf 6863008545114027376684) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430134467) (lf 8855473100950141190230) (lf 14430134467) (lf 14430134467)) (node (lf 8892402629997261095088) (lf 8191029985643268849676) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12147957909) (lf 1026915282100977708) (lf 8560172045895129923620) (lf 12147957909)) (node (lf 9076653869361651925142) (lf 8855274923874838855732) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765570287955625001034) (lf 1022413882368851988) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 16577781943) (lf 7674539167076483022862) (lf 16577781943) (lf 16577781943))) (node (node (lf 4228079639) (lf 102263507550266) (lf 8560280160873489334360) (lf 4228079639)) (node (lf 1556664) (lf 1116992771199762486) (lf 1556664) (lf 1556664)) (node (lf 130307497435301) (lf 127558583386144) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195157) (lf 738671705165398036) (lf 3195157) (lf 3195157)))) (node (node (node (lf 303109) (lf 3260753) (lf 882787994900594710) (lf 303109)) (node (lf 1400875) (lf 1035945570965700694) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 9372062994310682837068) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859787) (lf 1130531062570352702) (lf 1859787) (lf 1859787))) (node (node (lf 11611021453) (lf 3408249) (lf 972878680487821344) (lf 11611021453)) (node (lf 12550856883) (lf 918828887621337132) (lf 12550856883) (lf 12550856883)) (node (lf 48934106587207) (lf 9372026978707803340900) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007267) (lf 747674507984289804) (lf 2007267) (lf 2007267))) (node (node (lf 2214797335) (lf 12080701492) (lf 8117540261217354580006) (lf 2214797335)) (node (lf 16711622839) (lf 963869282075836468) (lf 16711622839) (lf 16711622839)) (node (lf 6241869909) (lf 1022407285433204758) (lf 6241869909) (lf 6241869909)) (node (lf 1121531563521933528) (lf 738668408241160206) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 11476967587) (lf 13691314252) (lf 11476967587) (lf 11476967587)) (node (lf 55530505150531) (lf 112162668904506) (lf 55530505150531) (lf 55530505150531)) (node (lf 135805324288199) (lf 91266109374502) (lf 135805324288199) (lf 135805324288199)) (node (lf 3195173) (lf 8117306064141126238228) (lf 3195173) (lf 3195173)))) (node (node (node (lf 335877) (lf 3277145) (lf 8191345243114743496726) (lf 335877)) (node (lf 26941055082509) (lf 1035953267547095140) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323589) (lf 139652607492186) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175177957) (lf 1044959922079203408) (lf 16175177957) (lf 16175177957))) (node (node (lf 3288473613) (lf 3441023) (lf 972885277557686304) (lf 3288473613)) (node (lf 101716973740181) (lf 1035922479140995116) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441649815) (lf 1022421578413490188) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121131109) (lf 8560226075896518934540) (lf 8121131109) (lf 8121131109))) (node (node (lf 1269787) (lf 1144013269854748679) (lf 7969876246530466807864) (lf 1269787)) (node (lf 11584825526706189451290) (lf 8486529193584326639668) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 140202699612375) (lf 1044959918186889238) (lf 140202699612375) (lf 140202699612375)) (node (lf 14093884494345342271550) (lf 7305739393590442262542) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 125905424130211) (lf 1089620) (lf 125905424130211) (lf 125905424130211)) (node (lf 1026932878649892996) (lf 1026922976333430842) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 62129454227497) (lf 138000520937520) (lf 62129454227497) (lf 62129454227497)) (node (lf 3440943) (lf 8560280123490093989908) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1384581) (lf 3457381) (lf 7674638252865355120666) (lf 1384581)) (node (lf 1062946280693907620) (lf 1144046255204073477) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1513271052884049936) (lf 1035953265466703956) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 139654084813030) (lf 7305550241306580729868) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 5570207763) (lf 819749699107340332) (lf 7674593222366639472676) (lf 5570207763)) (node (lf 93696104730989123407855638) (lf 9372062976718496792620) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691760790363645214744) (lf 1022418280012775438) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 8121147479) (lf 6789077437138304417806) (lf 8121147479) (lf 8121147479))) (node (node (lf 120956615032972) (lf 1026920779524898870) (lf 1044953867785797692) (lf 120956615032972)) (node (lf 4228341815) (lf 8855274924974350483510) (lf 4228341815) (lf 4228341815)) (node (lf 811043) (lf 124805575901216) (lf 811043) (lf 811043)) (node (lf 3416479) (lf 8191291195521168441358) (lf 3416479) (lf 3416479))) (node (node (lf 56628540153895) (lf 16107233392) (lf 56628540153895) (lf 56628540153895)) (node (lf 4899528773) (lf 9372026955618059157562) (lf 4899528773) (lf 4899528773)) (node (lf 136905372803301) (lf 1022438074040942648) (lf 136905372803301) (lf 136905372803301)) (node (lf 3277113) (lf 828744798566613014) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1335431) (lf 3162439) (lf 7010555464011580047382) (lf 1335431)) (node (lf 7046832169) (lf 131950455947348) (lf 7046832169) (lf 7046832169)) (node (lf 8560262142083443769540) (lf 8855419052257054507084) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 811051) (lf 124809468690492) (lf 811051) (lf 811051))) (node (node (lf 11476885643) (lf 3285391) (lf 972868784883023904) (lf 11476885643)) (node (lf 16174686377) (lf 8043600165833586163756) (lf 16174686377) (lf 16174686377)) (node (lf 981902380672499858) (lf 9372062999808240975958) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 974965) (lf 76969840738316) (lf 974965) (lf 974965))) (node (node (lf 5838921751) (lf 1116987274514333740) (lf 6789194543922755797030) (lf 5838921751)) (node (lf 1515577) (lf 918833285667848244) (lf 1515577) (lf 1515577)) (node (lf 12765570287405265141786) (lf 137998641889300) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 8121147497) (lf 747675606019473422) (lf 8121147497) (lf 8121147497))) (node (node (lf 6375858203) (lf 1026922978548154426) (lf 6375858203) (lf 6375858203)) (node (lf 1597507) (lf 9371909859828724056118) (lf 1597507) (lf 1597507)) (node (lf 8707908163813707907236) (lf 90166597746724) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3162391) (lf 882786895388737556) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1351813) (lf 3424597) (lf 990874387568099350) (lf 1351813)) (node (lf 483371) (lf 1144031962022789206) (lf 483371) (lf 483371)) (node (lf 51132727140365) (lf 15435874388) (lf 51132727140365) (lf 51132727140365)) (node (lf 1663147) (lf 1022438074846249028) (lf 1663147) (lf 1663147))) (node (node (lf 1171471) (lf 3187075) (lf 104457765879840) (lf 1171471)) (node (lf 12550824083) (lf 9150503889449974857772) (lf 12550824083) (lf 12550824083)) (node (lf 65427317907527) (lf 9372063008604333998182) (lf 65427317907527) (lf 65427317907527)) (node (lf 2023651) (lf 8560036924712169029644) (lf 2023651) (lf 2023651))) (node (node (lf 3825410069) (lf 963869282075574277) (lf 7674728336952530599984) (lf 3825410069)) (node (lf 12416622745) (lf 1080962874132299828) (lf 12416622745) (lf 12416622745)) (node (lf 14832853197) (lf 1130500273559961622) (lf 14832853197) (lf 14832853197)) (node (lf 1121530463204868280) (lf 6789149494732342476814) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 12013887651) (lf 981896877879017548) (lf 12013887651) (lf 12013887651)) (node (lf 55531042086981) (lf 9150503897146556252218) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870068535266394278) (lf 1130507971215212582) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162407) (lf 8117396136133673811988) (lf 3162407) (lf 3162407)))) (node (node (node (lf 598033) (lf 3391835) (lf 828746997589868570) (lf 598033)) (node (lf 90673421238059478307651620) (lf 1080989262411497479) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130305886822541) (lf 131956831289446) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676909) (lf 1022439175700070488) (lf 15906676909) (lf 15906676909))) (node (node (lf 5436219409) (lf 3277185) (lf 1044943972181000224) (lf 5436219409)) (node (lf 134702591025301) (lf 8486466138791496826924) (lf 134702591025301) (lf 134702591025301)) (node (lf 122609976533143) (lf 1022435872064864268) (lf 122609976533143) (lf 122609976533143)) (node (lf 958549) (lf 5682263785514463297550) (lf 958549) (lf 958549))) (node (node (lf 12550627475) (lf 918834388467810358) (lf 8117540271112959230008) (lf 12550627475)) (node (lf 1126004372998078634) (lf 8855473082258443518004) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14967054545) (lf 1130494776270176282) (lf 14967054545) (lf 14967054545)) (node (lf 1148555360443678942) (lf 882783596854083598) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 99517413531813) (lf 14362402902) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027736542807803314182) (lf 8855401027962940342330) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66528037642281) (lf 1130517867491098672) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260721) (lf 6789095455934860443670) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1646737) (lf 3408231) (lf 972862187813437466) (lf 1646737)) (node (lf 1062946280693858444) (lf 1144050653720461432) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027432081) (lf 1080990361923141716) (lf 14027432081) (lf 14027432081)) (node (lf 62129454063665) (lf 666609712812425228) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161191059) (lf 837764097751072812) (lf 828752495416639524) (lf 14161191059)) (node (lf 105015777091751) (lf 819754093865517108) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564384969) (lf 1022424877082640398) (lf 14564384969) (lf 14564384969)) (node (lf 8523800631) (lf 7305586271203111387150) (lf 8523800631) (lf 8523800631))) (node (node (lf 14765162636) (lf 1080963975053443126) (lf 8560181070686570725444) (lf 14765162636)) (node (lf 8523341883) (lf 8043699250522946633782) (lf 8523341883) (lf 8523341883)) (node (lf 1859747) (lf 6644269088) (lf 1859747) (lf 1859747)) (node (lf 3178761) (lf 8560289127390813863950) (lf 3178761) (lf 3178761))) (node (node (lf 127005875314855) (lf 17046683653) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436416069) (lf 119860458373196) (lf 5436416069) (lf 5436416069)) (node (lf 136904835899561) (lf 138001460478012) (lf 136904835899561) (lf 136904835899561)) (node (lf 3391803) (lf 891795194289324054) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p33823 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x381626089de9b9b142c9444dbf91761fb26d2c6e51b4722ec45586b09a3f22cc42a4a8f86fa2a3a557d271100520ce419897d91821e323aac917134218c434a86930d6a1af439c87450eaa00fc1a0833705360e4c55789a512fa24b447d81cb1b492abe01f80411c4e368c2c28e0492fb1d144be89a50706256a4d2c36d06d623c24bec7410e8a2516492836d135d1d5607586b50d7a1ce4118929d0e6e1d0436286310e8a021c8f3801f00a216fc1a0833705360e4c5198949128a25f43aa898b06ea26c23aac74f0eaa26942b08dcc934b01444d285ab0ac2392a4d2c55f1cd125f671b8dbf0b5638aa4a4c9a514ea25244be891b03960dac1bc9108951f07e46df491793421b1435e86310d6a4a6c48b85f70d2a1a4c2cd87390b3a08c40758041010e007c519c23106820a6c0f349459c4e36ec2d58e0a922f26843188917128a08c4301869493431af431886b50c021a4c4bcc4190e6d251648b929b12f21d043a2894525260a841c9928b06fa37fa4a2c2a1128925e648b929b0c7a18c43a286990d2a17b439a8979128a03a413d834113422abc58a49a186d62a3a4a2c341128a47344cf836b128525164d0836b128925e619b848523b236ec5198a5903f225e2519ce15239a47d40208d1f1c0a12945094917922e4a6c35a86bd0e72180c300873b073a1d0c3a082a1252e4a2c28092950a6e386c2ad8e210a9228d45198086922f4a6c35a86bd0e72180c30092a506d6245a952c74525260e7248bc6c90c7a1ad454782e706da00f4950891725474a0c1ce52a185360e72547c94512860db40439283151e4a7e05b827aa53b1af435a873702a61ce2557c36f155d4a6e1a486bd0d6a4a66285873a948b291c5228086a52f291c5229282a52b28545099282a52726844cf9282a5231edc3c0478580ce1e1442b528f8f0622cc41a528d853a021a3dcc8b30f714a2e5348a6b010d4a262428086a50f054c04352858a0213a2941c2a1053e021a940c23b06da0d5293fc2bf057a48b293ec2ab02b246cc28c8807900e203c433527b8e821c3c33a8760a4c71c149315257a4ae1d82424c8bb109149e60a9823124ef03ac0435275901e201a939c7ef24e32294441521986f24862937c2ab24db0ddc1a8526b8ae221c4414858b04b6112a934d1c11185499e07180c4a4cb18dc365852ea4c7047c17d5231882e021a8cec74523360d948ce82bd057e48c2930c78500cd466e3a2863f049609348cd525f8f521fd645987f4a4bb21643fcc86d0ff1496e24784c48efb1df43e452598cb21a4a922c7450ce6491292bc6c306bd495614d8398a4a7226431152518ce61d7a917c7450d9e0af415f922f0a61231636f8b408eef1ddc462524f8846469291fd23f109149363309248a497091c924c0bb04f52176469885ca48f19bc8e541698e8a09340b48364a48b0e2c3b252438ce61d92920c11f2095480e0339203065113b6080813089cf13b436084e6a47f22ec46b523d8e221d7a91dc2290446167291cc57b0afe081291bc335072d22563be88950c45225e3118287112e231c3ea52358ea2219631188c311a622523bcc77910c948ce05d827c90bf231c42f5231885a48be215802ea45b10a4212802ea37f46fc42f522b8afa15fc017482d914a20b23edc5790cbe47aa3bdc77b0fb5487615b921ca4531f5c440c8bb1101489e11f8286a44b08e41488286a44718d43128276a44318d4318835ea34f469c311520b8eae482c143521f8c46218c4528898a43b18d4318838906bd486e14d8276a4330aac1a85217847e0aac1ac5215829a04a2909c517088e484642e88d310514526340867b2291483e42e88d31185483645287d8a4171f6445288d8a41303e408c5207809e080a902c32700ce480e3fb8785913e1e12900c3a507d916d602785b504090bb601f8223036a07aa171c2e30d760bb28ffc04f044a080a07fc4950a5503f607f80fd0da147f6158835ea3f704a438c812aa3f30abc18b44d18992134436851f78212149424f51f5807a053c04345bb8af616ec32051f3836a07a40f386ed05cd47c60da81e8a3df08bc30551ed80a247ba873d1eb0c821d0c0b550dba3da436c1ff90e6a1a7434c1fc83f721a9434e86e83ff21a5437e8f890df07ee436a8f8c3fd0806434a8f7c3ab07d547b6203840321a947ae3a282470c8147a610882172115479e0278227010d479610e8322a3c705b47ce51e18a4e19023eec8c10fb9477e0288411010d477633e868121cd476e2bd87410e1e1b423dbc8c10f6d47660278207002e021a8ebc04f044a082240fc8bf103d475623d8086a3a7473c28d835310ba1a8c8e8c77d11861d428e7c7fd100a1df43bc88c310ca146428d86a10c261d428e6c3470692021a8e5c6ff23930e143ab51c78836021a8e2d1c50ea2230c3be87fd114e0d4430f86b0a38b184430a86b106a2470e45588bb1001470646987fca37f1ddc46a46078c0e14c28d5c5710dca193c8d551bd85620baa8ddc85d091a0efc3be883b095146e62bc859aa36f0d0417351b5882a1cda8d9c15906b146c61e5802ea35f23543ffc8c70ffd46b61548350a357072c2c551a982b208fc28c86af06b1469e4638896a34b123429b8516a3470e9420586e907a546860ac8354a33f234c468519d8a5e1b3c1b2519b8a5e181e24d849d005d181630280850c0d) (ReplayFast.packedGroup 6 0x1df63be87fc910729a40e58fcc8fb300ec01f87d91c6e23c23ecc3730f9b16c401d803f1c6e010431e88fb122a46b43fe88d3118628322d8d23500d201dc00b807900324a5c10191d9007e00ec94c80410c7a16c494a87cd0fb2220c1b78955128e0e0c0fc90f504b63ae2441c03d007e24944788919070607e487a82cb1f711f660348077002e080c01d803f0082220c46886ff0fb2250c4a3866f04720e0c2b881f9225a43d475c858504ae16bc4e1d229050d1f660348077002e080c4e187d914ad270e0e58385007e4422468c03f12aa29a453981cb2549220e49289190fb30e0c0fc91268f9b00fc01d929900d201dc00b820300e6004c4bb8929131223dc32581cb0cde08e41b787cd04be030c1c390f505023ce23e6c36f03961b7432585710f9a1f4445d880f10ea233c44e858b0ea2188c299843524da257a2d8c06900ee005c03c801900ea4a5c10191d9007e00ec94c80410c7a01cc00a801306e60e2c06181292536259437f85b10fb20dbc4a3866f047207e4441900b1e6a3ab40d182592415220e11c866f04aa096c9058e89034639ba3ecc01300e601a4061803d007e23c448c81f921160b2c7728f8503123e622d8c0410c7a01e403b8019002e01a494b803f00764a6410191d907164a6c1b985b11286245452b8239054e07e43ec87ed9106284a3ecc66f0dfe232c46488c3114a22ec46987d90fda2344145929d05f5220e32986e10ea214cc29d926d138516c6020863d00f201dc00c801700d201d494b803f00764a6410191d907164a6c37f80150252004c03980c306e6192c36e85b1250a251c33781f92116220c45288cb1d774aa449d4883847215c401d80410fb2220c14385af04ae161475d52a98ea214cc29d926d12614a1637f801300e601a40618373007e0a9c0e5908b03f219bc942870b146e047c80752858dba192c2b892ab2552234c45388d10d621d5c24485470a9e4a12955c6dd0ae21ae450b92a711a6229c46886b10eae122c2a39285a50a28da954c57110e21f8c2c482cd0b8e0c7c39c52a78dba192c2b888710fc6230c2c582d3094e1d42952c1f921e516c637f801300e601a4061837323b200fc47889190cde07e484585b1141b4a9448545b1854e15c446588c9114a22ec44187ed0b6216bc17a83d90b8e16141648a0ca54b1b7432587510a6614ec9368900a53b068c3ab529b802a01d40348129002601cc0618077002e080c01f895514d226244928a73039607e484551d98af64762845d00b1e6a062484552998536091c13c52978e1a0cdc15b838919f60c5c91c82050bda19c439e85bd09ae0faa94ac70719b54a4e2b888710f92162412f85c7051a1a5287fd0ff201e0bc487952918fce4a3e45287cea4db00ec020847d08d948d601e803f0dd646f28d6c23f235947662f68709122d47261468286a38719c434a4fcd8c9615c437089af047e0aa41a887fd11a621c43f188c30b160b4c3a884a7145139a624785490a31148e01e803b002a004c0bf81750a4605aa160c2c10da1392e11f926c9c6f0a6c13f4e2b807a00fc70a4e27859a388643b88a50fcd386e43a88bb0f9938561a082e29bff0a6c6ff4e0b8b5e2abc1a84dff807e00ec13f4def8c6a1a626f3d20d1005375e8e186b08fa7234c3e94dbb839636826d4c20f1ba134ee69d80669a4b019c69d80ac99f70cdc1c4831499d311f43494cdb8ce61d82506c03d00823eec7e685ab1fa1245e33885be91eb1c2c280873691571ac445588bb11ae47223aac3370e1a1ce231ec5790dd217dc2cd463b91ea00ec01f8755122e18f431d869104f211f42f689b50c9a171c2b887430e821d1436e8cdb14191b2645288768c7723d401d80410eaa17b42e389170ae21d0c3a0863b0c621d1434c84670c961b7414d86c9141b265c48589b91452285c506836d047619ac211853924691b2636e803d007e1d0c3a086c90e8a1ad466d89d1138e263448089bf0df60db429b848d06fa471415582a912be24c419b82e899b71b74325803d007600fc02085710d921ad41df853b0b0e336c6928da910ea22ec464875104b60b2c17588f08f0722cc3c18066951f11dc94780669467019c94881cc934321d445d88c89337052c04348f5922e1d5467488f50c621a644d086bd0d6a0a8494191cd25311e7e45f879e9293142c043492f8ab215aa47ac63111ea1a62454c8c711521ac247ac04f009a180c2c086c90d7a23d418c892f1bde36ec6a282f112cd24be00f86c90e8a1ad414d81e905ca2a3a47ac5ed0e6a23d247fc4bd13bd23d6363804d00a21af4275801f0e821d141a0833705360e4c5198949133623fc47a8e151c1612f46a248ff8e821d144d888ff12ba24bc1c1836f1bfd33a648b87550c0616044d086bd0c7a1d1435a869119d21cec2428de7003e0d040f5827719f62a3e47a88ff06de24ba47ac36b06da23d24cdc04f0e821d14520899b151e25c267dc04f009633ec6dd82811bad379e35e86b5239a1cea6edc0db0355373e01c84a51a7e044442ac8530f2f23043cb47dd90aa22cc681478d8f1a1f741494dc5952a0dac55a4d3f880213f269dc97d0f01340e3d481aa99d3121434886030a16157c2808dcd23be01340258d3b1a0634fc1408ce89a07012c6e28d031c0a342a6e2cd3b1b8a38141408de69b8b0a046ed4d3b809e013469d8dc51b9e)) (q (ReplayFast.packedGroup 6 0x161a087c035021d16b62b985ac839f00dc0e741d1806e07420e6c03703990f0e01c83c2878300e41e043c580720f12055c0330155029e01980a6815300cc05440ad806602b2090c045024107ee02381fa822700d408943c780720f1a0e9c03703a5044601a811087bf01241ef43e180920f821eec04907b90f9602483e487c701241f145af8ae616ba3e5c8c70f9520f6463883c90e7231c43947b191a61ec21d1c8d307451e1e469878690fb234c43e484591a6211240cc89f10311eee44f87ba8f23227c3c8486f913e223a3efc89f0fbd20de44f88369047227c411401191660042410c8b31119205e45988168f8722cc3e1480f916620823f8c80f0fe11fa640787e88fa3203c3e847a3901e1e8a426c86f1099210e4378842905f21bc41748a3914a494a0d9c8a50365227645288a290eb22ec45c47e591761f9241fc8bb107d21ae45d8874901b2034435481d901a2072449c80d1125216e406885a9073203441c4891901a238a413c80d104d21b643688908fc321b43f047c590da1f123dec86d0f79226e43688e08ee723043b94869918221a240ac8c11029202646088088ee322fc3b847bf917e1efa358c8b10d61204645786b08f6722b435847b1914e1ac2311c89d0c451e2644d8622874720441d141b38f6606ca3c3c7b10365019e3c480668f031e1c033477f8f02019a3bac77f00cd00463ba80108ee71dcc00851d1877e19343718449014a09f48d1c1c30b1516262b885888b1715c42c5499780a2265a896c04d2429449e3a0929499b71d0466d51138096499a48bc57b122d4426330924aa1eb1964936508b8e82490a835c74124a141963a0923ca01701348fd45b5844a16d27e6c223240d3ec62bc923a9f3300f49044f8580a24802276c04d09d903fe3a180fe9e731d148fe4f35844647c2102c04f0409081e02782068417013c10543ef80a20fba1f9c05107e50fb602883ec87d701441f543f180a20fc23b1c7410ec51d863a087608ecb1d043b2475f8e821d7a3b3c7410ecd0826027820883d300fc0f4452d8e8614b2295c7430a550d9e3a283668a631d0c29845298e8614a2297c7430a5d07062bf81c0876315f41d840c9809603222e2c57b0b8904ae026812a825b01340964131809a04c2097c04d025d031e02580c6818b012c06240bd807602f208cc03d023104a602681288b3b15e42ce45a18af216822e1c57b0b8517062bd85c08b7f15ec2df45bd8af616f20f3c03f03cd07be01f81ee83d700fc0f541ed807e07b21e8c04107a10f3e02083ce87ab01041ea43d380820f4a1ebc04107ad0d7e3a2835e86c31d141b043638e8a0d8a1b2c74506c9167e2bc859e8b4715e42d1463d8cae18f2794c74324c93b9602792389d7701048d14eb986da05648e791a09d630e1c2a788e68ee31dc40084ead87f22a3a061c0c31d5a19ec8548f4b030641da756d079215e060c7a840c3a3ba19f43408f790306421a04ec0c3013602743204e0b87de15f41d686d09bff18e4126824b0da2373e24b8499005d28360a08dce934705fc0bc80930179265e1d583ec931b1adc35f873692931ba42fb8736928f0d74320490f8c9e072c12f48e980a2139a473c66d0df61d5a19cc33b06711cfe19d81250631166e37491b50b351cf639e86b30e7d23462b688998a122522441c14d02961cea43bc50709d50ce619c80868ffb1c3430183390e711fb6026804f06391f667948ffd032a41923e7d06b200a065479747cd8a02243a034c03d007e385403445b191ee0dd447d428f8ae619b438188e68407246447b88fb0ae619b438181f9047e382a034c63b0b6221dc3ec929500d224b44aa823f06fa080c46188d30ffa220a101c0410c7a250c36e864b1d7501a631d87d9252a16c443b80410c7a1f34034899f14d20df43f640698c7616c443b87d90f9a4a54034801700ee0a3c1778203128e08e48ec81cb0ca61b8401f90f503f229cc4d192190ffa23448e8428f8c7616c443b87d90f9a18ec94a828f06f62262147c239039615c432986e110ee00f401d8031007e010438e8eb11f62444c3e782a9235a1ff446988710f921f8c46192930b12097c16687510c66087c201828f027e14cc220920508d623a23e7c1cb0472194c370895b066e23443a8839b11960a3445287cf04bd251e1ba8383135d1f362d887cd06f64a5444cc387135d1f6649a80410c7a27a431d85b110ee1f6444c81cb0ae2005c32986e100d201dc177820306e600ec0208239128e46b43fe88d310e21f2446192930b1609943a886330a66110423589b4928f072c8ec8877007e4a944d148e783f216ba44ccdff120921de01d803f1c6e2694496836f11f51f661b985b1008218f43ec865310ee250c49682390dba220c3fe88d311863aea441c03d00760d548d08157128215040bb48778ca60dcc020863d00621c74370887712b625dc473823f055246b42b881cb0ffa234c43887c90fc616242c5825f059a0b4c10f8403051e04fc902487786e6010431e8877133e1fb68d687fd11a6230c3f64877839615c4020863d06e60e3444186e10ca619bc11c88d10ea2232c46188a511a621dc3e788990ffa16242c5825f04ca188c8d685c7086e263423e828d0d39234611c81cb0ae21b84329853324da234415491ad0ffa234c43887c9254e162c1328441137123464c6853b132d) (q (ReplayFast.packedGroup 6 0x2fd2660cb8d0a6615143a9935526ca140466053558ea64d1e1a0924787220e5a91acb8d17e648d49aa87690a8a4d8a91acbf30ea614cc5c692350a8a4d849a39312a46b14cc15886eb068248d417382e502de0e741b2822b048e0a8c035932d2626491c46a885f26d14d4e280935a97e72fcc633534f8dda46e22e1c6e90b854d1e2809352a663187428b52b98dc2194c9984bf391a64d3c9b98bf297eb2fd4642848d25712fce2998b8d25d24aa45f98159047e223445891cf091a0dac59f4bf397e62f64381848d268d4dce4699371871648863b187650d8648829b6c7070ec54d3e469934f26d94dbe048802ea6db4d049748533171a32ec990934726d712346204cbb8e061be465d534187164d043b2534f91a614cc5c68707263a4ba43b184f10716140499f9313269e4da628b854526494d3e4308867109249d498b934ea6cf1c242e25357a4e20a3a469c8d326ae156296bc6e925ad4d9698986ff26324aa495c933917be48ec5de536398664d7e9af924ea6c34d7c28b8423182222ac591535f8ef2236c923535d8e124d0a9abd35718a54d6e3859342995b1da46564cc18a6615149928cc1179a310415586df091a4ce48d24cc197ee321c61a837702b21b7c24686512572474c3788cc106d64d669a18b66a6af234c2ad853326a64d2a9aac76919094d4e5c6870b2686319c59888ab18814d46123839707320d7c1a492090d764b229a6c0dd03554d2e633876918c9330637f86f91981234e2ae855b0aaa234c629531d8e0e4d0a469c5330a8a4c4c992851710c62184433928f24ea21246df93130a662e34469931d26964c849a65349823e13cc262531d8e0e4d0c9a4934f023e1c1426383d9263249ec33a85c506e64c7298cc2ab26314d3e5ef815911194d269a492a98dc22cc2469c849171a0e2c9849323072e0e6493d8231051a475c99f934f16620d041588f3906c208dc123816f05460bac03f80cb03864aa41f8838111a5411627984a891a72b3432982610066312c08f84c5208a3fec8239017209a051410a88d2a69f0a9c370932f18bd4d3695c8bf517b22f7c08f84f324b54d2e38286f919354d2699f9347a5722f329a2c65124d94d0e37583410e754d0631a8f38a67f1c0c3828c96a67b0524094461b90ce1de493a88db2366186c8e548ab891a1bfc15386e7267222ac28b533b83ca1672455c6190c3a22aa99cc6ff10c21de46d188db0c2e472a99bc7150b7d4cd638181f9051e49ce93982f4a66718748d2533186de1d42997c5730e06368a996c7450e161bac1a082b11bfe0b9c0b78364a6570ac41b0532986ee2fda993c24d06c54c962118c02a4df08ec1b6926ea573056415592b8a64704c4276810306c14c8636a86df19094c7e1559262a63b07c4931531b911a201c28d5319854e2c5a98bc11f24b54ae645885190c3e4ae28dbc6eb236d4c5631f827aa627123c2468c6aa623047c382925aa61f0aac1a9530d829a04ba985c22704114c2635986bb260f48843b0530583ca223a82ac2b105cd3dee82a81891ef54afe24592bea6070794980c65f0b454bfe32e83d2a5fb122c25452fb848e0d7a97cc4270a8614ba97bc2b10da14bd619e8086a5e702ec23552f181360322977c2471e7148ce21392328b871c242e152ed8bd61cda975c3a9079d4ba638786750ebd4b9e33080bb08d14b963738da2a47f48fc26252e3901e20d2970c6c90b0d4b562e3873689870efc32686e3091612a4420883b0d9221142c384c30b8e0f642de45c38bd616f42e186251f624b5296fc1b903cd4b762a092db82ce467296cc4270a7e059c29752d78e1217ac39b873909e20d1c26183d90b7a170c31292d5a40e06d42ce52d3874a0faa968c82d10814b3e36b848f09e64ada966c6750e1e103c965c41d0b794b2628485f30e6d4b1e1f5802d240d4b160b880eca58708a490352c18782207403352bf89e6130a95ec40f08221cda2cdc5fd0b350f3632e83cd23714aee1bf82a90eae22a446a52b98ef2204295bc3bf24014ad620e873aa5671ddc45b52b182024abe0a58128a55b08d430452ab848e0d92954c2350c1921d643a8860a54b217c8d2529d89864a6e4248860a53349b428d5297813203228ccc5cb1d5b193475651658e4a1c848b25161a3324582900c5352402493a94ac1e505c94a4e46a928590be493a93ec373072d49b69078750a4d7194c3a852678a8a15b2932c6eb05cd3ae638580810a0e1cf475c873aa4af0264889525381320312928c7070ebd492e278873ca487161c254884310f148f607280c6a3331c8c8cc523b891e14e491cc4230a2d48ce29f8528a44b18cc3af5217845607ba90ac2330c11482614c8295010d480625491fd907e21828fdc02b025147de3bc91a4a3e7040409447e18f021f84149449989ce139424c8128a3e3154424a8528a35308cc75cc6e90c113ab61df85869c6f192c3a84dcd847e0d62692c2330c1933ee07180c691c70e941f748e18ab61d7a2d8c1432409080e2d8820291a7012475648c780663492460c64f24d522fe2a2856691770dec8d448b984763ae204ec04b013922ce2418dcc91630ddc93e46078e86181a457c03f23e5166e2bc859a915b1d0492b473f8e161cfa453c65b1c6d229615b8cfa90ef1c2c43b489f8cd24892447c661246522361ba9216899313248fb45878ae2) (ReplayFast.packedGroup 6 0x15e42bf8e5e99a337cc6f8843d19a152b62c28d86a957036c3f054a9809201146a454a78d7e1b2c2bd857d07da13aaa52d4a50e421c8c6fa54a59bf21c9473054a38c421472a50c5790afe08bc0f5549fa3fa12b2921c64d077e490aa4ecd87094a3632a4dc29d0d3152662bc857d07a5525e4368780a92b15ec2be84cf07dd524e14b82350d2952462e4948f9b6234c41648df8a91b15e42bd807100de1822a45ce570d0237a2a44c6010d2525e635f86b7083625e295ec6bf0d6e4af272fc22d03d539367268e5f097a3552a43c225040952162bc857b2907020c0408608a903219c93a835282c305940b0802ea6771bb499d47858f0a13daa3fc7810ff24792a3ec2ed28e651ee32f91b8a8f3103c2865477874a0f4a40cc81910ad138e26e84e30da151d611382069f3305247cc5473836a079aa38c2bd04960d7aa37c5c5258616f2a36c5a3045e46e2a35c65d0796168aa34c66104f9519e3839456a8cb03ac1cc546381ce03ac233546182ce150c8ce453f884e14fc296522f8d9e48ba303c63f04960934303545f877e50eaa2ec12909cd516e11681eea8b300a40f553638d36070c9b15345a47614e49a2519ba3361cf4284850b0d3b4a0c34dc69d0c4a1a6a8cdc4850abe120c8e6873c99d3196467445218d9e1484292919b06cd515e1c58760a8ab052c09754538aa64db2a28c38b26d948be298842d245d513e24a84e49a071e0c68140ff8aa203faa26c5512465512e15a80fd05d551262f486710d25511e3399064a88b1c8425454438aaa4ba2a20c8a30f6550fe280873aa87b1b24431543b8b0e110ca1cc82f10f146d61eb841723691a8e2a9875e8d3f08bc0f744c58d461a7c35086d31b7e212417b84c5063e13c439d5437855e1b42a1ac23b06a150ce1178608a863079432f8276a85f045c19f82e2a85b0ad408a82e6a8570acc17251a38766468a99dc65f267550a614781f9110e1fc417d54278c0601a4043542582060414a11c72f0e561b42a10c2c90399507e096941d820a040c36853678c4a18cc233446d8c124d9c307446188da18ac232445388c2114c320541b857a092c1b25419821e0c8ca0bc7f90f354ff61fb83a102224ff41e05415806603643ba54138b1a115c1e854118b660fb22dbc5b709aa0fbaa07d3d70efd5036316863f08d11a1634586850c810f1e4be881501560f1c128858103dd502e16d8118a813195c30554078ac21a62a02c6ed0b45500e1e0881d0f25500620883f0a7ff18943198468a7fb20743ce53fb8b9232629fcc7350c194fde1fe8782a7830abc9e0445b8e261d8a18dc44f08b61902189c31b0d860c4a9fac021010d4fce1eb83cf0a1a00842ff8898a7e349c43d953ef85760ad41a553ed85660ae41a553bd81c24ef29f5c3a5079d4fa62ca83d2a7cf041c36853e581ca03129f1c72b0c1e11f424283d1004248c29f0c1b903d54f7e2c981eaa7b7017c03283f527b54f760878009014d4f6e1e983cf0b0210c40e787b90f1e02b2182c30505fa1b429ecc0f302214f5e3cb81109d774f541e84591874a164475d83d108fa183a9eac3ed0bd2121a9e9c1d10f6b07ec3df87b4a7a31ef43cd53cf85e206bc0fd53cd8b220f4a9e5c0912793038406253c78d9a1afc18c53c5845607aa9e1c22d03d14f063868314a46301049184a8f880a037454753bf8b2a0f5a9dec09101794eee24a84e8917b213445e53b9855647129dbc0d1019e42a29dac0dd01a63c827d9c035007200dc7d953b39c8e37242d58e60a763128c08853af860204ba2f3c78110da179a9d6c48f091631d29d5d3ab16d21b9c64453ab8db21b6c5a148e38816238a9d4c1af03994e8613781e8995b34c41658db091a715044694bf3996e4b5c65e48d391a64e846578bf307120e5c19b8caca74f0e1c9d2c66f0ead4e8e0ca8f26859f1f9416753a191a64e7e2a98c52a73b0a9c997539b8dfa1d5a1b0c2b707120d829cbc38b272d4e662459348a4d71b7c935539786c20d8c36186350ec14e563269354a7271e443cc5391884611229bfc70d26fd4e3e06c8479106602aa9c6c10102554e2e15382f6a4cb0cc49325389847e468296ac4f125a94dfe375937ea41719bc9055387856e0e241af5375883a183a9b5c1cb0dca162291ac2a71b45234e46992350a664dd291ac50f17e60e2415b853306c2055c91a536587124e129adc36b235949961579264a6970e24954c32b072d234e2878bf311a615642ad93870a6615149a587190ef22334433927510c61b2419b935b0e761cf495486e90b8e4e240ac936526d54e265ec8bbd1d5a2fb29c3c50f17e60adc1c492fb0ef223342998397066e0cac56692b916ce1da45b25385866e0e5a9b1c5c70b11234e9b182ef0a1e234a9c1c2b904094e061bd823f23654dfe198873aa6d71d449b5865105522c8a9bec6150ea14dee157833105c94da637686d0a6c74d8c9b4537985524dde0ac8356a6d314cc5c6838d26ea1de4466886724ea0e5c19b832b264215149b487510c2a19445de837b23414dd691a937382b22f329b5c7510c2a19441ab8bbca6d32f349b2c36b16614d8e5c69307871e0adc3899306a6c3123428c5355877e162a94ac1e505d548d69b585188c370aac1bb861a998307e493146b18fe21ac25f9cbf318a52fd6376929497e748d45c68bf30dfe14cc3b48cc12642)))) (q (q (ReplayFast.packedGroup 6 0x133c218845f1f123e142dc90150b2240741408ef901ca02722c8d2d31f0a1c541d28051008208cc23282490b2203f401744cf88a2133c7f044d58466471a267c3a507ea0f4426780ae889b02bc1d283f5089a53ec267d3d501ca132e7fc81831df111462288e8d099e3e2405a951888af028404f8640816b0fd41d280af1a86351405a8457207a10248219413282203ec807805100821134320809f005e06b41228465203a095c1d280b527b6403a22bc0fb074a01440208151079e51dc26a83eb0232113422b84cb0dda167436894110566559432045b78322494c77c44cf88a20434057951908aa05fa232c0eb04661a44151445f80a2018cab387990f2254ec77c80e529b5114605781e388b254620dfd04102fb064477c40afaa3205f422f83a507ea40ec202903d080e410c9e685b7016a01440208d451a8651dc0578f8902a203f408c80b9016648c401794dd285502be7fc83f528ee40ec202903d074a05f422f8451080e410c9e685b7016a403c02880411a8a350c23284cb099e1b440df82c92052537439a815327da4fbc8ef80af005d06fe82085812076101c821806300ca06fc0f194df03a240540d685979f6208120f1c06307ea35146a187bb0f32043c0c880ef03c63be20dfc0511a8a350c2dc85b3202a025432094df037e1eec017879901de043a232c3f528ee16042039043080a40f405a900f00c6017ca8e88e3205216e4164901529be1edca84417d8a8a05f20f1c051282219040df809b005d05f61d283f52076101481e840720864f342db8051008235146a1846525a610a426586d102fe054407e8119017f0acc01740b5874a02d481d840727d2410a05ad569074a014402083f51a8a350c2cb93eb08aa1134a3b93e90b32410c204903d09aa4b4c7c284cb0da206e405a802f01fa4f9c0be40b5816a48f477c40b58046350c6a29043081240f426586d103720fd405f80b5013e19042dd8671202a078cab5827b01d6140c16e41e38102078c08c817eaad70a0480e936981d60a8a05ac0b5014618d42df947304464da4903459788ae165c1e853eb87ea4faaab4c3a507ea0f3c9f484592086101c81d5567a7b204447f080ef2acb027c017556381d205faab0c651084614e4221555f87fe128421d881990320f02aaec71119b54bde3a292f6a3d74aac8f5955b82c6057c915555981c6027297ec53b25f9555e15782e4aaab1ae4360873a89cb15f42bd86cb0d7e1394aa9c40d07d95546627854b18ad0a263348288aa9f0ac48db554d8bda1cf2aa5c2b707124bea97fd2ff08d1119623284690cba51daaa4c4950aae14a28fcc32b23f102d605a82490145551e80584db0da155160a583010251550e930954190ae13eaa9fc45901794f9e08493e6aa7b10fca9dc08b019a02a2a9cc65d0b3954de2019260aa6b00e41ff9260aa67103c04355318e5a1ccc07e552f904e019aa96c10102e94ace046951684ff4acc394427584ea18b413f552b8b2a182a40cc81909ed54a60a987350695549e2dc8206aa4b16e4a91c41107d9548620b83d2aa3f079ca3d81eaaa3b054c39a841d0a19546e20883eaa7af052c25a812e89f313e49eb8852a6d30abc9b45519874a102c1e7551781b210f40545515811a02a21eec3f907b9544e11a8086aa231c4c3b0550f8bee195c34a550da83a04aaa85c40f07d554263d381aaaa0f13041ee550581f204aaa81c22f23bd4fde02493f6aa03005400e808685bb004c00d808685ab0b7416a86d0a9ff0fe423a53dd92fa4f72a0bc13f058e4794a0b8112a9fb003c0048441280602a2a7dc3a707a153e620c84cf07d553de22e83cea9eb0b540f542df846a182a16bc11905ae0b7c36844d5874a13541f54097827a4f6204ac095012e1902a79c4d329d553c601a81ab0f4e1ea43cb8783000a0442a77c59507a14fa620b93e8a8e7088ca39540f806a503aa76c08b087a02aaa4dc65b293553ae0a6938ca7fb129c9fe444f81d2113c04b80bca4bb016c02e8725064e497469f426781e60b24087425d84ba185413354e98b260bb2a73c04707fa16ac3c087c503f55396040808507a600ac08c54e3805a00a41e980830231215607981410946044442a84f689b7136c082812aa9c3040489654df841e06bc0e854dd846a08b42ce40019046498400083dca9b7026c06254d988164b4a8e3c0eb238d535e01c840124c1535625e8d56a9a71624a68c87310fd533e04c922aa99b0efc7214d9d866237ca68ec04d009e4f1a68ccd1d1b3a37b41658d18a997033c68254c98cfe362aa62cd110282363263bc5cd18ed31ee163813f021d30ce2bd94c518f60efc61994c78b9230baa62c5d30b9630b41df8c7ea97f15e42bd8b5716b617345ac54bba976390c1ff8e569b5352fc6d48db0a7530b2c9d454c3828a04f469554c1807e00ec13e53fb81aa326e04680a6992715e42bf93c496cb15e42bd8c9b27f6324a5b0cb6516c13476a608d1d058a344aa60c2c705923682a5fc21b042a3662a5ec039006e369aa5dc407080638ea519c1af1465337606a80dd19b952e63c1877f0f1e4f763cb93dca96f0b6c6f954b5808e010c67954b381220312a58d4b11bd208446e854b1843e08546d95495881e5252a57c0f31419397e1408d0c98f715e42bd8c85181f31ec2e48c80981b304c60785cb18192d962e48b649be7) (ReplayFast.packedGroup 6 0x4022a93c2452a4d56b6315863f04f956ae9e5817aaaef55dc0b555a9807e00ec13a55a182d603ec0bf453f8aa614fa2ced4052b421672ad3c3a92b41569623d83d2ab474c0c99d95a1882e0f3aacfc02b02d54a569f3816aa46b1bb494a50ab8df248d2746c5731d193d368558f4d0312408aacec0e70179566e17182e704561bb40f4521fa43e564aaccc1d904f9551680181a31e5943b67928ff90346431a818c1012a893d9e7979005034643b20dfc1bf031a06247b342b5856a42ec7fb81a31e450ad615a903103223bdaacbc545245f02ec0bf4ea99f063e9c0d18ee09d0f3aa473681a31d0d181e303922f06c946c637691b0ab2b15cc3818e8d83f23a32ac9c48d2b254746364882d23a1564e211851cab2318cc231558f882a0f4aac6c17f01ce268a7b2cf65218a062481f51b18cba46e48d8859cab17077401743a7874e0f3aac4c6e90bd6170cac3c59d0b42102c1d2865d079d56160a88118ab07089c10252cb8a1a51e49655581a43e1472abfc14d025555f62e68cb4aaf7123428e43af875e127aa36c3cf28da18348dc557988c211a4020922caaef009c24f43678c0e48bc1b351b183ba46c2abac5a328da079aab9c29b2ae3196c34c47ef847e0aac0fc82f5050e48343f7556f86ee2e6204dd2970192026c1b2556da75e04bc0a482e6aad70aac0ac848f1bae4c3aab4c1c32ac9559e37986ff172d559632586dd0b11555e2a0952b02c214ac296849d2a7f10b4017552b893610ac2945529805a0eb47ac552783b20702a84c57b143248aaa06c2b12555468e23e80bb281a11848d1888ea3ab11fc8ea55058cb6091c13b49c383f2270ca7354f9846a183aa7bc239121d53d63838760a4e707e493994f18b960a3aa26c49528994f163309469278a09ea94cc4230a724a62a77c66f047e0df4451880310c60d64357851ca9a719142e494d329cd4a262419288a9db1c0c0fc927329cf1724147543585520da4a1a54db863e0e5263bc5d318ed238e11988e2a92704f4a7854278c02509a9f9c41527e50a4e02082929033100440c44f9828213e2a14c21529cd0b5e0a782d6800301240005419827e5062547c145151d4d2638293489bff1d146ff4e0b80a2382a909c423242505f6204817ca5fb1b7c97e53998e0650a295bc705273148062469200a2cb1b8c95b5161a2ca458275cc0831d7122be11188aea69f0aac9a74f598cea3d6205ac13f016951de195955684cf04fc133546b81a653b29d4c20f2751512632d9492a8430864a1053f9846a4fe2469c54711a54b2638492c88c37153430d43a38aea0e8a0d9c57703651e1e2bb8786a857105428644d9829a1362406c22f10190f0611783c0a827106ca095411882250429efc22f27bd502e11694f4a7eb0524a8253ef846a54a29f6c41729dd4fae1149526a7c71054a7b53db829e502a9e0c33127814f5632b9448a79b105c9e653a184564e829dbc0d3276d4ed606f93b4a75f052c9d748a58e1a2292264c3a909914efe2059476a7631054a4c53038dda4c0a4cbc40d132d18ee314863a9f9b06d47e64f35807e3cd29a7c23b06f20d427acc70f28dd0ad60c4818d1eb102fe15a80bea4ff48b493f815f06c94b4e383906a879b17e41e642498dda0794447946b0492091401782b5022a0baa943d5190b79471e1c588aca07b46fc3ab5039855e0cac5fa50378bee1ba43aa501d8e2e171280ac16d01d93ec611892869f0b08ac0f34ebb88361a44119860e89b313640964e8d91521fac17a4d45880a037c3ba4d4388321432471d2830c19203620b952a8fbf079c9a781e88b6f06bc0e745918dd21672289c0e524a5133e28084e688a3105c9df43c18b2a07aa149c47d090a4fd41e741d381e605049d8417d8442051c3c1409d894234fa003c039102e1e0c00383c080c7018c81b83ff080240ec81e809d1fc2157c7fc90410b6e018c81b83ff2076100481e8ff90abe4104072817c816b0b24089409d80c640dc200903d07fe02d2031c0631fc2027481c83fb207a0fe405ad03b0abe3fe40c39040815f00841e94063813a40e41fe904307f240ec1fd903d008201941fa8d451a863fe405a8f8901f6054408c816d05863a34149900f015e160403187a70f6e074ca6f8257202a4074027822924ed018e031844d80be06aa057cd431a8a0fd404e903907f640f41fc903b07fa410c05a8f8901f6054408c8293201e05b47468ff900c6017c1eb8431015e0b864be9508852705442ca822f27d20b6417093e307521b4205ac09d20720fe481d8ff900c6017c03283f5016a024c074845908be0944226901d03561eac3ef82930cf2121a226c09d20720fe481d80b508b203a41fe904307ea1a4424340b5813a40e41fc903b07f640f42b0810d02fd02be22880ac813b0fd41d280af013a0f3c22c84551d1a40fc2268fe1016a3e24251903d29f2410423f85b71ff111361fa80af02ae1132228c25104ae119480e444d874a0f3c22a845902f5027605783a500be11447f0809d2086102481e94f92082078c746808d27d610c422a903f0a2602a43c9880d0a7902761fa8f850b72405404e8025074a02bca09941108a23f846a28d43089a19041228465203a0a049f28ef888bf03a4a9f409d87ea0e94057809d1d1a03a422c8eba813b0fd41d280af282650442288fe1008235146a1844d0c82)) (q (ReplayFast.packedGroup 6 0x122c36c86f90556293457492b70492211cb318ca2ad7f15a4b4496852cde11fc04095b12d7b0a8c1ce56bb8ad25a24b59c0832d65561e7e69586ad7319ccab956b784560e72968d2d108915ad6246848b191d5ace03d8486a36707e48d994f0ab9b1d047ac85c5005a00940dd95cca49329345258c1f15d24824924428b8ef60a2ab58c5cd27e15abe22196ad88de15aab55c37706b1392e1558e4aad531554a2356a78ad61c44273840d092d5a96023804505f55a8e06781aaad4300acb15569f8c6611aab4ec66f047e228ab4dc6d705560c840e5943506d25986b308800ab23196423e841d082a56446745699810e0d2c05b81e504e94a4e9498756ad2f0cfc92356958c36146a970c33f25111ece3d9872125c15a4eab986950be24a22b48c5412d0a491ab47c075022e5632b42d68902a6159ab41c5510a825a14b41568d8c5618cc34a568b80fa01ec1a556898ace350c2b4568784d209c4320477d8efa098ab42c0eb0ad15a0ea2685510a82159c2b484ff090d5a061c88398acff171c34d567d87220e52b3dd1ff073959e607d9584acef11f434d5675872249520f9c1f31a054fc62b993f1051d59ce27f9282ace317bc38a867107ce16f2b37c5452cdb11f42b455cf8ae20efcae7566b822e0552b34c0b3085211a2274c71509d153460a4812ca7170c849c552858a964a14423459d8dda1672a22c23f06a1098611c829104c14666a7894d123314c5e36c9444a33b1be4279854b262d05de0b38177233a59a40bd801b00d6503405e566982ce05dc0bc919d2cbf0074b2f55c382ce05dc0bd919d00d602f21acc2ab02b25944ae1835889030a6c92686350901599e32d869486a349a41a8526f86da49bc934d2690ea148a63389228accb152c6eb44818cb60a6c34a9573083612041ce56638ae222a224ec13109da1272b30c7e5059956e636c95b8acbf01b408c565d82ce4e5ab2dc23123e9596603d82a2acaf1534b2b4481867e0cf4941808709021a62b2bd3390a310b3e16788c886c7059c2978362acab096c9c85449845a488ca24565383f220046df82f4a66323244618da310ba4cc2b1ed41d0261528e37c81f9051e1c8c17a537d8ffe1ddc9be8350955f2234557828ea453195cb1e4359a9460d628ccc6d9233146ce914828a9baf0ddc155848d02b2594428f861d8c4218746eb91b2aca30ddc15581592b69593e79a83189c37386c487564d85520b4aa6dc28d29b538860e5936b1c420b4ab25c54d2c934a4c9d356479b4659164308516a3fb12b48fe8516a6ab19349aa8ead0386171c9118694a88b0efca228eacac873cd41895641a38221c2b1fc2af06560c52ae0c159270256d440095c10a3d58f62f486948a5b0db4296926aa343056429b91a1100a49d43bc88cf2c771d44309957aac7318d413d56378cae46e2a9fd52b2a7e14a2b1ac65b04f558ce0b38360ac630aa411f8356a8ff0874a3f562f822e0b8ab16c0f328314dde8e09376ac5705e40bf809302d558a635b85791e6a0b92b13c713071a336a9c4c37b271158960b392aa885718fc215842d298200bab11c70f250d48962ab94468a5b49a4940452b8a5614b43609224abef0aacac5d2b7091657dc423459dab161672aa4d5490c664192297c63f0a5d588601f803d05d5587e853901f03123d22943c671250d225e2b9866d03f2225a43ac875249d4a1e2f492872371587642f9330abef1ffcafb561b8e2e245a055c08b019a02aab0cc6b909dd125e27484e7092e0fb2b0bc0bb02f5585622b816aac27151c97450658aae4192afbd5f7115143367b69049031243328f5c2b1048e47ac44781d924fd5846086815702f1583e0ac9592ac1b56b4235432f855e045c19782e6ac1719d42de5609882a0f5ab03c159243d562e020803f0b451676ac5859ca2cb12348b2449d893a4be2adcc48b2b71581674f90c3087a4302b01c14f023158060b3817a9bff1c646ff4dcf80a2373c271810aabff14ec29b8c22abfb11a4ad2d5a508d557ee31b86d0a38b0aac36f91c4abf31b7c24595beabef187c3568350a38b122c8e253bb8a021c2c9dd4177807600f40bb55f58a6e4d82abdc5372af557ce0958316abe31ba4aba55ef85620d92af6c4070f0557ae2009542abd32bbc2e48af2abcf1c242de55d3877e574a3e1c7c303f557963dc878f1935471638291c4abc7013c02885c4a7731be49dc44478846111aaf0c1f9113d577e4198474abbb06d410255db8cbe167aaecc54102ce03faaebc0f3021d20d601a80390961205e41a8817078556fe2b995be858300ac01682c0abab220414755d389624e4408680a502e94dee375937aa1d312948745439a8724e42ae8c32f022e04940aa55cf8952210c40855cd885e1902ae5c8af05c5572624a86d0a72314d49c854dd8dda4c0c99d81e5246a2fd4a6e841704ea02dc8fa55c7805a0f2caba43558a3a18841aa504589164112764cec908763b12ae2c0830102183aae1c8010a3a570630e8da2ab7f1c046d155bd850e48a42d754698a8a02ecad89468aa4f0acca93521f891a19a411f86492b26487c35286ad2b6956ee33a870f0b7d56e627984acab6f03ec08c55b590c2219c6d192750c3e0d62ad9c415079d564e29a9592ab63045cacb55af82b2487e29a8423243d51a6330863527fe51a4a6081df23a943c68788f330346) (q (ReplayFast.packedGroup 6 0x39a263fc38b261131e65d6824917e131de63c8c850b9631fa607cc77181d4dae2aa936aab370e7419b8390ab1719cca90c7070d4549e63749278aa270cdc1c68396aa1f1cd41ce425384a6112293cc6730e0e49e2a4bd4970bc95126927943d1c6150e620783eea85f0a6cb1a52798cae17dca8789490b361a4c93c8738a53f196c94f529588ae4a52a05c02302554fe604c816aa777106ca8953b9866e1c3439d5395854e1b9c454536b8a025a9a0ddc2250376481a519c20f14654d2639984cd0da14b8665183bf28714ade27884a52d5d34ee69d93fa86b319641ac524781e2503a859c42311450a5e14b9448a0571b34b144ead8cba571a718c6e32729389e2a893ba99471b8c7564b4f8c9e4daa5a2c41d27f12b9e0dc940a95cb193c9b581cb1c4d2b7632c869494fb172c65b4a53877e4bf23d9c2ab2ca6392a291c5530c4a18ac1e4c6a30d8214a2124c2490e3a0f2429185410aa6159caa496852d1201d403d81510f66244e1ce829b13451ece2a985412a925aea291c3c90db2148cb5487b314fa244c1bb8a530a7647149378adc94a7294c489c7b30a460f2436c86f905561844489854706e6422a53ec7b30a461b64155925506e6244c529853b0ca25112529c24917fd244e36c848d0a6e4ee23d9c3c90a465aa433982490df20aac3a7836b06da1ecc6518a8d157624444898add06ea08fc245849d15ca195c3768a3f051a294cb118ae694a757e433681f90fae0a1a51fc39d0d320cf497047b386d60f2429186732d5209241a682ef0cb60a6cab98695073a120c242823519461ecc2bd870f25d25734af1855d07d647d4b5047b3863e148c1e486730536196c34a82352ae6120c92a83732d521b6437c871d0c1628fc5a28b4f0ae61eca51fc483067e0a4c98145238df21b643b68a4d18a5113e29b853b183d0f261248769079214ec60343c98ed20bbc1a68a3f06ee0f241c892550a82092436c86f914a6194422785231c620db49238ae3063e1eca227c2ef069a0e4492a8541055615448f880ff0ace15a4227815709fe12141cc829f14fa1d4446191c106ee0d4a53ec34d06da491c0bf892723e9148e1558351238a148a529d26f158128fe36c86f9149a1da462b43c98eda092436c87690df20d341778c350a760f24657854106ea0e44718839707320c7cb4187b319390f263b4876d049230d429d8a7914fa1b6437c871d05560d34177848d093a32dc1ba93b906d60db45b383c915e920462a086330a511ece155848b023e0bda291c23b15c5127636c85712b9e0efc32687b287930794a1795a326060f24904967d067a5a62124c24906d6127436c86f90556148cb54966f0a8e154c5298611891a14dc99887510c22184c6d188612349148e2a2876d04920dac24e83210db21be438e8a4d0a4640ac2a388110aa628fa815c5672d0a15a4b44923d029a0ad27aac54501761984acb817b01f658526ebc70f2c1512761bb8dd705de0d341c892550a8a11f42b695910cb259a4651824906421c7495b944d093a143406481531eaa42cc0c4902aa56f1da41558aed26b65a6c4018801194e49c46df93d5294632aa6ebc76d0ed2319a651c6d90df2293624685372d55109623e846908c24ffc212952119d10d6623e869884931b6412483590a6e1db43a78ca30a46293440885472cde2cc2651c76904920d6429b874f0eda2d545b3944d2cde2d342a3881086b30924299871d0a6e1db43a783590a465afc2a3855314a7311c408c3770db21be4afb4523a89a1206b548c5286b31b643b486f90e3a0aac1a682ef06b25134b488547249232741bb958a86b332bc52a8a5308fa5a5c2b683912b224a0c1cc424984920d6424586d90df21204291867308fa59bcab985532d5649bc54645238e3a15142408359096a1db4124848b0db21be493796ab15222d442a995972d1205442b344818a8a09241ac84b50ed21c741a682ef0eda2d9c23e856d2b2214340a9924684930d6425a871d069a151440896bf0a46151c2a98dd70eda1b64240926f04910bde35882f6902315141ac84b50e3a0d341778ca31022492623e856d2b225a5c2864811896a122c3b685450db21da437c871d05560d341778811195d328e24083589023127408f8d4f10222134b4885472691120624586d90df25aaa1acc3590ed212045a686d90df2328c52644818eda1204b548b308903513436c87690df2328c5aa43598db21da437c871d069a15141ac876d09025afc2a38553147e375e339847d0cb255cc67486990ada1074a8e850d02a258ac0bc8029020e566a51fcdd7191512061558a3f148232742408ae306ea11fe11f865306da0d421acc54508621b64a2683590e225aa42aa875f0ec615a42b386250c6a0dcc23d85030eda11fc246924924df194c937447f8c6a189421886f927720db4b55924886b351342a287690eda0d642468a5514a632bc23e8659090259bcb34856d15da134c1b680c91ec90d663b685450db21da41ac966f0ad2159cb318a7d14f211fc23d8503063e021c1cb839d06e60a5495b93b886b31db4a2686d90ed21be41a6852306ee0d649dc8a55195e0db42408aecacc71514b3785690ace29f453c847f08f6140c043833d073a453c14a92b786da2bd2651c48d2d552d1e2a99232949b1be41558b450aa64ba4919966f168e1224b588b488493) (ReplayFast.packedGroup 6 0x2e7c391832b22b157de9658c44ab97570c5d581690b964b2cae5867118c5572eae185c719d1489e9069226ab8705a45d585d326ab4b2c63352bf8dee4afa924c54123e1130e27986f70985302e3918ec48dd7302c9658c1502d24d545e089d113a61bac36986b30eda30d411f837b02ee0a7c14d8ac106da468461185412d1e49249448b8098171acc33a935502d2302cae186a3177609249b18b7eab8705a460593550eda4ba493d8547176e2a661b9853702d2092445c838d171a294454c4c0b8cea4d540b486d30d662ee435192e924f6302c2a3855506e60e346048b7d27371bdc24782ab2b814d8e1c6927a8a5f14cc60a852f2bfd4d5697c92fda596301a97cc38b24f54b2e3b48168a547099406b825e96df2dac29d8b6ea49319c414f968f25124b2c2b65219a49e4594431872123471b24651503d8d7232327aac3930d3532362a0852f82ce14bcaf74be1828606ac92f832282ef0e740bb839897031544b114abf8ce2196cad49692895b1bb437586bb0d721acc32c92f9289a1094b57816d2b964922129c32b073905a637581692d7631a20b4c4ad02d2094c37586b9159e2afc2a392330a9a315255fc6eb047219bc62186d3070e472c9d38b8f0dfa4d2c6268bcf289a0db48d08c54939b1aec359832b06320e74027928284a705a47aa86ed207905a6b4882531006210443188cb02d22732528c6ed0dd61ae435b86b50d66196c14d95a9073a0b5419e833f2d42488c94484830d2a578c30549cd8d721bac7aa86b70d6a1acc56789fd13f6468a460c29b24aa0e740bbc32b072105a65d5864b1eaa1bac3698169090612144e6817711822afc60241778dd615040bb8bce939b09441b6823b24321d44299853b139e27345c089a30656045c95141699756192c37586d302d25b143a8416984a21bac1b681690a665b0429d8bbf02ee30820b4c1692c4615ac46084f12c2105a65d586eb191a23042a8816917c21504278856c82d31aec35c81690a82570a460c6eb18a9094e256882d0d922eac32585710dd61ae44608a51077e38c497e8253070e19bc4518421084631542a0852923e2151c9cd8c4ca5fb1b4c5d58f550d9230f43758ace987b196c14d935484a718841294a518dd63012460c6eb2d8912b65d5864b1eaa1bac36988d911aa467c364882d0eee12b4237847d11821d44b628c4291831bac3a78c431756192c7aa86eb0da630141df8e311182112c0e18acf014a229a256c8d911aa217c46b883f2bee1d3c52896911eaa151436486eb0da65abcb378c3d09e2151c2568c5494a3236446a95f70d922eac3258f550ae21bac3698a5118265afc9b18c7315b2108c33791a78472469a55fc54d249d294646c88d52bee1d3c42f88d7107e1b245d5864b1eaa1bac3699363157e150452892fd0ad532362a386eb19194bf62a386eb18aa32369278c0494a31b4c3758bab1eaa192c9b18abf0a8213c4b088a4f14a230841df8ca325fa171c646869b0a0659cab08cbab0dd61b4c24684a9077e301255fc5690ada151c2788abf2d8612b624695f52c2212b2b61ca4f18420efc65184b30b8e0434ac6869a957f05dc2a88be106da2afc5298ae097c32efc5298be0abef1ddc94786c91756192c37586d30ea214ccb6195f72d225b1629d8c04abef1bb47aa8659084a02e405290f5207a5aec5d5864b0dd65abcb378c3d2b222bac528823904c61564146850325eb4bd41ce536385364d8cb5051a3853657dc51f4c3dad762eac3258f550dda1bac36986bb0d721acc32c92d925f248cca2691a32d5e109492494f302da0cac61e56bf9eaa1bac5118a250d721adc35a86b325ba2f6c1b68ad9053657dcb5f56c38dd614dc62156c18a6e14e46094a3f8cb628fab5fc65b144a288c51fc29b147d5aee7aa86b32d621acc7aa86730d461bac62a8f552c4e5aea8d1c54523455aee7aa96a90dd61b4c6218c4d179e59945c756b18716336ab57c47d24cd59963829664ad4f12341df853509615a8632d92230d31150e2a18462ad37108c29a848d0c9a0efc2b89449249e459443188610d9220b4451883f19461124221866b0962086c20380d90282525a7aacf550ed61bac632565388de588e2a085689eab1bac62196232ca61ae45a38c550a6e27f436986b70d6a5a6c1c5838d179e2e3c9378f55159d5a6e37586b32c46310cb2986b9168e315436987630ec249ec2aa863518c2313479c8701179e29349548b8ead330e349545653aca65a42b4bc0eb090d5a463758c42acc7152c91d5653aca61bac62a88112c45594eb1186eb18ca2eac375965310c61b24416960b1809594e5d586b30dd63014b1a924f0a8e1d8c1c58bceac6b0564b14d59310c61b24416960aac471bac63456158a76328c4d08750aba71234ae9560b877e328c33d9560abef0e7416a9222ab970caca758c3dab960c625d5c6eb0dda316c5d586ed187947ae33091eaa8d31a3432051eba8d247aaae6c035007212caae1d2d92b850ab61568010872b08941ca4bab97561bb43b48c5c9eab51a47aa55c786da46825d5c6ed0d662eac3b0838b071a2e2c1248bc8975718d4ae3875d1e7219cc37692a91755571e37686730d664d043b1838d17571db45d5476787163ce431a8766a07b151405d8661084939a633986a290231ae4359855310221a8a5d5cbed04922eaa642c549207a))))) (q (q (q (ReplayFast.packedGroup 6 0xc7c19b832b18ca2d9c36b85cb06d20aa45725533aa3618e49c38bf70af232dc2bd8cbd0d7e1b3414a8ee5062a58fc19b8b6718ca0dac2e58e24aa3715ec2bc8605066e540e2bd85790c0a1afc35b839d29e31cec20e9214a9bb529463254cf8202533aa37c15702b232bc2a08f28a87f1afc2bc857b0d6e181411492b4a77f107430452b5a56a18229d6c27715e9397e72f8dd0a73f0b1c164910ea7371c641c78762a6e718e49c353558d324d3e20d8446a6832da45ae85cb16c54cf66438c890ba631f2993c76d16d14c7e3b4876b18c91f2e3e587d4840300b410083ec859f0b3c3a852fd8c02180c04352f58e2212548fc52e58b922f2a965c06d00e2143295bc6750e1e578a94ec5ed2bcd469e32991a6a4b700fca815259844e481a8fcc04d00a213ba8fbc9f713ea00ba8e3cc670a9e312a8e2c1e524294616385943e8da71ba42f586d2a2db0bc40fd516b81f24cf28abc0512a65440e0a5938ca08b45b47e484a522e940f63368944a06b201430991f6a03b08c41514fc786f247123b1c5550ec53e261bb931e9ea7154caab4ee7818a494c9934de783063dba646d1a311b131fe20683ee989f0aa43708350987b1bf42a7875691371d0cafd85308f67080480e47ad8e061eca225c48d25c9111622586130889111e2bd85790c150a263288539088d030606a814303561e9c3d487ad12fa1fd444d80a70652030410e82890edd2eae92f81aa9533232c3648b4e94a30db49a74a33a4f60812143c669051e07e433e8286939b17142df83ab2a3525161ba8e4b03f2379c14348b585524d6c1b586e12cc121fe11781e8909f226c3c0484b9f12062477348459eba42fc0c49034907b3d4c0c490288fe321748cf851b0a32186435387568ef719cc8e34767812600ba376c7432b911bae0b4803f007a0ba2369c70f0cea375cac385be8b0f0e3422d452f8cbe5372261c38d23f106c67e384a722d505a636981b10d6605a42c386f70a5e13cc3b686eb0986589c1c691f90ec6046c2a3925b108e217c9b995f48dd706c43599627071a4e7c3b146d383621acc29781690eda1bb412486d30dd639a42a9876717991b4e297853702d21bb4124876d1756161c08f854b233a48644258847109e2114364883d0fe222d4adc810d0ef61b4c2618bcc8ef70c7c391956905c51b4e35981b119b60dcc33981690b0e1bdc29784f317561b4c17c872903e2171c2e58ce90b7e3002376c1690eda06c43598b8d2d6206c435981690eda2e347348b8903621acc0b4876d171a41ac2a38bab0a5e48645b6852f0a6e06c43598b8d20d6151c66d83730ce622e454c835905362a6a375cc532d622f1a2c3c6eb0b0e14bc0d8816918fe2f141248b868dd7161c29781b102d21db4b5486eb171a09245e646eb836215549a045d9808e28ca2c3c1b1071a06c40b486b30ec6155466d876d18950ef61de85d90b0d176e33992588b7b1984b064543891e056428f452f898606c40b486d30d6614bc66d8e692d5241acb1383730a8e2f0c61d8c3927362e12297c1690eda3102261cc7f036112b69ab886283634b2c62286d302d22eac25683bf0a7606c465188791086411441785bd0c964b2c62785db0aa247c42109653088512b60b4876d2596319c26186eb25961ae452884ad178214bc2a144ad8b7a1bb4b3786592d5e12b43bd84250ab214dc9e584d31ec9130e375874f098629442a1887f0ef716f496586ed2cde1964b5790f5084a564405c84ad14aa1564281877a895b29442de86b9191a12b243fc50f098629443a786eb0b7a4b2c37685432cde1964b5790f50ab21094ac88503017228143bdd28325e9150e9658bc12696150a375c1690eda4b2c633816904920d342de92cb14a24bf4b3796af21ea12b40bb85592b22140c2699283139a262a2dec1690eda4b2c36985450dd616f461a8bc104922e0c2a092a9184629441b98ac10476571a2dec5410da62eac0b492cb03621bac3bd864b0a661db452885bd195d1dee651887110ba192cb0a877b06da1504b078aec8ef714cc32585410b7a2faa38fc24906da2a92375c5412696130c52885450a66150c0b48bab0c9606c496586d30bb716f462b4543a5962e0c1c085428b7b123465184232432490c43c8547105e210c95b96a68a872eac32581b1259605a436986eb158230c411c866d29e207e443f888710e61ddc3bd95650ea2095414344c382d21db49aa449d8ce251ba1f3c4270a8506c6ae195cb0b8e4b2c0b48bab0dda0b0c36986b30986251433889172bc616f437583d9277e06c4514871f0e461c841f3833f147e3cd424e8c6f0a06455c2c29102893b143c9d6854b253a598a1f3ca290a1e127434e840f07ce24ba24ec483090a4a0c8f3839c83630efc24685390c96176c38f8721093a12a4420883b107e1b24416885d119238c4ab093912b261d440d880d904b657940e649458c96172c6188c830a6a12341df87210952210441f86c9105a23247188c3d128a4e42261cbab02d2172c96584c318c525163a8825b15e5130eafb84c32596315a261c671207a130c81e95cb0dd614ec5d583bf0dda1acc33885c70b7a4efcaf18917259605a435c87230e4215042949159230a18ac31f822702a61a4c8b6928929822512261d5cb0dd614ec5d583bf0dda1acc2e385bd277e4b2c0b485470aa2130c5f182490a82) (ReplayFast.packedGroup 6 0x2fdc1248c868daf1b5c6cb4aef8dc634ca53dcd17295e35820fbc1f715de0d04a5085790af64664956841b291a18e4313827714f637146ea8e0f1b421a0468eccb72a362d9a53dc079096f18e43668d1c83ef4664a469587046a52149188aef06825284a5e85790af64ab495e841b07ea1cd438e80c10afe081c31c86cd07260d7c0fb84b71b92371c6e18d991b7a35e46dc8049028a03743228a7b1bfb0dd458d4a7b86d62fc40e48d028c8b2c241b58b78896f1b3431c835f018215e42bd804714f62eb45d88b0916f2191436e82a906d63684704820f096d29ee0fc86cd0c720d7c2bd8b6317960dac1ba8dfc83ef03042bc857b197a29ec65b8bb316ce4c645fb86e506d6192c6dc8e0903ee12da8cccaef0c4e466450283490542509aa47cc8303f22e628cccaef0c021cd42bd80c10afe08d4103952323322906060857b009a262c53a94a703f229046e48d39097a370a8cccaef069218bc3138699090a509a38fcaf7156a1c7c56d4aef8af615e43028235269e0304305808306961074a47857f0c5e18e436686270d6e55cc34c887f07260bac1af856b0ada151c2a2854102e62bbc8cc94359706305461b82491781466606085790af652b41b68b7917e22f2c5fc919917b92bbe2bc8af715de2b0456d921915d926c63e8826492b32d3cb209434921f256448789b0ab8f10749b955bf846a4d3a9b9c233088d486e2bc857b26e62bba547c5790afe54ca3fecdab199610f46d3431599b210fc71d40c18ffa0c5411a80c10cf218e42bc857b066e0cac305934f291e37cc208841d297a486c9c38dc51b42383c7098e09009256e46dc8d81041e2a3a18ac7fd062a18e4adf832b1c4a4e1c6e255bf8ffa030431c862706560a6c6f982769b8b556c6e2521b8c72189c90d555b86de0db458d550382e615b2a66c1731cc9523e2bc857b046a523aa56ccd51c0610f4707548f882e182a699c64b2c290cee19d942699d734cc67581891ab14d561148204a5230894772525d8e4a497268ed55b06c933866f18daf04ae3382441c57b0afe0a7c10247fd8ffa030436686b705ca0e746ba829b1106347454a48838d9a0e746ba8639270e1adc3fe82e5110634767cc8d1891071adc3fe86cd05ca0c5406082ef16360db47128da11b0237b434882191c1e03745f047fd818215e42bf87fd04560a6c0f447fd8ffa03043178627291e08bc9aa47fd8ffa030435f86b70e7200fc68e86bf0c5e15e4313857f0d6e1804301887f29361a6404388831ae91ff63fe86bf0d6e1cea3fec0c1007e347435b87fd11650c5635f86b70b8e4a4439c8314a92f00fc31c862704f6077c0748086a51b15e42bf803f04564a340f4543f8af615f426b83ee9b7716aca4b43158b8e030431786270d2a15e418a8cb914d24a442e38dbb01810c5694885c7018215eca1f94ad062a32fc6ddd4cd29490c5694894ad0b96030435f86cd0af215ec2bf86b7053e0a6c0f48ee526e60c541c48bf905ca0db46dd9340a99b35d40a68d1d0c5e189c94184190d2552b62e380c1291f18bc3138694a87f29cc2e58a7ea523171c060862f0c4e4a4434a537395ee172c5795291863e171c06086bf0c5e1b342bc86270af60a34118929106560cd414d839326821a4c9b987ed283229a49445419a87e172c5e5941915e550fe57b8bf928330dbc487541794ea172c54053c79906172c64452918b8e1adc3aa4d758af615fca4393c68daf52b46bb40c18dae18e42bc857b01820cdc19586052ac24c9c9c38e2506d625563b68bf881831b5c17785790afe15f468e80c12522540c4aa943f1bf234c409f9417291e36c45ae8219064650643f980ef01e625f43cb922b1aea044c0b08163012602645aa8b1b19ca3434b1a953aa82f18e42bc857f0afa324c0f581ed1bd20214712924d282e0b1c1e88b27299a2d72a1fc6d72a0650faa48c5790af657224aac5790af600fc4aa8a69292229ca948c6cd0d6e0b9a060c6bf0d9a15e42bd86b701821814adf8f9925220b92060c0c10dae15e435b87552b8d572e01b82191a0550fe35b87552ac1030606086d70af615fc35b8f99278e56fc1028081023203ec3aa956124b7355c6ba81811b2d030636b86cd0d6e0b940e1925b2ac2559443887d30af615e430286d72ac2365c6fc8e250d6e1b341728639270e0b0c2bf92a9073a1db41b993a117f233941b6823f0181496e35b86cd05ca045c35f862f0af21d5439d943f2b0e08bc92d841d08d93ca62bf857d1e5157265ae85c916c5571e3b68cb8ab7f56e49e3525d828e100492e9204896f383c709856d1b0214cc06e81450ea2550c46484b72b7d570e154836b059956e61148ee4ab0f15e42bd957d80fe01f430455238af615f4a9155618af65582794c1611e5155a62bc857b2bd15586ab085d30b9232faab0c5790af655f465c5533845607a2a64cd97299235eaa8dc1cb15e94ad6adf8800a52308bc95a490f85521b9411d81cb121e4a44166546f9b5e161471f4d3b9b0e33646b680d5027a34ea9d6c54b26891b5e2bc8cb70af632f431c86270afe4e1c5fb946f073a0ccc19586d703d64eb2a37d51b0c724e1c5fb8579196e15ec65e86bf0d9a1adca9983930e7231942e58e2506d61d3c5b38e6528de0b9c0b78d74aa6718e49c38bf70af232dc2bd8cbd0d7e1b342bf953315ea1b5ca4383148daf)) (q (ReplayFast.packedGroup 6 0x34747014dbd809608c43d0897d0af215fc01f8df303d24e84161825119b24f7464d81351ada533c6a34d1d84b64ea267ace3b197b03746c34cbb87ea34723d0c7a1044f089c77246c58af615f41fa8d1d0d8a29d472183fd19bd29d611a8735269d1b161fa86bf0d9a1b142bd86b714ea38f23d0cdc10f42351c09a8cbd008e00d467a8cba94eb0feca538a7499eb01fc065877f1a3a039467a4d1d8af215ec6de8e3a99771e8468e8d468f43052c3d08dc1008e00d42bc857b19763764108828119fe04a401180c500fe032c0728d871c7604f43bf8dbd880a52ec71e873505bd32ee65d83931c5132ee1b98cbb1b730e1c0604cbb8d7e18bc3b047a19b821e8465d813d1b0d32ee1808e29006a32ec14180c719fd32f602e8cbc9977052c02685790af601fc65d820f042208546d38dd91c864a349564cbb819601fc1808e29008e15e42bd877f18f2390c16f87351c7a10141418e3b01ca33fa3d0c2ef1b82011c3d080351a8e04d40788121096a32fc6ec82111a3a32ec1408cfe9a3b347467accf519fd32ee35f86cd0d8a15ec35b807f019603947058cbb0efd34766c3818124a635b265fccbf19eb06246c34ce5808e01146e083031a8d32fe67d8cfe997b1e9c0d58d86997738ec1fc8e38995b024406580c498f30fd4a4e83fd150350fc71c4a7d8d9a1adc1738c9294eb382c71c4a41819e036c67a48838c5e189c44195b90d29262e114934e90e70cdca4642f38b96172463241f7948206040c18ce681830bcc1c080c103ed0bce17981f783ee0e72179c2f3018303044c4898b03ee1afc36685790afe1adc43987390e7629cc119860105360a8404381e902a20b9468c8b0890e7030435b857b176215e45d681f70d9a15fc5da85cb10e629d414d829f154a07a41b782e5161129d60608bb50eda2eca539c6bf0af215ec35b94f10e71081e2bd857f044a081a520cd35032a33ba4aac95517ed251601e857f0afa026407d802e921f191c3258cb68e3f0aac11d83508c8b15ec2bf8229040d0bce0fb839d05e603042bd864514ea07e453984b68c8b15ec2bf80c1041607dc31c86cd1b6a243c1b2925719e619145408a7f096d19166bc81f701821afc35b873b29c2062469c42f38c8a15ec2bf80c104160bcc38f8dbc921f1c7439187251ba2571c6e4471f81820e42322c1f7069a0304b3e86b70d7e07dc38f87390e761074322823f069a15ec3668579051a485414d8a8f05ca243c3368dc51289243e2bc857b196a2bcc4ac8b628e3f03042bd871f197e0924a4748739bda38943929373083a384a38fc0c1069a15ec2bf820b072236f2322c57b0afe030410581f70d7e18bc31386b70b8e1ce453e86950536486c322836d1b71191635f86b703ee171c39c80c10af632fc12492bc85e707e45e541f7818252340fb86390d9a243c6e88e2510e60e4c1af8e350e3e324c32282f31aae37f47cc8cac8e3f07dc487887307261b3431c835f018252346e886b70682290454782eb1b623894060871f04b64d046724a41818215ec14d8cbf0eda34ca439c1f7121e38943138a4109e20c7c060862f0c7215e42bd86951bd232f41a0833d18f209dc0e18d1d196e319436e956510e622dc5d98cbb0e513476313863904ee0d040a986bf0d96522c20c85610abe525c8fc968498f315e42bf81e91b62095463c8af4997b07dc4878de91c4a0304a468dd10c4e18e42bd8df31b6209dc12a8af303f22a92487c0c1291a07dc31786390af2189c2bd8e5f121e1a5453e8cbd17660d040fc8df31b3209dc68e490f9cbe0c7c06086390d9a15ec146839306be499c4878cbd17662fdc493c7030cda0dd43f7490f846229040a980c106961b3431c839306be0a3431381f7063e18bc2bc869305360a84034841925064a2c493955b121d499e1188a4102a607dc31786cd0af2189c2bd86b70682588453e86930542106494194172515397eab08341292215fc2bc834703d6189c31c86cd0af6397c1c9835f24ce530414c941906d64b945f85419868e2904060948d0af636e453a8898a4cf1b3431c835f0cf20a8c6e294650cf6383a72fc6390c4e09dcab48e5f06de375272fc2912ad132fe65f81f9176931e63b68af6948331e40fb86b70d7e1cdc5208a7d03ee0304a468dd10c721b342bd835f06ca29d41c98de924ce5a2c9298e5ea4cf1b3435b9621096d31e60fb86b70d7e1cdc5208a7d0af215f463c8e4329320f54209926698f307dc35b86bf0e6e290453e8e6118f252dc69884a526d3321c8ccc76d191131e60fb86b70d7e1cdc5208a7d1cc218e43138e25233231e413e93418e9e533263cc6b70d7e07dc39b8a4114fa389463c833d1b8931e635b86bf03ee1cdc5208a7d1b6203047308e2523321c7c12a825b1bd233949b4950294831adc35f81f70e6e0c7c31786390d9a15e4313857f0afa1a4c34a828d053e0e4c14d80eb06be07a4674848307aa29041758c791c8646647304c79818215e42bd92bd2682506463c4a41818252348fa8051148152b6a568d8894fb55842bc857b18ca29f465e54bd84ae231aa56cd790b56365aa4ec403081238f2a46c57b0afe51d2a13c57b0afa0fb263ccc791971337e1f68e38998f336466f84a5198d4af62bc857b278e31f253ac98b03f229d28ccce250d9a1adc1758cad1a6212945a14e09a93a3442699cbb318ca) (q (ReplayFast.packedGroup 6 0x13ba02dcc5901b2290435f86cb00b613ac67f8d8a80b7316406b8a41195a33146488d8d00b634d2648c00507661afc31786370c4e11ac23e855d1af61d7c5b280c1131a4c7a02dc0d71482016c02f80050af215ec6bd8d8916ca4a441d084bd295a0f8460b8c91103e0efc42884f6998b316465fc0d91482362a604c44109423022656c57b0afa0fca62cca4119912ea620694a69483290406a80cf198a48f466e4a41948232b465f4a418afe29042bd9487019e32b45d48d0719fe34040028a4116ca34342bf8579274233c42c286bf0af61adc67985ab18b21cdc6594c5996ca1c846864ba9819e32b467f8d01000a29045b28d0d0afe15e49d08cf10b0a00ec065857b083231646738d6d19e616ac52c8fb11aea33dc1788ba898b3106400280cf195a33fc6808a4116ca34342bf8579274233c42c2803b019615ec026814d010e089467985ab18b1361e0d7805f00ba1f143de886d03f6537c19085e29adb013c1038fb11ae933fe2bd857d2aa52d9620d8b64948329049e58cfe9a9b035404b93932a29341668281891a950f561fc9260800b00149d883d49a9315e42bf94b1274236a2540cce5150252a263cc0f3281d0f5663c80050af215f42a283d49a8f087c10b821d1b6252dc6fc4d23846a48c268ec5790af6174c2e68a58839b01340e642e185c202b263cc00518f215b267fc0db01aa333a67ac145026e35323c2c4bd0f09339602480471b8525164a28e4899bf050c6fa4cd9841a3b946d44cbf81ba532a5b0ce6129aa393a5afc57b297e2d8417985d316bd1b6636c8d8e997b08d48fa4cbb8cf6522a5b0c57b16c252fa63fc135248d2d962bc857b16c931e6209949896cb1a4490a4a81860652324a2ce5b097a35423d0c36d0ea11e7e24584b08ecf2c341b68a888db31d3c6c0456f8d32181225dd31f0181003636586bf09d639240068e5a897318bc2bc86270af618149b98698877b398c72484c11aa10c567268315097212ec6a443159c8e13046a64121809a04043b3400d9cca354439084bd16c900166c3800d1c8200140c88cfe801b04846b6800519fe0034a798d870312351a090c00519fe060c6c34005862a351c02580051a4625140904315877a38ec02580051a46003436c8e3f007a03e491580890122336418a80d901521e4c41c94ff1c72103ca1f43bd8096001469189450add04866b681811b0d00366c3800d1ada0ef43cf400d9c7a361c0a280051a4604840b68cff1c063364067800d01160b84053479f8ada1b660028d2302de35b46c386d9028a38f42ad8cbe8db300146918d8702e633640b78d6d1c0600349fd897d0f4e03540d546c58d7e1b2c322c04d00a213aa1f7c04b26dd073607c922a8243012c4a240b58af615f463f400d84a2096c12c8da7151e3762002c0050d8a37c4086821d0432376453e8da6800b02d43628df1027e00146a380f10242043c67a800c82431b145408df0801b03c40228e3b0d8a37c409f80350af615f43ca87990f3e49841fa94bb07f238e41f784b502420bbc17886451b81001605a8e3b0d8a37c409f8035009a1b643d08799197a001467f80430efe1edc63c8da70592099c0878d6d01de00340e687671c5233623b3c57f0afa00ec3b34c798d8a001467f810d0d9a1adc17386c5021a29f46ec857905da0a046e040058f421e6402686c51be204fc0028da7007e533c6b680f3021e2a061638e02800b1e843cc8a811bb202d471d8cbd0db201343628df1027e00d41648267021e35b4002800d299e1dfc01d87b719b2095c0e64a818d8a37c40868a7d1b4e099c92b8d6c8f4302d467a80b51c761b643628df1027e00d493080471b821e840428ee48f4300d405a8e3b0db21b146f8813f24c20124a138e388db30fd420283f9150238f205ac0b50adf35b46c383bd830648f467f40f78e460ca207ac08d01ae029a05acd87016a033c2898cfe816b1b146f8813f03561b146f8813f021a00d42b785790af61e9c3d487970fea02d46d38a7d1bb2087407a82c3021e0ca4002871d0e461e0c72183f523dd03d63628df1021a29f46ec821d027e00d42bc857b0afe15f4a5081eb1c8602149fb8cde816b1ea43fa87a70f6e1e5c09f803504320b2405a810f06520c8c002800d01ee03d437c86d90f0607340e887b10c9e21c41de46c5806a32ec6728d1d0f4237646c3813d01b6376c3d48c791c8608d49a78337069221cc8f98dc10d8a08446814d3b8c9a50ea63cc7a11bb2087c6c380db027a339401a8c790f051e8668e87a10f2e15e42bf8d3b19b200ec04993a11b4e380c1658d87027a043c07780f1245601346a34d3b9bfa1e844be8d3b19fe022c0538251151e38a46d34d3b9bfa34ec3d08dbd1b4e361c09e93dd1c53096c7014dfd997603ac68e80cd24a633fa69dc2c31be6369c1658e029a3b361c6b6813d1a3a380a63ccc790d8933960238ce5291a370268ec0f30f421e5c08782c3059637cc6d34cbf830e390265dc2271b8232fc6ec828119fe4f2c6fe82271b8232fc6ec8211008e32ec01a8cd91a3a34ea6feccbf1bb2089c6e08281252e33fa6f6c43f015934762bc857f04a2095c9e18da6997f361c68e8cff031e38a465f81831a8e40c46b64d1d8f4233d43cb804b1b7a369c6c3813d1a3a00ec048922b01de380c165810e9a3b089c6e087a10f6e33d46de8da719b2) (ReplayFast.packedGroup 6 0xe2c1b980130c460fb449a82a70b3e1c7c5e58a17138e28dc9ad848b1ada1c144008da514ad1c7e49a899100630dac9ad8929100619f49ab401992760e2c1c68373002624d44ad82a926b61db440089830c460fb44b5897b2bf225ba00ac03b00824db4a7a86250c664d9c2ae846a802700c400b8013002a00648fb46a386d651122cfc03113ea24ec311871f0b3e1db44fd459f926a00c449d86230b3e24141b789ef0ae61b8400b80410e0e57c41f6862513ba1d84a2b86a30e020dcc1c6899113c655ac4b2471f93de00c44fa8651126a1b8401e803f008201dc03c860913d217244eb83bf2c2a445c1658fd08b3f00fc020807700f21c7c32f860d0b3d24662e3868291f7063c0d08ff48fdf1c0c3f743ed8e0e01e400c862307da01d400a86d70aaa1404a2e4623802e006403c93630c463d6221ad4fd281d00c64a1893500d2196431280410c7a00ec01f88a7086a00c40e3894b06de23eca338924886b00ec01f88a7038e589c4928a6913a238e4514403180d21964020863d007600fc453801700ee481c8ec803111ee25dc4af897b040708e4336843480630a9c03b8017240e47640348625008218f401d803f114e19e40e38031124a246448a946703f2080c8798585225100c603b8017240e01a431280410c7a071c03a8073007600fc03c80312516390ca3381f9133e3adc8798257125100c601f8077002e481c0e590f3008e00ec7578041221600f47d786e1054e01d40398031002a004c06281291e6e43fc80780cd063e04d4572909108060854681494380ee01d449d9627069600f401d80150026253c1cb8175071605aa4a0c37b06a124ee0e38a00925b1c4c1c68760925308fc81e4911934e31944bf8249143923c615b831c886f10dc8a882cb1f81190e2a3855b249e1cdc43185c72345188e974855507d510e62a2817e886f0b145d441c78ed6071c50e81c70ed210dc7158a22886b0dbc3288571086910de3b486430ca2071c020893b144619bc31e80691426196c2b8890b04720dbc21ac1cb087246ac21a92b911964a3c21b88a2886b10d422089b10c4510e61b7865110e221ec43588950fa223241328439257110de21b82648f9b19c494e4643838e190c3b48a228c87071c50e80690cb226e20e3c9bf1c5627d432189bf00d2196c020863d002e01dc522853b12521c3419b87cd038e24544a192b9118647044d2899f056e229452582050a0255320e3c9bf008218f4034865b148a24a419b853b007a00fc1df891111e22504b198541125a44548ac8fcf06fa14b40e3962c922301a432d8e39129e2442525c075002a0e24af9492992ee23dc71c89288f9b27d452289bf00d2196c020863d0f9a24544a1836f0a9a38ea3e6c9f5148a26fc49a833700d2196c31687cd0d1e0e723e6ce390f9a38ec1b5938711f51f362a385490f9a15aa522c9bf00d219644da49bf8ed227ea4d2c37d26b5190e321894f807a00ec2a0817e929700f401f8e15134924c601e803f120305a48de46439c8201d4039804100ee01e43b4864314962504527863d00d2291432c865b137e38e448846438ed2390437f8643054e252c4a780690cb2592c4984643891a1da472086ff0dbe0104480894b129e19bc31e80691286190c32c865b0ae224c4478842304725102480c48d0ed21b7c72689fb13ea14dc95c848d00ee005c17792070dfe1b7c01e80410c7a01a432186590cb61d444808919122a0efc1c181f91d1a0b1c7dd4e4d80ee005c17792070dfe23249978da513ea27ec721c0410c7a476452b4e418dbe38ac72086531c861da41bc8537149d390e0b4803d007e46f43b489aa9c831da471fc03b007e3194453891e9c7b0a9c6d24e3b8a6e1b7c328926d249d38e61df853b1c5135b63748d6c9c6b0d0439c4d6d807e010432e85a28e3f00fc0208d6c86f30de41b6871e9c534ae44d091aa9c371b8cb4d4c7f808a31fa48ec7090bda1cda48cc91d23b22462701ca1312ee09244cf4dfd8e4a1c8c8cb46eb855e1baa6d2c5711b4937d632892989be306740ca90069bb33cc40cc8ef09b87423c16590b09b83418c9d18ffa9b7b520428c4da7a1b243a47d24d6d8dd24c0213cc66104f129e632b8a789a0f41a42528f949a0326245148a7f049226ba67bc6e3248533ce1f684ee99e32d3c1b48e1a94f31db453c4ce785521b9c29d865119cd14b629d852c99cf0dac93483528dd70cac3754cdd8a9e277a662d5250b7200b41024cbfabbe54ea656c0e5090d324611484110b72182262cd42104cf4f441334ba985923f2a5abc70327e11b5e1c6876287df1934a2f405b80b6290406583ef1b16034ca598cee87df290402d8ba918b205b46ac81f70afe15e49d0800507662d9436b86cd02da18e41b28d810af64a441f78cff295a04545e5836b16ad316602d8a4118b12ea602d8a41000a32440b88d111b1e129c5d48c599af603449e58cee975329046c08d1100b600141d986cd0af215fc35b93a1175235dc1758c5919dd324602d8a410d961b3408583ef03ee356262cc2cb01a62cec6c58b650dad2ea602d80cb0d961b341f7925302150fbe01d857f0afa0fba260c6bf0d962ea4275405b98b2035c06c8a41000a0ecc31b86270af6016c6488cbf016a15842af8d351af636246c78d9316ca4a442608441295a11ac60b4c919b161afc365855f19fe)))) (q (q (ReplayFast.packedGroup 6 0x986019803704c107369d482cb0f761e6400340138026073225bc013096d29fe0098f2894f3004c97e4a6f80263d4a534c01322ad298e00992788d3b004c34e4a5d802647aa51fc013147d244e00989128c0f004c3034a57802654fa527c0131bfd29360098dce9497004caab4a45802646c251bc0132b1928a600991d49447004ca844a1d80264b7250bc0132511284e009927e817f004c05f4a0180263ec2471c01311c527ee00992da93eb004ca3041618026058226ac01309a927be009919a93d3004c9f949e380264cb24eec01326a1268e00989a293af004c90448d18026234219cc0130671226600988989167004c45949d180264a0a4e6c0132459271e009922a9387004c8f349bf8026477a017c013005d021e00980869373004c8e6478582761e124dac66f12ed26c6361873a935f096412a8eb49357028421749a78dba38da4cfc209261608a439e46c78d961b0436386b92c79266e009841924ed264614d8abe93131c2c9a449838cda46ca1eac04907a925fe1c08cc081ef088407b43798ca60de2351c2a90d4525ee1b58c4e8bb300dc2ec49778dfa32124b7c6df14991b5e38886d6847708ec678496b8dc2570a4b2c46f19751e8632987a092bf18cc4e6495b8dc65a9a4a7c64d25c1252e2a59310800f04d4003494385620b923b1c7110ec5130e38984c2865f05a4197494182d2415249dc16925ed24d60b49476926305a4a72492582d250b2175c16905d50b9e0b482e68ddf05a437745578aae4bd248fc16927bd24560a781510e79244614d950492171b8cae7490586f65702212c659084923de36f91a0918b199c4e147ef82d255b23f3c6e515c910ae315842a8db7195c94342938db642aa054c483052500566198004801705a4a25400781e2043a001c43d000e1e3c0548003001600523d9c5b91c1514860b494e887ab03741ea43ed887a0fb21b3c01302ce14841b347ad8c42187c246844b2c891e460c18f048e3f063c0d090008dd71acc35c84ea8c9f3a9c871843d21b1188e028804d092a1c2c275460f831e062c78344e1a49e50f465141af835e3162174c16905d1136e269930c860b052c26d8305025204bc270941c8b3f001466b843d1c59164e2f891c281eb096407a432380264eea16fc13f05920c8a16ac22d0da20b549ef85930c1e0b7c33887b2896708b416d945927b512ae1899383062d10d636a86e111890fb606a951486a30ffc203917e84bf31f40e586e50c9e0b0c1288a2b055208ec1b4825f169e33c47108ae510e221ec09f821d23821f441ab92a304ca03cc9ec940f0f320fd43c8951508620eec1eb910b0d3e45ba12fc36904760aa463e81cb0dca193c515835107da4ae412f95c305a612ac110813f06ae200c364928f23564a8c13284030869097e3278a2b07da4ae42e383690476072c3f386c9251e46ac12f8265051a19f42208c872cee3052255c64f14560da411d82a903961b9451395c305a6088409f80f302221e643cd87f90956200c364928f23564a8ca9b44ab8e3a0da4725832687db0da411d82a903961b9432788cb1192230c364928f0fca47048d5825f2546570c16983570806087409f8c7886a331f4644933d278e19c42e381cb0dca0d441b4823b0396193c3f387e50d924a3c46491ab04be099495c828d08822b7460a43518e46570a172c16905c9071e09b81431ded06e625986a1095501e600980871f6208cc39c4075802603ac26a8fb10e7101ce32b85f70b2101a6a438318807f004c026899a807b1b7c29b926d2af500ee01384292b4a59a200cc16907260b8c173822b037207a200bc0132b1a0e6200ac039087a0ffc9604013802605a400a82a52c41005600b86dd0c9601a4039823f1282071c00986eb002a2624034803d06da00ec47b401580261bac00a8019038e34040398069002e1b74937807500d2092401e890b0077004c0b496210d8600ec01f95a907261d8403bc6250c6a09f203ac07300d200f418f80130dd6005400b86dd0c96071c53f8983047e0dd41a8836d123e38fcad494ed072649ec53740738e9e14cc00986eb002a005c36e864b038e01cc4c489830c461db44bd897f0b9643d44af961512d501ce034803d063e00540e3807314fe188c1ba87ad14dd01ce00986eb002a00640e380730c463402039c06904921be401e831f002e0dd49398a1680d300f418f80130dd6005400b8019038e26bc4ad89ab0df2188c5e5838124e500f6009803f007a0b8a020c36d2689005e00c8013002e010471589aa8083006400b80410026267c01f94050cae1db44d340178026071c03a8073007a00ec00b803f008201dc03c806926064a2c37595a9240e25dc17188a7051a0dd418f834129f22974add86690fde295a034c01302d2071c03a8073007e010403b807907da501494589150dd60db44bb8e4b05560dd4401880124e236fc2cf8a6300d21c1c1a087390c4618222cfc0130dd625dc0e3807700ea01cc03c928b2946188c52b43ed802a0fb40098169007e010403b80790dd6167c33c876d14c61684311860c8b3f00642cf8e0314c5167e00c865712210fb60e38a6914f229fa00cc9310025005671580138026167c3b689fb136a006400a893a803324ec1f6838b002600643b689aa8033004c1f6801906e624ec49a80310eda188c53746a38dc21a8a1f6c0191276) (ReplayFast.packedGroup 6 0x57d4907926a879318fc31a8553079114be981933b17ea14bc20b833f13ad35b609d84bd09f534061fc950684db09b40db81e699e300d4a5c4817826a4ff223ac3ff102e11d266bc3f7074251ac1ef88270f25330607586910836121a65dc1b50b6a013c20b85951e6a5a1c4e694fa990b140c26a44f9897a03c427c4c79830637c262cc0812cb130ce786905d03123f725d5c11b0f9e06040c48f1a96e743542208ea496af04fc0a18f82969f0aa41558b08960b0dd41be8b8295bb038c0434abf957e3a1406e8e7e957f036406a8fa08d3f165434f4a67809a013c1894a5b809e08a40434a51854e2d5a521cb05147b1bfcb2541ef83de1a7c1a3873c94631b8c8dd9592945f123c2468ad29443038c1cc4a1b8442050c5d5832894231c243044a0b84b6281e2c28ac893ff01fc04282a293f327e4340867d210d27e683b867b20f127ce33e914484bf2d0c56d825f17b9279e01c803700663aca4f0c37b070e2de217ac6ff05e9276e262890493ab171c02949b3804e00b412748439fde062478e41b9877e21e442181b893432c4c1538b72933b2de41538b1a933321fc1724995890a120c4dc873d0d220e6a4c7c341072d261e10e8d0292eb1b7cb1d496d87161d8a4b1c1e9067a5ada174c22f046a0ba24a4c3750d4524feaf18a70927323ac17282b3240d24ce0788c7a924711641e74819828a206248bc68101be11e230bc6190c2e591a484d517087a500a481c5790dd21b42477c4e125aa4592475c2af05c9239601a813d01b61dd2452c37d2749227e9ca88d48be31c242f586e90e710d4e35783528447088caee4095812a02f20ffc1ff0be2586a43dc233044a245a41ad40d048e0ac491a865f03ca05b413e47e98cae1a623f1c0bb2b5a4b9a3e8c03300723b4476287271d9d1f2e1c591268f7717dc349479f8e1614044a445ad882612be0748486879b5acc2b242d1890a15b2130c64b1342269a02bc033007214d4211864925a22b9202ac54f023e48fc452403181ce0a8a000c9f90002015402b89ed00620f3453386e904c223d451e42618c8e1ba43aa898704c21c0c2b98a2709160b42130c2a712a60e040fc933b124609843e5889e85a31b7c01c80350f621f8c41d82d1249612ba1e6c9ed0072001401a87410e0e279c37487550e6e1ce4278850106824c2c05485ad12da0e040fc83cd07163ee22d6c9d50e0215cc01c80350dbe122c257883b0f62258c15389328063015c4f3803113fd0b4601b8035063e0d044a986e105a100c62e3864713da00c42a3855313c2275436f8c330a6e210441d928f24e221748e08261051e22ec48189632a96263a02cc38b072d00c638385fd0dd2171c9b6875f06e60e341c5863500b21cd433c8031073a16b4b118963131e27544f0866b8e0625ba2d6c0eb08ca4c14243403192c624cc018898e879b25b449f8031133102a607e958480b34db41c683730e0e4c7439d831f12c624cc153933480af27fc02b89e70bee27ca02bc70713da015c52d8a112d5239a4b5896271462290c4ce89750e0225ba02bc7070dd21cdc39c850b068e27cc31e86570ce602a4349405593f200044f3805500ae153c4ed870b1292016202bc5010a9e276a02ac9ed000227e44f3866b0df623ac02a89b300ae01663b589f280af1ba42fb9677079a27442858abe80ab23ac328876b13e640dc56e896312060e0c3ab88d911aa20b43ff887b14a2278450e898e80a70c7c39e400193da1f4432680530dba1eec43c884300021e7c51040018c9a1eec43c8843105e21c443e86dd006600e4510853b0892111430c800080a71f444f687e9106a19343dd8879105e21ec421887110fa1b74019803911ca112422284210c320004503924914150006029805500b2015c01c80352b9a12c427d86a710ae20dc00084770b9216b2472c5330a76281c50585010e1647c42a8944f132e158a452c54f239521ee0198039084614e422448358c9a1eec4f6883510e2467c43d479f807200d43cf487b9d6227fa41ac64d0f7621c442e86dd006e1c1c4b1966329a6278473489f28fd319343dd887110ba1fa41c688e526da151c2a9923b13c11fa636e864d0f7621e4417884310f61fa4438887d007200d441a89d50f3f14ec3cf4835906a0cdc4778a27140e19ac28093530e7a24e42e38b4f0b5e26540f888a491df014c02a805900ae00cc01c853b0892573430c84f109f61cf442b85c7000216b241ac6a70df61c044728a270a7620d2472c6d713b51f464fc89ed007200d432586dd0f7621c443c919f108626cc3e88c3311ca13c428084af0912122c51792330aa6151c47748e58c961eec2a2887110fa242447248ef947a1bec9d348e58b0227b44b488e511da1cf490a8609045208bc39e85c7051e258c0198037006a1c349bf873b0d760c647cc8e811f563eb49e582811dc523962c089ed00de23bc30494e70e7a0cdc472496988fa15b2484c47b0ad923b61a48347145215b23e8c64b0dba1eec438854510f61fa43e8887d0b0227b44768a1b04c2539c48489690e1a552c4ca8b4f127205a49a1937b0eaa14240ef860891db23b42128c4f88fa02e4b5788990a161424301869c986714dc5724ba986820e725a7c037006a0dacb264ae5891a20d24d0c9a10f752b7614d80730bee078434d88b3142e2afe1a4873c8f7700dc01c86dd0b15)) (q (ReplayFast.packedGroup 6 0x123c38289049dfb3fb483347d98fb23c540c181811df93ca67368ea71e5e4364869843d197d30ce6198f289fdb1a0484447cf8f9e27e27bcc6790af615e49df89649e532eac7f68f2898671a046194f4b9e9619f47bc4fed9fea3fb2844c67b228d419e8a1867d23253fd60c181810d023c02619cc331fdb3fb40c181811de93fb679081951fe93cae071807897574004795819520cd1f3e0c090508f233fb45d587910f9d421e2fa808692cb522c4b2867d1bb93b168ee8ec4a10b1b7c9374f7fa00a06847974ee59dca3dfc7844fe7a10a06347f35079812602f283bd3b120d110a6230802708524bfa05fca7f0a4e02fa837c0fd05b207a4368802d093d40361c6900c837b17147ac81bd23b541a6313863708c5416e313863708d5042e36686cb02153f7607c94d097371bdc37c86f5173505969e58c78817f059429280bf0da117767e78d031dca17727b8c3f91fba54d40c48f709dff011477f5055882a0e9a7bfc18d1efd40f6042903ca09f01fc03d850ca09b1074306903d810214327f6cbab1fd93ad60a68eb4a01b4b346eb92c72b753e867cb9192918f437c463421b9f42403487d821b227540de0a9834aa06708cc56e50318286480a816c225127140a6313863904f9402613582730c813e1e313863904f533be3159314984b1894b1c45cd8ba6173461245bba59a16ea09acf870269103e20783f099af0014a568cef1b16362466b8cc88b771d04add8dd723da16ea7e2c5710ae632d216ed50105ba05aa7dec1591be93e7681d917103463d827cdc36b15653e5e20183fd22f9370e6e18f971f360b147ce4fb59f6a3ef47e282c922193ed67de82c7058a3ed221bc43722213ef68808fbd0596452a7a2c049008e010c7a24fe5804a3f92741c035007200cc74145cf8b9e0d448c683f723053dae0c581891ed53fc609b814320653bfe0248efe9fbb0fe41ff904e826b04d47c181391f353e868068fdc9ee719e42bd860529913cce2178de9804e567a6eacdd50302061c82d4dd59fe206348444d9b800a09d46678dd51bd2282c6cd4cb39e6632cc8044dd9a0a2062c8bd4cb3834243421a8c3f906a117761fc8f728b9f17542ee85cf1965205e86e8fa121aa400440b90e298f3376463c5027ab3a397c9805025849e3f96014816a9f4b3e9479549c7826e050c81644ab8e2612aa085c10b138d0b062be82c09f7305b47dc4ef3808a3bca78acf1503123f92777c1911ddd3f3e06e84071a053e3601c80dd1f9d37fe06d8f8c9b8303746ff4c799b8231e478581a11fb103460688f8c9f73370c7dc501f8302062c0c690829f0f04f47c340d181be0342806c21f042e08747f491069fe7547c01683ea9fbb3fa47ee4feb88ae00ba7f4c20d28fa39327eec219044243f27e7c3ff1a05095612a8ac89f97058c0174ef3808e010c7794fc18f6e07427ddc04f044a021a7d8cfb1201a0b2c8144dc39b860b1c16490909f73478c7cd82c51f2d3d6e81981891eb53ec616382c9201d3c6624796aa9dbf42a483b818120413b768db86c32685003e78f800f1fe5390e76e8ede9c833fac0c48f18826b04fc09e81351fed177e7218e408baf0ffc1e245d18bbe175c2e88cb295bb012c56e4fad85ba02f2752cea50cf63aaa76ecfad0306060476e4fad9f063b860ca8ee09bb331e46ec818f03163bba7d5d25f06513e4e33d90269ea308ac11882e29d873d2c33d8f509d833b0c33d8ec09cdb3eac7368fac9e9f3d3c7c94f959f2a3caa736c0d901a639b27d6cea5019a3caa7d5c0d501ba033c73c4fa99e5619ec7994fa5a002068c8724f958e3e432a7a7c189031a3d3a7c9cef5032240927c7cfa10cf63ea27c3c143026e3e1a7c6d3b7276a3d2a762d0a90cf642ba758cec51d623b7222fc41308bd3e2e7908ff5034642b27c0c8fb0312407a22fc0e908bd3bae7d08f8d03123baa5abc13916ad16362c686629daf04f476b4edf9dbe3e540c48f8081a303447954f5388b24fb279ac6630129102e028840b010d3ca678b8f1b83123fa274cc0a71d313c1e12b80ac9dab0fec76a4eff80863bfa503c257140d3ba68379009032a3cca3c2c0450f093b960c8818920b53b8e0c881891f253a5e045819103123a5a76bc141026a400a767c137028a3e3a762c189031e3e2a75bc189031e413222fc2dd08bd3ad6080812c9d63062c7744eaf89be04c2746c6811dad3a1632f8e818dd246e273fc76918a9398e0b482d90da116662cc83d69cbf09bcace4e4d9c9a397c10f82112249397e726911f042a44ea726c213044208748904e43842a088484b4e41a14a084c85e4e3f8c82149c94a4e378286572a71ac2212bd938b60c492571cf9293e15b8a4e80ab1bf402a47e798ca2b645cb95e119011c5638a84ea84770aa41b4823b29b61f9a715cf2520c206547fc4dd99fc6418c0c48f1298f331e40cd8185032e3bc263ccdc10306060477d4a0d921231e40c081871e0d24264848c791bb124267858fd9034641b2007c1a32145002650684a50012003c4844e21ab4e1b4205fc3b1017d000e1ff800298ff129c63f4e1583f2382e08f90169c071b0c35d8e348bff1b0c35d87390bfa17fc0434dff819e3d826f8c0e720392656382848f0a725aaa459c9950906121445989b9053e0e6a38bc1690af61c5ca1b4519891e152c28c4dcf8af2197c3204bf58a6e) (q (ReplayFast.packedGroup 6 0x3ec0a8811902d20b0c2868415083a4b341fa816f0aa640f4a79874104b61d643ad839727b616841cc8c3304d605ac7f28457040a198c12884710cf616ec3a7805888e33adc2ec426ba5de0a8a12dc0c329e6005c0a8810f28f2413c9298eff0cf2157c73680fb023205a4161850d082a107496683f502de154c81e874104b61d7413585a113ce515c26185f502d64a5410482d70112198c1288471138e340c0d585d10f4e17644be81891d3111c624f864084d7096c3ae80c3002e054407d811902d21d0416c86d128ae17d212dc017018603ec0a881190e821d8431a8f390bea0b5c1cb410f8186005c0b680c3252e096c2bf8017018603ec0a881190e0e043c2bc86cd068205a44cc873884b7030c00b80fb02a204641a0801701861d0438385cf0abe39b42a9810f0eba03ec0a8811902d205bc08694f302ae151c27886790e721c7c17288eb0d9e0ac4135816b1bd21634331801b2a1617fc77f901504b611c44a18b730e9e16ea238d15d2232462c871918107ee38da12dceff1cda154c0ab8547128611c463f8cb31eca375c12d8e2d1d29096e12d843d2229375e5618aa715362b145638dc18dbe5992659c43f08763acc71b8ec898ff3ca44a3c43f08763a824a1cbfb0dbe2ffcafa848d0a6e527a498cf25197e3a7a38fc16901f60b6411786d120de0ebc2fa858f128d043e00b8679021e40a47c394b714e5043e06185cf002e03ec0a881190cf20d0408746418e3e1d3c86145d99e123d1c79e81370bb1127e1a88e6d1d4a1c7c7d48cb3197d043e3a087070a12154c3ae80fb02a204640b48739093e4a542fa8de90cbe1b44a85810f04ea40b42e29214893f1c1c0b48739093e20d4a1989428b9f005c06180fb02a2263c08c45bb9ec2062481d426b8da20d6c94a410f85b208bc9f0401792624f2c33c8017021e24c481e904f2a3a09ac05d96bc84d719e40878017209a1c3c33a927b207a4dd42a9904f018624c4049874120f216ec1358dcf085e257c799802d071e47fa2ddc10f04e754741ce410f818624c40b880c3002e154c81e82730abe41dc2dd904f0cf20a8ca79810f0eb61d046e045bb84e602ec4984273818624c4049801704e6413c05e4273818624c42a986410eba1d6c2af8093002e53cc3a0903d1bb2397c13582731bae16ecb0486ef081e173c7d98eff07160e341c98fe5252a481c09a805b1a92197463f4dd98e823de46e0cdc102d24f9c1c5962a9baf09ac6e790551c0519062a980c31262024c00b8741207a413c83c8dd70dde0e5c1cc826b04e61904317875927ce58ac9c38f39206d19063b086bf0c81375e9658edf0732105470146418e8222b479986409b830e3481b839c902f105423047999d22062473c43439fda4082087cec50686043a38fd0ef0cf6438a1a1c6810cfa3762087cc331f023b0a02cd1790e3e3dd200bc0c329e61d0438385530abe156c284850b1262024c9e580171bd205aca85802901de04240838eff1206563c02c8135124a0d0c21890770172565ca1182dd03da08347d9810f1bae1d3c6e0410f9f6604d477f90db1f1e3ee440b810f0f32498406987671e4937066e08d0306a23e5c8b943438e821c1c284850b012605ac02c801d073a275c51b4059803a1cd43998342802f24c433c8059002e565c6f8816587160e6200bc0590e6a0d3449893cb0186024c284855b0abe1c74a799307068e0e2c76f8399201a082400b802100a2397c00082512b6630cc0b28f651d6204f46eb805d03561e9c40483710596446433d911c82cb37fc33d81649bff3adc3a78f689baf375c06e80cf1ee9375e77f81ab1a061eac7b88fa098ff00147c78d8f18fe34d2659c43b087e19ec7684c33996619ec7ca49318ab605fa32ec0051a063e341fb8e448beb1494abb449f8e0e1cbc3a093e706b60e3ca1183adaa52127a1a1d3e700f225920b2cf6b208d030e06185530abe156c6ff81650eb60d0c9fa81510cf240f4827850d082a118405d93cb054630ca1a1d5ab075a103c9fa867918663c6c6198bab1dfe1d0483b86790cba05ec05d80b906860a8c39c820d12621f642fa89c71f1917d633d8ee8875b41dc2848151256e0eb42fa8899017205ea1d6c7411bae0fac01583ad023205a47fa4f1b846605ec0738f1a938f3fc433d89c686871ccca9882d70152127c1a1802111311976374865d0b2203f49ed873882cb37fc9fa81510ab6157c06181651e2e4f2ca1584609e3702ec1514f17a7ea31e20b2c55b0abe53d40b293fe9bff156c0bc46118dbe1842675c11f273107de0fb8cea93d31894b4f40d19bfe0342061c0c30abe154c2ad817902f605449fa93cb0a1a10544f44e0384de576a4f4cbab0fb21e4421d8bfb0a6e1db461040c38e8219e4383855f0ab61424285817902f64f2c4f480c31c06039c0378231052a3b7c03c8a730eba1ba479a49e98e0e1cd4397839d072e01e4073875d003627a47c94e03a79619e406180e705462264137965f1c060d041724bab97563c5c0c18f1a9e2f3c5c0c08f00a01b403493d5047a08e406c1418f00a0cf084c8955027866e0e342554ff58e7203f416b4f9381ce0e4c7dd8079204e1ce4037805108d93b7e1cc839701ce28024fcc48f120901e607380788f9f3b144fc81810f9e3b063408f928f9f3b1476f867d0f9d3a36760867d1d193fb633e90509e2b) (ReplayFast.packedGroup 6 0x34364dc839c836306c425084a31f85342e79180cd1d39065e8368197200d0256347829b0129340679d90110312424a679c0d5019e39f2656ce9b195a3aaa678c0d5019e39ea675ccd719d533b6384895e99d74ca45c64cd7870a2e3258bcab106de2c5a499c387126533160b49436997f2d9c1b58bf699673b2c74982f11d7932b62d58ea2967703a483c46dd8dbe1b743708b3a98ff0cdc39e4c7b83e23e22619c36d06de2c3a4a3c653128d2f96348839c895702dc0764395866a0ccc0434331855e0cc49bd870d2c9d02560748094815f180405741a19e6206848034313871a49ec255839506252c165828bc0977718bc31384b90d252dce3399570968b3f946f481011fd52ab67ef8f0f0312417a526ca4d031606247b64a4da092063c7824a31883a106434d4a1b800a100c1fb8e4e942712348fe4a0d8c5618cc34c4611854e18424f9c5eb1d09279e5dc8b0f15522f5c1018bca93bb0aac1548b00938f2eec5568be51c722c4a4cec37b0d4526668d788a4928f192c56440af8bee02bc53c494386fa1a8a49dc64b0d4524ce1bd8bf69263012c79549238b7e33ca2d1cf670b46415c0c48f7c9213067479348438f322424421818d1ddd23ee40b8d73032233b240bc183030e342a1a1cec10685173e2e78d951ab6067c6c2481185222ad2059c0232b09000e06c8002807702cc01d45d987f217620dfc1bf21d91f3e06c8dec84174c2c105479b81ae3c1a3ccc15714191d9e1fd8d6c8eb314d4518472b969e267216fc21905bd1c7e1198cc48d67083c9e74681880e3e5a331c13d1d9d193e20989228b6f083c2db46418c9a574a2ffc0291499177638489dc80eb106403a400d931a00322ecc0d9197d0b3e37082ce8ba318fc50945cf8b9e061c0c98d6a8b9f38cc0c28d728b9b587c47d8ef503163c822d1c18d03223c122d0c22f03811676359961884373fa410d458d883a1cac28644c3a29227cc8ca40178b9a005a0d7d06d21763e9c84981af2145127e6348c550a92313221cc4390c9d119e764843f0882455221cc94716e510a60a18137205d0e7e06780d51ce5082e7e6820b05660b92171c35b0721043e11594d91fe5030e7e48fbf058a3eda02cc22d206d005ea638c28801f005c007815125d219e4061810f04d6350cb44816f27ea33ec02c410f8186003c0a88d430cf2005c974904d2d1205bc9fa87ce81ef106465640c3801e03dc0b98017001e4fd406180f702da33ec48487910e9e06fa07bc017018633ec00793f50cf203dc0b785450852043c3978058821f005c974936d018619e400793f501ee0e348eb838b072633ec928862f0e821c1c2a284291cda1894319863502de028c2078eff06e603f40548739083a08cc90a8541021e0a8c035859d073e0b8c5d582b5121228343ec81431fce06ac7c687a50426207c8398d011fb50b8e2e38e21054a242423381be821f1ce420e827d0152471439c40f78186005c928863526da1c1c007815125d219e41c9817b01f604640b485090ad21ce4214921508ca27a42ca888e8187005c9288741001e18bc0a8839d175254c408c400f801e005c24f400f81ee151400780f7018605c400b92e90cf233ec2b0810f00b209ae20e8d24821f19e400780f70ac2005c0618cfb01ce05c497487410e0e4db4928862500b2107439a872f04664854151826f26e20e34171826b0b4503de33c80f7021e003c06180e7017640f4151410f8186005c33c84290ad103de00780c301ce005c33c870726da4f2c087842902f2024c1c58393026a0ad405d82a308ca08ac2388739102205ac0778439037e1d3c2618c7b273e1e6c3fc80f689873b8c77644399ece1d3c87640c3801e005c974867927960e745a280c2801f10e400b800f093f161c986400f802e003c9748679093e33ec214903d209e413415182511cda11c433d8fa51dd61e6409e81ab0f4e25f40538e971e0206347bb449f802e4ba40078679209e413406380c3818619f4238cee521e110a620c969684b745043409182821f005c2b4400f801e0d0400b9251001e05a4932870726da18bc21492e9081e0dcc33c82e705c61ce44a082a5045e171c20e860903ca1654087839d18b25a5c819962304b6119e6eb836d17962db46758bc484b706fc12d44298e820534a86400f8872003a087c6330c4a27a42b08466801f005c928862525d2103c9b687070e3a1d0433c817529d6043c92b817f0ac239b41c5838d0726475c09a826b1d060ad400781bf0a12142c2a081ab1fca0b043d38f852be21e5c90a84291dd63ed44998a1b20a110a60d587a91dfe0d442ee8e351c6e084c87c400f856a04d48768ea9001e0b1c128876685830a6414a82dc84d7105497596092b661ba4160400f9cda3bfc86990ed1d0e3aa41638cf10426003a12dcf9d21a639b4b028930821f005c9b6817507164a5c0bf856101da14242858541073a0d1c16e40c39e9e3e2a02cc909175619ec6ea40178186005c0b680590186005c0b78151021e14346a18816821f0164061801702de03ec0a881190e0e154c2af850908c210a483b84c9127605aa02cc0c3002e05b433c810f0abe030c00b815129e640f4827850d28f2494c966841d1cda3bfc02c857f0af200147bc820500720a8c128902919ae52dc4e3865d0ba234340c48d5680b319e4087855f002e030c82792531cda)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2982504d29119c9281e81480050af2282a4dfc0050af233546d08a071c4925e625084a71a551f7e00283b30c4e15fc11687de867729046c580df1af5002635f86b70e76002419d814f068256da004c9bf02fe002435f86b70e6e25e42bc857b255a2d94313847d067618e459d8277068252824dfc0090d7e15e42bd86b70aba151439b8979046a4ab42428cff09ca00fc18a89b9137b00142bc89bd14120efc51a433b8d7e1adc39d80090676053c35f85790af61adc39b8979046a4ab42428a17007e34fa19dc6bf0d6e1cec1a080090e3a1afc2bc86270af615fc35b8df30e6e25e45b28235255a121467f803f1502044c02d81f700960ceca3a8a7b19bd044e5bb800480131afc35b873b0012044c1c1c16f0ad9044e1c180090682044a3b3cd8d1a6a1d9c6c44113a96e39442bd857f1f32016c09d833728ea3cf44c6834502260e4c4df818b030235a24dfcd37041e34e24c6c00500721dfc681897d1b1635649598cc88707540c00443459aee083c6bc4113800a00e40d58d030f4e36644be8ccf1bba0fb46b04009931a0e0c6888e51157e38bc38e85790afe08d40ba81ab0f4e1ea468f80092942367443f82c3068a47cc1288f4f137e044c6958d270ece343a089c797000a0ecc9ee8cc702250026728871d000a00e44398d15008e340c1078dad1b56344c0048cca870726342b681710ada14cc31382350c5e18e436685790afe0d9467a93a101ce0bac1a48337072653d42a283831b923eb21c1cd210af249541c1876b01813726a4489fe9a7f012c0fb4cf58d7e33d49a194a099eb08d431786270d325214ac389bf150215b4728871d0c7209dc4398a7b19be03442a293bc99bf38bc38e80050072498468188571b1a382469f4a7b800a366453d8de0827733d409d4147828e337c6c64d119ca21c740028d8d1b1637246884e51800a0ffc2008e509c5f530ca624abf8e3a00145208abf1b1a362c6e4c0091991345638e8005199a37246e380091a29382600283b31c11348638e80051c5e3484a578d68941735dc6c08cc91416365a7a7c6bf0c5e1adc39b949b2b0d051e0a381451af904ee6c6813b1a693cf602380451a7136c6a58821f042e52346ce8db09e77371c1078daa9b33085c1088d989e6b16ac51c4f2b8c5e189c7958694888f01c403784469e5756fc34c4f298ce6391a343c68728d11fa633987e89e3b0e045c64f1b8442084c10c90f89e1f0a8431a862d13a217ec34984132c6d27560a189d49def1d0c8f04aad984a09d467787db03d5275609c814720050fe655683f91e4606547fb43f98306060477b431793aa0c5a1efc3f907be4b8c23b4f099e0e1c948a84f078e461c848a6483d907a42c2764cec906253c16041808506953c067f081891e213b261c6831d86661c4c18e4e478d36502434c4b7787ee10047234a338d3619c4305431d94660c72487c249167d0e0e487838316ed2ec67648bea922f20e448b47d18df21f42100c20117613be698f8d3295472a8c559892915e13bd69e684609ddf1c2caaa84ea9bdf18b46f74eeb8442419a5d8c5b926a92ebe37986ff175d1f4637a8bb08cc7198c3e84ed7a3d24254107908c9d5b3f5c8cb84a523112ebe37d8bae96b73ab401781d72a712c065808b528fa33b5c5ad813b1f05141e3e8800086a33a0c3c183510a0e1a048c84ea18cfe11e2740ce8121c2100486a4e81880a0ffc86b4b7796ee0df45d94b4b806a00dc7d74a859d422f42541ca8515162a4c1248a828a0f0fec200917c8a0b141c2828086962717ac7404ae7808a010c77c45f38be6421a33bcae706c916ce2d9867696032ce45898249160122f627992bf117a1ca24accb490eda2d2a11dc23b12b11eee32b87ba9dd30a8c1cc490f921e2fdc5b3894917653b9665581f9174d1526629854918951d666438c350eb232da771c5730cda42ca5cec6fd173938f63828e3c9dbf318c9ea8c5c9d9f11f432c846892330a3448c4ecb88ca1cf25cec6ff17393ace3378eb284770dcc11d4ec9996209245d34ec38ed231ca760c423176d3ade62a824917113ace37e854925253ac636f83789d57275c5d44ea98296507a752c73d08ca0e6a5cec6f317393a8e44c87369d4331a4622824917213a763b48c04993f1db464f4e9b82d24d749648ba90a16275a74ccc671d2f1db463443ab995e1db46584355875626aa1a9c35306a93a463708df49d0f1d5c46b88d52c3a112a4ead583063926664ea9594857b0df44cc91ac8497092c15e81c09cfb00b4a854e798c5618cc3494e5f8d861ce2722c6b90d821ce26ebd06103323fe20cbc1971bae433a71acdd920c606947ec419d9e4a06748304e33a4b259ea5adc6631dae3e8a2fac29b2ccd042608485f48f1b027c81240d781ae087412c45fb8bf617e404341b7836e54ca347cb5b16a62d042708b248d131a3c344955884b309643c680f4832f375c0cb4e218e1a1cec35d83189bff0abc17349e1870227826f6c01b003e02ec127831a9bcf37b40c28de69bdb420c0c78f1c9baf375c80f8fef03263f8a6ecc199033e3fea183c103060e04c204ac6890129375e0c28181209537560c181811df107560ea81c09b0b091ca174d739ede412c0c490ce901b19c4406869a93bb045c30089d0836306c482249a193ba2682526ca4d1efe43326b6c32b1f3135ae195964311d5) (ReplayFast.packedGroup 6 0x36346c98d970e42127a06bc003001202c4795839c816318bc35f855d00271d7c25c400380121afc317800311c2030405895c7002502c635f862f11c2030400485790c4e15eca038605002718bc3138693135d000e2a28e51001200142bc857b0162000c0b780d7002607dc07a8d8b1992281c6ac8d97087a2a3c046801704a24e3a07ac0f500273944004862f0af215ec30293730cf255cc4418411151e28241028147002604ac02d8345131908160049373082228242bd85790c5e1814ab98a8f110619e4728821b00b604ec4c682050689086e6b6916a840b290400283b3131a25e40d587fd0f4e083c4be8ccd1aba0fb46e340f59482051c72880131aea081c1138f3d1319035e00184b702de02c42a280090af2107c1f980f5199236046ac8f731af6035c6be40f5828e18e4313827b067639440d587a712fa081410d902b1c9a26340238ccd1b6603d46ae421b828e189c31786970c7209ec19d8e51001200141d985790afe1adc7cc81ed0436496c1a8898d16be09641b588fc87e7107c2bc94b71b36351c313862f0d2e0cec1cc896506a20c048b543519ca200242bc813b24b6263400a8a5e800702c42a285410d9a05d41a8800303ee0b9c53e8d190c5e189c2b586930a8e1a620fbc0090d7e18bc31383930d2607da001ce2f1ca2002435f862f0af215ec302867924ae55cc4418e6d296a2a3c4bc800307261d846dc859e86a321cc313841f0c7209ec19d8e2f0fbe281c0d587a90c72189c13d841f0fbe18bc34b833b1c5e00141d9857b0afa15ac25c855507e6336454083508973002425d441f801218bc2bc86270af615ba001ce2f1ca2002400285790af612e430284110cf2220c504812b1b1633247048345000504ae00283b3148225e43fe8e3719a1028e00485790af6303c05140b18a8a15040b98171001218bc36685790c4e15fc2b5854701624e84175841f2b3a4ef401189bf1a321a643498bbb0b8e020c095868f0aaa1da406049bfa77a1afc31783930ec203041c38d831ad2060c67e4699801215e42bd86050d31107e36685790afe4e8417580090c5e15ecab98605083e346434cd4a516be1a3a20fc0090d7e18bc1c981f78ec212ea085c0050072290468140b18ad612dc004862f0af2189c2bd869910e60e6430280b1277a07dc9d783010aaa0e42058c005076618e431380b1016e09dc085822d007e107c26f93ae935f002498f497992f20d140d587ab106e11e479d4979800a00e40338d03107211e46c540a3801215e42bd8c76802718dc31c801319f6028a439c0090c5e15e4313857b0d3218144b294dc8f0b0c544de475589421e1236ccde31b960a04684467f92f20012113c227044208546da42279bf2084c6e84205800a383c66a83ed1acd002610285790afe089c366800905ca4e8431c8a73285e2a3a32ec55b0a6305bc42140098a62002400e9585040a324c1138d19126e14c610286bf0d6e089c39c8009083a29cc28589d0844f0d0400485090a62089c0a982050d7e1adcac2965f01f601e40bd45318c720024113816f0d6e054c10286bf0c6e1424498817316ed089e1a0862700120814118873502a600141d98637192614c432e946320d229a420c82271502286c33f465d8a62081451b8531040a324c00482310e6a054c81480e714d22a0450d865d0832089c33fc03f1b521b6455f805b000a00e4681465d801208141188c932052039c298873510e636a436c8a4102a629a454080050072142432e803f157d14c600485610a620814649862700121cd4317869310e636a46f88a0714820cdc0048735000a0ecca5d80390af615f42809439150219745058137261a343a298c205192640a407381710012081411881530d7e1adc284855b126200fc4214205873a0d040048205000a0ecc2989069083219fc82d80e92cbe26e233fc0090e6a081400283b30a6241a411394b10c5e18dc365857b0afa14042af94390a5249445408a1b0db203045058a7a8a63151410242558c72189c13b8005076615e470c8de31cca36bca37825484b31b342bc82e51b363e644df89af0cfe496a095c12b03ed081610286bf0d6e331c39c86270c5e1a540048005007218dc365857b0afa1404a1c8a1b15020964298855f044e14a492894b10db203045208d03026e1d547ee8d551aae28d469e453180120814663850104b21afc35b87390af615f4a1c8a810c4e18bc34a800500720cec4b289cb14fe1d54439916b29621b6432e81371aa2352c21d844e84b3189c31786950d7e18dc365816f0ab61584470853106762594060854902e6387c6f28d7119c6351c12c4205943e002466386270c5e1a541028419095e05fa50fc0090ac20816665862f0c4e1a64663896502fe272c35f86b70e7200242bd857d0a0250e45408205045a1f7c05b88d0840b15ec31786270d3225944e58a7f000a0ecca5d833b0c7215fc13b89a300fa0814a5886d9143e113c21d8d29094e524a665ccc712ca1afc35b87390c5e189c34c8009000a00e42bd857f0afa14042ad88e12872272c52580c11502152453d8e551bca399c6c9813d1b623f3a663d50f00112dde051801303ed2afe09e81371a1d113e2278c109417001401c8a0a94f7189c31786951a2e34c46978a358cfa152250fc0050072363c6968a0b948204f468149cb800a15e450f89cb077e)) (q (ReplayFast.packedGroup 6 0xc4c4459f80064a522bfc0030bfd115e00184568afb000caac457b80064f9a16bc00305ad15e6001954689c7000c271456f80065072005c003001513e6001942488a7000c229431b80060c6a07ec00301f9134600184d089cb000c87344c180061b4225dd353263d12e63298651158112de47d8d5a895b0cf419f8a16893f1c1430844798ae61ac44bf444f988e31545c48c5109e60e040fc913085eb0bd4620444798922e1c61c866b17890bd63b68c4280a70a3c0fc85c700a60bd2219cc6d070e26d220fc6d50dbe32221fbc3930e790fce31686350d2506f6387867503790fb64379540877b55cc14d880d12210d46153897e868b32bc2a58c9c86771db461b432d86d62bba18ac15913690bce427876e84b3153c62342559e0e3c248bb4227a4aa0a6cacd421b9c8612943ec420792220a6c1238677073908163288fc51956329c5aa8aed1dca072c71489a70cda08e487b843310c907de3b6876b196107b660d8b83186212b428c41b7991e2e9c6118ee5023e406c80c843d1d11067e0cf954503220634781419f9ef643aa0a3c54f248104ee6eb8187031a3f8205fc197017e38d480f8fe28257064c71a4121824204ac0cf8193034e3c2a095c1211bce41b40cd8f3082430484095890920c504ae0c381911e2504866f390ce82270cac6ff410b8d7626c207ac76b184e2c8c49d8bbc800b0ffc00240d7880e3a82060c3070fdd02fe0c38dd8816b1bcc3e840a384d206da050c743017d01a6371864080b700e492e401792c607b200ac0a11e65004e29b8974801b0fec27c400989422062002c43d01b2545c41984788007002435f862f001a004c00a855f0ebe0304001847d263d000e0068013002a157c034805b0c5e1afc3af80c10c6e1b2c8fc80030a52002400280170882028c0958ce28147004c0068009088e18bc0358071090e006c2fa80bc80d3014436586bf23f20024223804d1aae393c7028e6680b71b2c35f91f90012111c028804f009a000c2bd8e651b9639241de8f34802b00242238051009a1b14034805b08fa00544de8b610a76007400d80090af2288c51285cb1429016e03480030012111c028804f009a00141d986bf0c5e035c05a905b1a92016c0518d1d09424ecc49f405b9436016c00280391cc2355c3aa8e4e80d31b14004844700a2013c02680030af639946e58e49128a3cd2009c009001a111c31786270d26004a00bc0090af215ec4e789c90b96271200ac051009a002422386c5137a2d84027857b139e272407a84f32765004e0068003000a0ecc83480d7009a012c0098015002e10ec6828d8a802b000c00283b320d200242238e57087626da009c00d00a2013400186bf0d96044c1de91f913bd003600180090d7e18bc31b86cb0c4e15ec2bf800d002a157c294875f0182042c09080131b2e26bc23e869519fe02c4a4394ad1afa1c8c61785391951004e0908015001a004c67f8a1b0c4e18bc34a8a09016210644e88a41000a00e435f86cd0af615fc099814d00d2081c1138d02802718bc35f855f00250486090801482571da424f4121801215ec2bc81210c09042e317800d002a1afc2af875f0182000c00280390c4e15ec2bf8d8f135e290433c8cff1c9201241fb810b1cca1a5405894871bee372c11381430e4636ea085c005000633fc72483f7009219e46c780090072571c53a934f1316378c6fb820d045e050ca558ce127961b6200bc0090af615e400b8c2705e630b200ac0030ad2042c3178627001a1a4c0958003000a0ecc83480090276005472b843b089e4c7c0608555001d04ee0018a7e8217042c006412b800600342b481138006363c0858e65000a394c1ff8a41001200e435f862f0d9a15e4313857f292a1a4c4d78e490cf603040248c650aaa1d843918df7275e3b241c98d511c6609546f18137296237cc4b182510fc1042e004862f0af2189c2bd95c70add03d600485790af6303200ac0090af2028c00a853b0a6e3072006c003000a00e431786270af615fc2b3856d19fe044c00682d1090603d42aa812b27ea016c09d94a902421a54b2d9487294a089c930885702161d9a095c0030ada003423e82d10c5e268c09085f481eb000c2b68a7f001a159c67f86bf0c5e1b2c366862701ea1564275814922d63e6450b832d02420b94115869482430024adf8be481eb000c2b68a7f0ace33fc35f86cb0ab213ac0bc812102fd003600185670ada33fc00480050af215ec30289af0182155407a93f5001a04ac250874f1c2504ae004857b0af2181409540f5801215ec2bc860501ea19fc095c0a30e9e389207ac0090af615e43028003000a396c7328d2d094a028a06bc04d00a2002422386c5137a2d842bc80d70169000e0018051009a002435f86cb0a8a03d48fc92cb0f0903d62a280090006111c028804d00e215e42ad855d17761b1405a89bd16c2035e68e801514c902d63628009088e014402685790af628ec5308a6d05e62d82058c0eb08322802001c0030ac2157406b8b6501d603d405884830536596c4e88a8f028e52940a480b4816302c400140b596ca002400280390af6016c2608d75016a081c50483151b523264af593b281eb000c06b8b650aba15842bc857f1c5e02c467f84e50226282414f829b03d2336407a81710216281a07ace2f0c5e1afc3af80090d961b3435b889b0216) (q (ReplayFast.packedGroup 6 0xe641cb930928e2055c0af81630c6a18cc2a3855d0d621cdc01782a50d9e50041d891b504f62fec9b088610ef22334183849f95724ae45904307abf2300203bc057263a1c1c3a0853300ee4ba42b5936d247a0e2c183849f0f3258a4ac9886310c2219c93a85d4893f127c2cdc54b187101de98e87070a8a14cc2a38077093e493c431886110ce1b2441692752c164c742ea427b8dd2197c39d859b069226e44eb80b709564bc413d45d58c8e17545e4852f02b2223458145d58c8e1b4c33486ad098b1b7c2468bcb098a2dc49ce8b10898b57e458682a716d9127e24f84c50d42218491c44c5893e1b8457f8b0f166e047c1bb84c4893f2f0c5c28995187101de211931d0e0e14cc1c5939728ce4c24a38927b07320e5c0ab817102be058c31a86330e6e1ac428d802f28020a9436788610ef20ec446691b50b2a01dc1ed848d08962cbc95c8aca88971b7cafc932f170d0f6e59492b915850cee0af8fca80af015c2a08c530ed6150402b8c5682830a9c4cc8a5081eb1be49c540578a8a14cc02b833b02820f6c3b58bbd06fe1da4632870d26fe0cdc39d86e901e90f6e3b58b8d177a304437f896e82830f6c0a0854d0dbe1dac927931f10ce1c349bf83370e7a1cec93a85c70dd213d45f689a516b1050632884230a9a1dac5ec815906fe474c3b4836b18ca4dfc0a043db87b61b7c246854d0ed6493c98f8b8d19ae1de430d933911b64c64473935d17950f6e211854d0ed62e345ec81592d290cee1ed80570a8a14cc24f844b186a2f04323852f164e4dfc19d452f82b21b7c154836b0ea200f4461862126ed112e24f86510846123422585d502b2583c01e886310c20db41b586c9107e14bc5b38c6515ea4c5c81c8cb68a5f19442118159007a0dac1b696350eda4c9c65c8af7055e14ba2eac9550897194421186df0e1a4dfc19b873d0e76171c37484f517e22d740ac844a89eb108c1df84e11a76151cb56449f982a2f74643865102b246645ee937f16861b841b5875111864704b1843db8a8a301c02b83db171a33ac5fb8c871a6625bc0ac86f119ce4d621edc3db188911e636f876d176a2fe40ac8377243d11ce1a08edd17521cf408b84d487b727841ed444b86d600f21edc6df2c0e2f421dcc4232635015e2a280572a964d2c1c48361270a0e641cb815704620a8c075856b263e151c29993ab11a607cc9b08779119a0ee459392b9158107ce60a8b4315b60dbc6fa405780ae4c7c0f943b99c764c9c3b6836f15ed0ab62a58c9e84830cec61a41f398ce3a5c02bc5450a661b6402b81f3048215341c3848d0ed62e3459186ff054e19bc74342418a9a1234927876b171a290c37386cc83e7015c3b58c4082831dac59f40578a8a301c29985450db207cc622824118ce2cd4123870b096a1d1402b85470ad65acc24c840d2d2e12bc2438cef184a01f46e78aad2836055cb148c5c80af1b9c02b864908461c74927886310c220b441f82ad077e5124270916512b6110c0e485d5028211cc5019542855b493c43086e7091a2e4462e939d0dd24bb463142418a66151436c81f3188a1c2c32a8b35048215ac3b0834909321034b4b8c67084619a4568829104724ae41b788cb1ba6228a120c5330a8e493c3bc88cd25722b420f9c54503e6301a11ec70508f107ce2a285410db21f7c24f8251069a14cc143856b08de08f4aa886e7091a493c430884903e62e3464e939d1c7a1c145f941f38dce493c430883f15ca218c44e882d0846123412386492426110c05283b307720efc15683db0bba0dcc4f98241175a0a9c6df870508965a9472e8d9109ea03540f99262855b218c44e88610cce4e741568bac87b732d433482ad8cbe3a1448c827a847b2d9c5a6854b04790a1e2a085588483493c431882d0d92582c64a423da49e2184424886324e248342468b4d1612255c4a987850fa21b7c71d8705023e2d8c1b884c7050e4cbc40583db048208f415647df982a2d0c5cc8c6f0dc2598c153848f0a961c14430932f1b4a212464192d718f9127e2a286d90dc61504299849f0ad61d84a2a923d2aa21e245938ac106de06fa3c4c6550eaa2bd43768b668ec33b2c1ce449f8a66151c46986470eaa2c9c60d8b8315820dbc24f4755891a108c92788610ef21e243aa87610fa30e045844789a49e1de44668861091a1e143c486ed15491e2695c884915c61c1471e92d715911e1692788611092218c41686c9091a2d3458487052c164b5c5ae4755a49e218c906877910c2108c24687550ec31b9c3b08767a73a1b2c11c8aa48ec31bb4579475596122d8caf08a948ddb0dbc71d46e3982a2d0c6378adb0dc20dbc9d646d98a82278c76e83411752045c39e84d5125d1b4660a8b991906108c44b46558c92195457a46cd854e4ce2365c5730cda1e22356c23f27021ab485946c7971e07e463043f799820fda183c6c728aa04bc183873d1206520a362c4ad25411afe5c78c43179e3ac4567419f833e1c9415a44b7896e205c6ca46b7a7ea210a1d5d31f07551ac61c9835e8d3319c451f469782b2474a001c0031ded1a1600186848d0f000c343468980063aa233fc0031bd919de00186888cd7000c731409580060252320c003201118e60018cc48c6f000c5a2462f800638fa313c003197502a600180a8860b000c182461180065a1a16ac00305a9181600186ec8bff) (ReplayFast.packedGroup 6 0x1b74893837325a6151cb5487cb0db25ae42e385ed128e09ec17a86a103de3ef44f3427b928e09ec24682930baa2f2c5858a5116d50a4e270924f1c762b24430836d098909ee4d089c708fe0cb2103c4730da615aa0f0cb9917ba49bc4608ada80a7078462281e1172215140f08c070a66151402b805303c21afc13d8c6905261b2c41a82068d971afc2a280570a66014c0f0827b18d20a4c3b3856b0a8e493c3bc92190ca2108c56882390d963b7a3b3c483095a25041ce83bd822e2742149c6f9083e14cc149829b1b0a24441ce817102e64f2c05b822d063e3c1401f88430aba0ef434d821b0b8e151c43a872885272b4459a8651084612341b792b91c7600f446481871afe0a4a13dcc69286a108c328876716f214bc0ac8b09007a0db413d8aa48ecf09245e846c5a4322fc213dc29b147e1b1431a86710ad650c42a3827a8d7f150462b81e180a6150402b85450d7e1d9c92a829b1b0a24441038373073a05c49e580b703c220d4914831f25563c145d782a5007e39fc3c28769172e320442193350aba59fa3c2c7692c9630123b3c5450a8214cc3b395671d861da4355cad91826194c2a693a70cde08e446c88d52166217c35592388ecf15143b387690da3301451e8b8e8d7f015c02986bf0da21a6614d839d063e49541b985450a661d9c3578769091a1b7c74e8b8f0ca20aac4a4959516661a6463047678a8239fa368c76918851afe02985330ed21afa357c769179d0de65f48ba506f22baa13dcfc50cb6108c328924f04f6218c2e386930c6a19948e888a3047e2fc20f7cc3315520dac545405380ae15042a2853303de014c9a396750d5d0cb655d8ac9065a2a32357c6ad040626841c888b30ad60bd436f8205138e0df4351847f15191ab663a8ba715da42145f546a1977222e455b437597ba55bc0a0405383de015c1c88053116615aa029c5410a8a14cc2ae805284f7493c2708863196a4d5c5d6414197ba22e456d4053872218ec92a898f00a62474aa685ed23b21c2435c83470d36481c01280291fca567413d40538a8e1c7433c814100a6123436f85590f3e0dd41c386af179622e455e437588461944927964910c60e1c352969d0d59014e1c3837511722f2c0298bb886eb2adc0298ad68283371425c8375091a1b7c71d8b05028108163cf85588407194c3288aba83df015c2a085450a661b342b586d10406267c36985590f3e1c2c10386a103de0dcc36c85c718762ffc2a382050cde1d9c46c88e70eae1bfc5d147678d9249c43b3420596aa08141b78aec8ecf328c5d0828f19411b667aa89ee8da70d0476e8ba913ba27ba368d54d0bda1c2434d83930d411b36459848509060fdc6864203869a015c38e85410cf215142a3855d0406123436f85590f3e4d4c38582070d420dcc356814118021abe47388d716f64e7458e4141970630c40a08b268d5b1b7c2118651249e38ec431877911b61ab433788e725261a9437f88a304722a82356d24f10c620b43bc8861084612343b788dd10121abc57986ad19691abe365876704720dc2356c3bf2caa5122101c55d0a8e015c2a085450a6615643cf93530e16081c350837304062fea350c399072e0a7c150834914f23a8c35d83f306bd080e1018c3f00a719bc211857311ce236446b88d524e236fc42f91a72472014c54e4203990631f45a1820315b5081e6c28171040d014e35780528cbf42cc465465586d62fe2324cbdd168631bc37086488c3738ec603437597ba2e6430d8375047e4d741a0839d051a1b4230dcb9912922d0a13dc2d702e9015e03b805704f6186c2a28541183e1944299930717ce0dec351969916a1186e2a0951308971db462a42f597aa267459c427b80ee09ec2a08c5284f701dc02b854505ea1504299827b0895145e124926f15d5112e2a083070896126675b8bc688971504183838b24f60e5c985844e860f1db4639427b8c8e4c7461d86df04f62e245e38949165909ee1c59467072e0e6493d8635063e1ac41528b89188e314424583812b2901de02b85450a6601dc13d8307260e1b5c2c3892d264a4c4c2a386650a2e218c4339275180619443568bcc860f15145c682f5264231942a28307089609245de8bdf092f598c94d919c889731ac5ec8995182109ee03b80570a8a14cc323827b260e161c1c685472552112c24b86a10a5e1db459244978cd2186a225c64708962ee44ce8b1e889710d4225849706d63ef224bc76d168109ee02b854504f60bd62aa871125d215acb598499081a554c8fd849684f701dc02b854504f60bd432a865e8d431db45df465f8eda301232ac6690caa584c30d46558cd2186c310c54b088d186e323924f10c6219c3b692750d5a2f3a17ac07705e9112e3b68bda84f715141c5939724420e641cb81570a8e0bd4afa886310c21db4602848d04620e2c93d864704f65a2c15192fb054a112c630427b8cd23ce411b90b30ae6318203bc0570a8a14cc98e951304f601dc5c683070c36304460c8dc11779186e78e8b8d0ca2188430d464986d64d12310c651179a1b7c29796651691186e59f86a317b10c1e1c588d3244109ee383855525d215ac9b596b302521264015955280ef191c02b931d0a8a14cc03b827b060e191c2eecbb70bab1b7c2978afb2cca2c82183cbb9163e25245be427ba63a1c1c2a2853307164e5ca33927b2442)))) (q (q (ReplayFast.packedGroup 6 0x81c02b850b0a1214042788533043609643b586ad0083010417a835306ee0a1a1a9c3750a9631ba17acbc117c6152c91d929b12950a1e36f82ab2cca11fc571404196f22e645c18b9f154a1b7c2a5804084b3081c02b85090a16150410d85010a662e3412c8bf7190e32746e086ac84b3081c6758b8d00ae140498685410ab615241c8898f2096047c8b4822797be0dac5a4421b93ae5a02002c08b0009081e01385ed0436081c63f421b804e47643e685ed0e12002c2b085010d3621ec73e9206832f4bac481412b832e04ac05f41f5aaa207d412c4027804e081e28585090ac22744a87869c83eb1534aa841f382b20d4a013c00b2c4e005c19b8c7f17ca15aa00bc55d0016015c2a085450a66005c01381f502820ef42ac41418a8e14cc0f9832b25524a841b981410ed22f6c45c8ad883e715742a281f305364954b508373073a070c18f8c430ed22d0c45a8bdc83e710d42a381ef040a1da45ee815903e508166098fbd17b507d67618c74804f151c103820526ca089c36e894713ce07bc17a825f0ea20dfc46181590fe1005e2ae854700160bbc02b85410a8a14cc1438719002e0ef410d8169055e0cac95482532ba24a841b982a119f627446ff88eb124a0fd40b78173044639b418c84df0af23d1431486310d260f6c2e3802703ea113c0ac8d630e4a35ba0fac00118d20eb40ac88b91ab6358c6af8af103ea16c2013c447004e1da46118aed06fa329a223cc2117d22bac652837d86da2bba10dc0570016157414385330a8a150400b83bd0a8e111c159829b24aa55ccb508c250d360dcc1ce817102e64f2c05b85c708a20cd418085fb043619443258c290ed230aa10dc37d089e05643ec821b1c82341a227c7690d8a2f021bec68f0a5e0eb45fc42b385261da4159876906fa113c4d290350d45113e45c8a92888f15742a085450a66111c14d9573184a1a6c1ce81bd016e0cd4328864b0bf63072223c53307b3080c0de43bda70e0e2431a8a4f1bde48dc37782a107b5005e2a386790e3a081c1028c7f26ca00042e38227128e005c149938506e60eb429788b911e62b24543823f1c350eb65e58ec111ce46fc8d2432d860a1da41c382b30cde056445c897715c10c1625c8dc51c762f042978b2685672c645df86ed15650a4e6e2861a837b0324013876901a326745aa40c997d232c44a18b52804f1da45f54017938e251c36f832d047e0dec3d0847f12f6230c3548b55233e2292005c27b00ae014c149927b06e64ba42ae85470e1e15140b486db123a5aa43a087530cf2150429996b90716030400583ad23b606f415282b307b2546471980172b76257c2e385ef07d6009c6f480c9049e3bcc343839d01a20c7c16b86631f660c141de844f0d421dbc36a844717262b4c9378bd2888f1b54247923b10c21bdc6d185710c3e2f5c4588b94877b12641de821b0ede111c37c8b86888f123436f8729116e217c99988a8877b0ef437b876e877b1b7c45e876e860b237c44887af03563b5c7409260801700a400b800a852709ec02b80530526157483586c3090612b41ce83bd05cd0a4e13d816900ae014c149838b05623ce41cb83990a360cfc787429380ae014c2b58293088e113cb5c827b0a8e5aa4299830506e62f0c62188b90daa2e6c54e8a2f2d550c16b5c81690ce61d042a08cdb072e0e64361833f060a0a8467d83db0ba911ce8b5945505cd111e149805300ae15ac2a3827b2d521d4c33c85450a665ae4262847319b65ac4060820b093e111c2e3869b19f60e4c00c8ef302de05cc5d583f91cda101c4ea8723044200041794447888e17745bd86df1c7613d454d836d16e9177636f9665176e13d424b8bee8bab31e40b78fe5002e0baa28dd3971e7205bc05182ea898b014c02b827b052615ac2a084732d62126224fc6730cae1fa434983930bf259ac4714473ad7205a433987410a821b0c3ad839707320cfc18282a119f631e40b782eb07b6028c00b877b1fc90f6e32b85fb0d250a4e02b820704f7015c029827b086a19ccb5485450a660a4c22783db248a4ba42b5908b0b362f0c91e847302b20a6c2fa839d0b8e4ebc0df836b15fe2abc59e43db886a5aa42a285330a8e1574b5c8473272e055c5fd84230a361de446683da88e707bc23986a107022df2239d3451bea05645e9444f8a8230ea149d6a90a8a14cc22782930aba1214835924525d2422c06386f10c4210d4262849f05360e749d78afd0f3206fc1b584732be9127e24f8b7a898b25bc5db924f08e713144304293886a5aa42b596b90a8e0a4c4a384730bba1afc2ea8b6a8d7f251c71d86bf160e486458146bf8a5e0dbc54b449fa49e1de4466849f15361e8457c45dd928e17744a38435249e38ec43087791092233435f8a830f422c5458892cf16311afe297836f1f3646745554293a7aa0a4c57e8b7b093f38ec1b78a9a8527195c2468517052625bc5db838b272e51c498481572aea57d41d988610ef220fc46684a9093e13cc6024517a49e38ec43085171656125c5994517891a0dbc9ce8adf092e2bc2227c5410a8a14cc227855d248a1262227c4352d525ae422784731602271c28b8b7f174238e454f44738ce60e2c3bd927b07320e5c316829f1e0a182c349444f8fd24f548eb844f0716126213dc05700a615042a2853325a6157413d42938e0a1c0c60b427b94c6) (ReplayFast.packedGroup 6 0x66695b892913e105561cb839d06e647220a3c04d11d105061c08e0a81a30da415e40c98262040c23940b382f605e49e5916b0f21026e7e68938808306440ce4017812a010404d829f054202fc00b855d090648f450b8395024a14c40aa4017812a026c05f85410a8a0a6c020803d0a6615ac1de8547002e4f54b388947028e02cc0de40bf89fe140c4e8409b8082026c2428483072a0e7204dc0410136094c2a08545012a00f4299856b077a151c00b86712ae60f64059c2b30281026e02080950ac213fc04d9573184a0e7405b83948137025401e804109fe051c2b08def270e15042a2853301360dcc1cc409b813607bc6e2876901661534159409b886a026c3b484350166153415982048167080c064409b89721d44461885d23822f440f980d080830254005850309fe15844e8869d1bde01041ce93ef046a0ac4af7808701364b12020c1770722010204ac10f012a589c2c3855b00ad0256087803d012a015c827903d01660e24aa58ee8816700f4087809500ae06642ad85410a6602cca75904f24a606fc98f83ab0e9a02fc3b68655264d02fe6438bf70a5e2d9a059c03d021e025402b81990ab615042a2904f0a6602fc12880b3108604840a693f52afe0c04185830f285614340ba839d083a09bc70186ef0ade07d447d81ae81674f2c06280b302e902fe98f83ab017e0c1437141998ab60cac1298925022655fc0b78198817f0eac98f82ad00a902562a08545021e00f405f81b70aba12142418395028e07d4299809502ae0e5c5f2839d0712458414d81e107b20cb42194095a47a07d442193f5073a05d425b809483c307d425c81bd05261b8a0dbc0bf0a8224ba0a3c253065e274205fc10f007a1584827855b0a821514299814702de53ac92980bf022606fc14d81b707124e1c90e83970c5a547434941b78e9a37140f787690192153419641478ac2156c2a2814727ea02fc0ccccfb1085051e82780c710860534abf850d004628c414d959d02e9043e005855b007a005408793710a8a150498f8e97171a31946578c87186a125c64e410f802a002c2ad803d0a824c7c2a28259286a34cc0fb8479233100560058561007a14cc2a08015021e151405f829b173a1da462a86d10d55043e827855b248a1d142b084f1261a14cc2a2810f02ae05bc0b8815f24a602fc6c281bf028e020c0a98941056a0e5c1ad835d033211c43918af706de2da20ccc41f0b8e1a1c21083a7075e066426086ef27aa475c0db86e303da07d45098517058e2c220ccc71b27aa485c0fa8d01058a2d545938b4322ca2d720a3ce6d207a491433c84f1261a51e4a15850d1dfe3a0c1fa841d03ea11c40a39037026a0ad43918221196230dc64491650bcd051e0b482b112022504b1b80a30d61043e42193cb018a05d4011824d02a257bc08c40bf84e61a6a020d3ef0735005600a8533007a002c2ad85610a8202fc81e904f261a1514020867320d64ba43b296b90d86051c0638393108606fc0b782e703dd010663a9435083e31bc0f08286802b00f40058541017e14cc278855b0ac240f48278679261a151402087410ce641ac97487652d721b0c10481470726031c42182b51de60054207816f02e23f946f4878d16ae0b9c73695b30d0e3e1474184711e361c8c34082f280830e445d89255008102fe005855b261a00f43a98387072202fc3b4810e817f00f41c3800b209e15042ad930d0a661b7c34c8753072202fc3b4925306f215346b9414794623ca2087cb97028e31b202ac549068900f610380570a12142c01e855b0b0e140429985450a824d9402a810f18ea30546378199050f152c324410f8a66081c02b855b0a021424285803d0b0e0cdc2a2854126ca01540878be317d606642a582f50609043e299820700ae1424285803d0ab6161c2a2854126ca140402a810f0c8e15042a2855b0b0e14cc0cc80d102b21b7c323837b0d46487c59341998e1a142c28485010ab605a41578253236e24c40b786b6821f2fdc4998c87186a32bc32881590a5e14b414340558ed624cc02a8c7117b20c54635405580aa2f7c5f38eb3177901562a48055191630640ac86510846592c35294ee80ab1b7c37e93a711aa217c3ff877726b622ec3d08b511d562ba201ec20700ae14042a080550436142c28485610ab60dd41be8545261a003c299837f007a1f7c63a403da61a191c00784f10dbe043c6478c1b169a108c1d683db13ae1e24571819906de00f21edc39d0e6a3b140c684c2875b19a4323800f075a275c571836f257208e46a0865e875b0e7439a8342821f5ad4382811f021e152c4a58d53108e217c9ca924f164d043e08f87052d6a308c5aa82a7047a242c655810f194d0dfe1a082b11752553c172816f04562b74421437d86ea150402a8647040e015c280800f0436142c28484f10a662e645cf8ba70dbe152c2a28b83084648048b28a1307662eb408686e92a9e1d544eb950f28f50dd63b5805485eb275c1ce410f8dd217acac485c3021e0d0a02ac541040e015c2ad821b28a214042788b8d0a8a0bd46388c6b190e19bc989805485eb0bd464e8caf186a4a144a542f585ea322c60c854926bd0bd624582f486a7122c4a58055108e186495242f58cde0152143caf51d562d9a10dc541040e015c280855b04360966974800f171a314c620933f12de2f3210dc5410a8a)) (q (ReplayFast.packedGroup 6 0x11f432c863b189e0134010801d009e1514b57966f0a025474397958f0632118c15b82af015207ca039d67708fa39e42a28ecf0cb2118c2ed85690ada1404060806f0042007cac7807304de079c1a08e450136264c07a836d120d03d623e85450ada03042ed86590d2659dc73c8ecf00de118c010958f00e609bc00f81e70ad20d0437487390de2263c1b981c30a8e0294332828d120e09743e4919f0eae2812060d67708fa15142b6850b0a12274204dd2d90ab101de25184f680eb155410140418cda07e4ade4013802601040cc838d07161c1c10d95210aa618cc10185690a52142c35c80748083004c38381b703ee0aac0cc838d07160dcc03b8159270220044028779043633ec020809b1872166c382811f091e276a04dc5372bea151c10240778332004c01e81990026010403b800f0a1614244e88c5280ef004c1c9873d04661c1c39d86e903320e343a0824f0ace15b414d875d07ee106c30481ef0b8a3f340dd8252808314042aa8566802b27fcb4b4013802a004c0cc838d008219e40cc838d2d06043a020d549001e082200ac013071a010403b838b071a06dc0fb8013002a010406083730a6645ac08d82ab0e8210d423f937d0fd6026c07a8c650ce60a6c91281f481830dac1b6809b95060a6c4878c6480ef45acaa481ec8083004c0208cfb037e1d3c2a085a28083154c009401989963f8200ac393002633ec1c680150eba19d43398c6500325a0c0644019856a067c391826b08e100561c98199002633ec1c69065018200542a9906b108606fc361874f05ce05bc2d14015a0ca005462c8553021e5a2200ac09b2a4e29ba009c1f7036e0e341c58013002a0db4020801909320c1a020c1f7036e0a6c575824915a90066632824918e10056009801518aa1db42404015802607dc0db838b051a005414d8e4b100236fc4948c51188e31ec10340158896314a009c1b703ee0aac0cc8393071a0a341b98159002a00649878803100a49d49068779119e004c02080770eda003c1018547239e1d1c78a8c4c80ef319437c86d5055624a403b9313120901de2a3854b25d2325a020c15919f615549748203037e140c27f91f313ae01043f34019802a06dc0cc838d07161d041b5836d0e9e07843888cfb0aaa4ba43af86250032080c2b485a30a0613fc4cd916b13ae3d44541401980ee140c27f89d7150605a413988431bd205bc2a2946d003107860cc838d021e06dc0fb874f002a0e341c581e124ae02ca0f0c36b0e9e1d241318959018205a41b681590e820dcc2d187910a8e1d743ad859f03c219841dc8bfc84c71c1478c420584064c342d1401583ee06dc1b9829b002a0db43a796a903c305641558dcd100a1de428c8ac4802b19cc33c81b702b207dc0cc8393071a0e2c3a0875306e64c3c4018801100a49d494788490ef2233c00996a9002a08142a3875b19f6473c29c874b04fa1dbc44887af03c2418483d8f1102865a8a0f0c29b047e19cc3a0828d1bd207845518c0504c61964674847d014a3bd42cf427d808213b441e87250642252c5fe86590b3e05a459b4041a0c241ec78880410e4a0624840907f09b63f82126c54b13f107de12681b7071a0dcc0fb829b171209f41b68a9a84fb08fc47b8b8483ef0e345c681f704b109ce2b7912c84b31db45c742538cc2094a0fbc19907260e341c587410e0e07dc5c681bd0436080c39d873d0ada093c3ae86e904660fdc23d86610c1207bc2368fcd0376094e18d827c849b154c0cc838d049a4894b41424d840602540078569171a03ac23e8483053627440a889a28413154c10141b7871a0e2c5b6819907260e341c581b70412093410d824f037a2f32127c7610ad9093610481b70e0e06641c9838d05320a5444c800b04061cec39e88d10eba1ba41fb84d50836520c0f78f590b8a09147e6888e841306dc0cc8393071a07de14d82a1053e2264005876111a107d6276813102ea05e401480232b3a093c22941b783320e4c1c6838b03ea0a6c0db8bcb03ee5aa410341f781361c3c9748cfb0aa607dc0f083f9161a0c845e742078e1e19cc3a095bb0b8a257c2f783eb13661a1a0dbc38b03ea081c3ad838d0b4a475c0cc96a91cd207dc5e781f9036e1c8c392828f110a2f145e3884d1295081e0fa944703320e343a08205802a080c2b4930d0cee168c3a781be8407002c2b341f5871607d20fbd16b0aaa02540f641f5979e1db45e641f3ac56149c0bc41ef8cea4ba43a096970aaa02548f694d90c8218442de409b844a026a0f6c4ed02f1078614d867525d21d047f2878d1c6656ec2f4868d0dde18ba0dbc393212e067492b9013030241c20ced0971e7e062480941998716264c1c9838d06e606640ce81b706d60db449588f9263a4a844c081bd8a02003a0dbc19d130a0db447c92a10eda26020ced2b700e20a340ce836b06da08fc0db8a7112a224849508c651a4a231499d8a64836f0a340de829b036d06f611f891b124e07e433681550fae1c8caea41b780d601bc03882a31a4a06dc3b6894c836f08fc027933b0eda29b453081f90b96260c8528183155d06761b587070e3a0aac025823f033a1c0c49381f90cda05543eb87d51b7e22043ff82fb0b5e373409c85c704420ca439c87f302d21e5cb2f95d703023b820ced2b713e106661468199033906be8648f690312410a0cec38d12cd) (q (ReplayFast.packedGroup 6 0xb5cacb427380da01ac00e801b003e0084037807105ba154c2b381bd23ed0666038804f00d6121c2a2804d009614fc4218c79033209ca135d2b7009e01b4010806f00e209ac23e86732c4e0a1c14d85f50c160e74ad1834a850f09ac33996272d52013c23e92b7050e0a4c2a085232cba081434a899302ae171c4f88aaf12cd0a4e4f292b7136e194414989f113be3b8c4319662852708e4483428784d6013c23e804b009a004c845855d0aa629341438a0f0a762702143c5390a6e26ea135d2b7009e01ac03780710c1a121c14382a300261514036802100de01c405d817b02fe0e5c135834b26760b6c1e985bc84d701b4038826b0b0e154c160428780e2013c03584870a8a01b414385670526155c6a1429380d601bc9b8806d0096013403882dd10850a1e038804f00d6121c2a2855304e71d04027806d00d601bc03883990eba0e2c16e867f02f503065fe811f12c1013e02780c113ed013e027876b1409013e0608021003e006c00e91f7009e1db44fe404f809e09cc95b801d0036007c010827d132647dc4f889df001e199c32392b713e21c042b9856b0ada151c2a9854513ca26dc4ec848f02b2583c36f95af1c760d3cada427d80a201342aa84ce809f09cc95b804f009a09f41c5876313e238544ef427d92ce09ae389838f04d509ce027804d06e609cc13e838113021c4c478427d86e609cc13e829307020a1a149c01f009a299c15b831c850f1db44c2427d86e61c1c135828684e709cc3b6837b135109ce1bd89ad256e01340378381204e2572060c0c104e609f466d8713050f0e044b3427d870e2812139c0c104fa422c2a98273050e26da139c9e519b61c4c84591272aba4adc2118539055a09cc36a8a71130a07e414942ad8ca201bc89392b700e219cc723828d19b61c4c11b89f1112e259a139c53921165574139829380a2013c0269017225e44cc2ad88ff226109ce29c86512116151c66d87132aba19cc95b82932476218c3bc88ad119a09cc3d0823f1dc655cc48d429392e207e451c427d940a1da450289fd04fa0ab2143d55d224e01c4036850d2d5d03d629c869681830a1c1b98293055a281406089b70ce61eec4f5870713b2562c4f288ef1c7603d40b48936855b01443e689f1004201c447388d711aa20fc42f8073004e26dc4ef923b13ca15044ec83cf0ada18f42788a5313d50a1e4fe806f00e20a1a149c06f00e209f44fe82878ed228140cc92b71e5109f62a392d3140a009c66e4273979607e44ae426b856e1fb2131c6c10d8601b4035806f00e21564b12816725b23eb40bd425d84422f82129c9d9043714ec2d1420982f659e40bf420781d202f2102c5530a5507de3378c3c83eb3c5c0bc41ef8a4213020f6c159091e0aac1bb82630e9236f20f0c0570ac906ee0a1819f81b6261a0bed0a71e92060c83a40ada082060486340ab8ada15a4268951c80bf03e409684d900bd02760a893f522d603e47cc900b099a18e202fc4cd05ad016e20d8a5a8013067c0128247283606dc33081bb09ca442492b9471111e06d40ed81ad005a08ac4fa80bb086209442a295971f3204640a794e32b0a020c099846108fa0024ae286090e3a33b42d284b500b6017c06a82e080bf017c85c90b51e46342c85b84a10802027404583c710a5017e055805f1e5a400c84f953b05e2084c3e1878e80bf13ec032805f080202b484e8ffd0f1e0bc43e140ab90b2214c3e2897d015a02ac02e8f1f22da3bc202dc71d026605f40f68ef303c2016c73881891d15078674481891cdd016e10981e103120bc473a8e7b0942016a0f0ce931d1e39ac01c80cf2bd505f674a8e2d1d4d0026041800907d64cdc4cb400982663bcc12382510b82141c9c3838b0406156425a81e103de00240d587a91a3e07dc0fa8edb02fa3b320fbccb31db23b4ca148ebc83eb07d42048ed483eb13ec27b84a118163b42004ccf3019e33c473a8e77074200220f7cea703db1d3c74f41e183c203540668f2f0e9e3c920f0c0ad12fa1e9c0d585df118d06ee123888f033e076c01680bb0cc218cc2a295fc833f02ec123819f278906de15f815f2555067e2e887db017615144f4817b07960cea0a3c55b0015046e348856c81eb493c430883f28920b2c4ad40278a021c2c01388f50d72191439e80f50d36120c24289b881eb1404013873d04621c2c47a86b90c8a31fc1a4800b142e15b2054c339024a3bba020c6510dba1d42013c0410bda140405480270ad902a6020850100e61b32020c6010c061404039863b009a012c010801b00d601b40a38623085e01042ae8685136e02a4057c5390a76283a054c791149a0d7416e404180e626dc280856d0a6601ccb54879f0b8e188c0a3854701520134385805109d612242f6804106e602bc91c88630ef21b2446d88e71432328c52c40af948e29245078c8d11cd0106280856d00e61e7c2e38623028e151cb5480a9009a1c2c02884eb0d9e1224375806d00d6007c02586010c0617b43f68c7902de0b7497d835f10fe251c11b8def05d60a3436e80af12e629241c38703008102be29985472472218c36489eb0c86162448681cb127902a64e98a2d14aa138453540738a8a25a4054807308fa196428580f507ce02e405740f5818214042ac966e81831c1c66d867300260d6204dc09b015301cc2fb85450849026e38680730bee) (ReplayFast.packedGroup 6 0x17e6bf81371a8204f468d81431bd6051470881331986017a039c5770ae20b0c16d81d11b3d01a60268057009d010639d850b00a20e7201dc47d00e628cc1ac401180762b4459a836f00d20a340208b3515a2072c00885810a8a0e74a2d910e80d3010459a8ad106de4ae4465928f29ed010629b8c44807700442c0850f0cc2002405d854500760d4200cc751118647049c44011988a2cd43728c070a6a12341df801906fe004402084a90e4231a41bf8011180e2cd424685350222564c0ab92ab0d861aec37283bf0032010496a84a88083091c29a83bf0c9a108c24682510b8e1b942b8884110761b2441691d110ba38c49c884430c4a196cac981c30392029404680d902ae09d405392ab28361e3c15286c3056e20843d891ff0b7e02d402085c90e062eca020c64d084614d41df8443080e582c2f2401186fe301c1df864d0022010442086c9105a38c49c881c3014a582c4538bf68083301c59a848d0a6a0444ac98157077e1b942c084b100d220ac416886b1196010471840698a6a01a2088c3bf0dca160443188610ef21b2441f88cd1c6212c4020c2cb0081004600c8b350dca143c08885830022230c09f8c152bfe0dac3a8413f8022230c59a85810599004600c81110b0a2cd40e28583006e0dfc128858110ba04fc21181b31456090c29c836b059a3a4491c88cb02b605742488010848706cc5158b3500320dfc088813f238216140e28583006e0aa412886e50b0215c414282610f62124424985150a22108c154836b059a0d5c4658243002320b4008844308921e3c06c80a684c328ac211885d0d4e14e4166851d1196056c0ae882d0886112420380d904c2326a142c1b314562cd400c837f022204fc211885d0b0a07142c180370552094437285810ae2123c3d88539059a12fc28e88cb0746056c0ae882d0022110c224878f01b2326a130c78f101e00441d185a907c506ce59a8019022204fc42e960e827f30542c1837c822308fc59a8581036612345fd811111860b32088c1b3091a2fec3268423144e28ac2498491166a0aa437285712382225429c836b12f61d441ab88c902ba1f944b582d3027e04443ca8771050a1e1a0d9cb3505521b942b8826103661ec2130cb350b02230c13082cd8a720dac0204261982a0aa41b592a683672cd41c786f1003215c4211864d112a169c3268571084622543328b3510ba0aa400c85c70dca160429c836b0082147413088cb1192056c0ae86c90fca38c42c582d3059a28ac64183b7027e04442df879503e206cc3b8438f8a1e305432595ff0a5d0dfe5688b3506de2cd40e58c070032160429c82611c7238a451583bb06fe00f464485d3002e321a1bfd10f218a485ca2d913d0376453a00cc019180d0df629b852e84ef152c2a14019966a09dc622848d09c214d467b86e508460fbc278846f0a8e00621bcc1791f320da213bcb3506f2321c5fd853906fa2b6c13b836b17ba24446c2954b038602945cc956510e221e443e882f051211bc14795730ce2320a13bc53906fa2b6c14d865b0c9a1b943a888cb11861b248e095650386244413b8bdd046e4de21bcc379180d0df654c92b886f32cd4651894f10e22174ac98535091a33dc21186e507de101406c837919361e4c41c847686f32cd429a8ca310d6232495c40198cf200620fec1fd03810dd62a688aa86d356ac3c84367ac5615ec0bc41d583fa07521aec2452b310d6e17f88ea86a356840bd434f8e3218e21a2c0950ad90cee34d856d05420a7c0264339873a004c1cb427d84fa0022196c0c11c8d07860a682be81fb03f4b01401980320782054c0190151051e00c81468407006410140098032002203ac01900e90c8e00c86cc802f006400b40538032014a087c019021d02fe00c80be84f7006413d400b8032002a02bc01900ad0c7600c8766812b006404a403d803200f2058c01901610c6e00c8f0e862b00645ad430f803217ca183c0190a090c1600c8e9a85f70064b2d42f580320e52179c0190c6d0b8600c957880f3006403c40a18032028216ec01919090b1e00c8d22858b006447642c180320d9a15fc01913350ad600c83228567006465e42ad803229e2149c01914dd0a1e00c899084fb006452e42738032181a135c0190855098e00c8a5684a700645254205803229120ccc0191451058600c8a1c8183006450b40af80322802043c01913f501c600c816080df006426a406b803248c2028c01913ad013e00c88d0809b006444c404b80322742017c0191399008600c802e803f0064043401d803226e200dc18d1e4d00660378019009e15742af806b08fa012c02689b7003624dc4ec853b0ed229344fe83f71751006e00e801900421bf49d388d50ffe235c6df806f00361d4c2ac804f0aba01ac028801f134a264c1319633093a259c1a889f080df01ac027847d0032008437e801d009601349d388d510be26dcb3189e50a82094a035c9f70ed60062010c01b13bd0076037801b8032013c03580710036121c013876913f9006e0278019003a006c00f802108fa1dac8fb406f99ba006600c8a0480db15041024019809e09ac0cc847d2b164b4c3e5855d00de01b4038806b05ba4adc026902704fa012c02687910e9e006405780c0833309ac03787070e82013c035801d00e2121c2a2819904e6519c1c5863507320e5c1af82a30d9e))))) (q (q (q (ReplayFast.packedGroup 6 0x381c1fd84fd10b221b40678cc11c4501ae278800a80bb010c01f8deb082601ac02e8e1080d703ac0a681e100de3eec106822b1c4636dc0398d9e807f08c401f405d8086104c0358d1b096a018402e80b50812388c0378123012102d6278805f00ee02d2048c04300c2330c1fd8e071d5e0e94a088e1d282606442be8cf880bb13c4021841300d612d402f885910a2347c3de886d103e1ea40678e23089a346c02185750ae602441f0805d01aa381c0928cd3074a3d4c6cf406b896a03ac02f814905f601bc00f8fbb1bd6388c106822b1b6e367c0398e110e4e10241f680ce8087010c03584b51afe3834708840501ba01848b580919c2235fc030805f1a36024405ac00b1c2d02463ee807680d735fc0358cf9012204040c18d6481230184098406b80d6334c048911280d701847ee8131014a54b2021cd7f00d637ac70680611986053420a80431c4640cc67c80b5025a13e428640b589a603ca021c14d01ba018402f85770aea088420380b51b3e08ac00f8add01ce33e4669804300665054045813d0ee203bc09640b58442018401b813d1d6a3f746b28d1b00ff099c0924073806e15cc2b88073027a361c412406b829608c403582c70816388c7038d7f1c1a03742ba85730cf60f7a035c0e319f235fc0c783931bf5018603f8db7020a052c1808dfb016a3804030820d042a08447118dd300d6038c07c8d7e80c3036468d8035016a3804082807f1b6e011c0308e1105de017c2bb857303f61efc3e280cb045a05146e9803f1c1a1014a0a878119a6034c088403f882603ac01f4145820a032c11682ef0aee15cc03f8db703f61efc06c8d1b006a02d470083011bf6011c0308e1100be35147068413007e35fc07280f9831e33e2065c2ef0aee15cc03f8db703f61f043db80b51c0204140a580611c2215c46cf85b704a2032c20284091c1a388c03782351ba6117c12b8cd281970bbc2bb857300fe36dc0fd8571020a03643e388930f8a346c01a80b51c02052c02380611c22017c3c080cb058e388c39085e281b3041403f8db705de15dc2b9857101f23e649ed82c31b3e083c9e940b5820a01fc6db80b51a3603e406c820f27b6367a05ac0611c22100408283011bf601fc6db82ef00be15dc2b984a5011a206c40e87c50f3a07ec10882831ba633e407192530169041603f8db700c2384417785770ae637ac10981fb0f8220540828d1b028a38040adc401011905166f5807f1b6e084c17785770ae607ec3e087b7020a346c0928d9f1bfe018470887c71126033c71184170b2a0f0401683d2824b15dc2b882c903a104160308e111bd60bbc2bb857300fe36dc10981fb0f8e224c0678e230f7e1e940a480d91c0235fc02f8ddb0356374c065823300d5036617785770ae601fc6db81fb0f8220543df804700c2384402f85750ae200e42008775078a128470b81731afe035466940cf8ae615c439382210812178a03fc3031bd6018470882ef00be15cc2b8807f1c461c9c11084090bc6224c3fd8326811b15d42b884a5078901fe1818deb06220c241778cc30aee15c403f815d06220c2466186b901b2056c0678dd300fe0c0c6f580611c220bbc02f804907f6041470680df011a38041d493e911d6367c7cc80371a360b24a3f410580c238441fd804900be35fc06d808d1c02569c1d493e9086211646cf94bd19a503660678dd300fe0c0c6f580611c220bbc02f85750ae612d426e8e0700920fec1f08825103e1fe48f282c31f32346c4728d7e819f033c093812500de383408284dd1c0e051406c4105819e01fc1818deb06220c241778cc30aee15c41a781050981033e03f83031bd60c4418482ef198615dc2b880cf02bb130431c81058a423e646cf8d1b059207443db87f305bd033e188830919861ae408280cf01b2056e70384110f65051606e8d7e819f35fc06a80cf19a604469e58cf881b3018470883fb009201fc1818deb00be330c2bb8571011a380431388eb1b3e3e6401b8d1b0efe0b247e0408d80c238441fd804905de017c2ba85730ae200e4a6b80670fee209c40e83e1078a13cc25283251a360b0c7cc407f84520c0c6f583091986017403280d9043208740828d9f1ba606d431385b51c02051408888af03d20524046807f0bf20a8a0a2c6b900c2384402f8cc30aea15cc25a84e3024a381c03783e11c1a207caaf88311c2e11dc09fc67900ad0446308826b075d02362ba857100de007c70680e719a610f423a406199860534030808d022236dc1818deb1bfe03641108219043a1ae408284cd1c46367c6e9841d05da06d4313850d0b1e2c4c2cb4111811a330c109820f042a04446f58d9f1c461c6426684d705fa17fc20e82d48223084c10a8deb2a3a388a079c1911c39023609f82ef0aee15cc0888db703f61efc3e0804700c2346c01a857529d635940798773011a334ca758d7f1a3600d402f957f005605e49f18e010ac2383406e83ff0ee904fe17785770ae604446db81fb0f8e209c2ba84b509ae0f947034111822235fa09ec4d71c0e012402f807307fa54ba088c14d061637ec0888185271a3592088c4d30326387206cccc30426088410c8db71c46367c184831103dd02d69ec8d6480e715d42b984b509ae381c1fe83e080c3330c04e405f8aee15cc0308d7f027a050c09b8d1b1bd6350402f82ef06063e646db87b500e5) (ReplayFast.packedGroup 6 0x5804292809100e201cc1c881ad061a0bbc38b8001179627b400280db01b209740ce821503f6340c3e081370852071c4be8e8b08ce54ea06cc43906da2af2002c9ed1cda20f406c8eeb206210e461740019cda3bfc06e8001000a036c41e90c91dd640c2002ce6d1dfe00141109205206204e421c8cad20023ffc2ec8ef081bb39b406c80db0e4600160ce85ab22b63b1c8a980051ead036e73680db1eb6050c0d58be10f4e084c4be8f47226a44e4a9e8ebe81b71d3c87740d9907a3bac5f08723219102f60a8804b2b2202fc9fa829f057e0a8420e83f3082a0a6c0bd80bd004a008c08c81692bde58dca99893501b20e5c19c839081b30e4c63c40d7809e0e6a06ac0570ad9031698f824080a7014c06240cb804e0d241a380cb0182547406240d3a77a495c0bd40cf8dfe227c8e540cb8692030419d40c58ada026c00540b58ed22cca050cb730ab1020604080831422245204dc04f066e0e7204cc04f1751025e155823f0cda07e41478aaf2732221c0ca828a8123126c1d8405f809e0e741a383490182013c1ce96270e0e41ac34d8735028e15b2029c349068e0302027c04f0026449a027c29f0542017c0278052811f1aec72f408d837238c2044c2c106c501fe12281d480ef0aec0148101062d01ce0b480a080d7081418a4067a1623fe4178909880c3057c1c84053809a014c08d873c809f017c14f82a106820184026827b009d01960b1802080c30d2414f80c080bf0a7c150833700c2017c18386bb0e7a0ab430080a90e3e1cfa030c2a1053e026c02683230689017e18393b880bb01bc15f873c80934c7c9b44047817609d43f185bd08260142022c1512855010e0118118807f015c2b34039867a5adc172403580920fec0dd403380c235fc0198e11007e35040c68e1d006a156c70b4035808600d46bf803f1a82495c6e980331c2200e4700818d1c3a13240228cd31c1a017c21f80471a3603ecac28ddb02d200cc70881511c1a35fc06e8cc30f4e1eac4be88370f36035c6cf8e2305b219ac268858c808f35fc6698e0d087e037401c8e01007e350402f934d0f4e1eac4be8797106e1f3c3cd800701ae09446cf82c30d3e388a022c035008602649e440439afe00fc0358d40806b35fc01f80451a8100ce6bf8e0d080a00cc68d803500be010c42d805d00ee385c01c8e01007e350441380471c0e1514a8c40339c1a101401f8d41030206246b28cf902de495c70b8dd302da334c019843f122e010a02ec0391c0200fc6a084b5097a536470340478aea15cc25e83e0807300e470885710aea011c20083c50942385c0ad8d1b007e35040b78d65030235fa01ccd7f0072017470640399afe15d42b8804707fe0f0c21e8cd30072346c2eb84a71c2e00fc6a08171008b06046b24039808e00e42ba857100ca388c20183c31afe01cc6f5807f007e3504022805f0ae615c40588dd3043e036c03388930cfa1782039cd7f0aea15c402380651c46100c1e18151007200fc6a085730442023c6e980731c1a106407582bf1f7608ac6db8d9f0e461acc2f188930f8d01960a8803900ca0224706806f1ba602346f58d7f011f00fc6a0804500be067a046c0891c1a15d42b8804700ca0f0c0a882b50ac203a470b844119a502262b88575008e019403983c280ff3834039c43d0876334c0b98e1680cb0ffc70680619afe017601f8d41030206246b2851319f1011e01c803f1a82206c40987c51afe011c1fa806508020ffc2018e111c1a388c0308d1b00ba0394035c18919f1018601f8d41008a15dc2ba80f10ee2062404493e519f1017601f8d410aee15cc0a882b314b637ac8b68db6808f35fc40e8039008700fc6a0804500be06040c4818b1aca33e46fd92571ba6036c033821d0422087c10b8deb1b6e388c6cf81b505fe4b0a01fcd7f00c200fc70894e109b635940c38e1c807f01848b58d1b007e380402f8401094a023440a881d10a61e7427b8097096a024201fc03f1ba6017c6bf80430f56376a021c0431c1a01842ba8823008e4c3425a84d707ba381a023c82300c245ac68d8d7f006a010c706803f1ba6017c2ba85731c2210140238e0700fe0f849eb8dea808f010c7068e11080a011c030916b00ba12d4a6c405d9c22346c6b288551c2e546422e8174808f01848b58d1b006a00fc6e980431c1a037c02f92b129c213b46bf8deb1c2212d410e8405016a216442b87bd10da0f549308125019e381c0238d9f1c4636dc0da93ea8087010c708806129c244b48b5802b0c9e05d2021c413007e374c02f8d7f00860174035814b1bd601cc03f81e31c0d01fe06d804907f6261a039c4f100c245ac005817e80d701848b5801f23e603a40ba405d806a00cc68d8cd3029203a400f4043841a020403e8d7f082600fc6e980610aee15d48f98129025e45ac6b2802301de040c68d8043006a37ac16389c31c4636dc2048047018a239467c808f0ee1010e011820d0086388c02d8db70502031467c40439a36008c25a8d650826330c2ba85730812033c444888b103e1e5c3db83e103a604947038e171b3e15fc22a8598807f35fc021803f1bd6018402e8fdd1a3601ac70881e11d6a08341158d6500fe367a035c04300c201747ee8d1b00d6385c2518073086211646698d4d012313b46b24073808600fc6f5806100ba3f7468d806b1c2e128c02f872529b2)) (q (ReplayFast.packedGroup 6 0xcdc9e081870631024e2808555007d01f614082f880ef42fc7ae8845030647cc83e404580ea0114b584071802600861cc80212116154c06486732a22449c03e80eb24f61d8c8eb8cfb051a01c403b837b012631240c589290e9e44ca049c37b028a047c62a8c5103f2063203bc37b05360e5c54d945506da2112038cbcb16da0e040fc909b1e8606240c68bce804301f467d8071171a03fc63c807d00e22e3407f845b02ba154c38980eb24f637a47f28077062e0084157809306260cd4adb817e81ff116c0ae85530e2603ac93d876302ca1d8c22d815d27ea05e2038c07d0ec60bbc04a807109da4c3409780d52d66585c62c407185de3c7467d807081d7011466d814080fb19e403a87410cf2025c9b6815d0ec6003c2b6811301d6061480e8707069201440798413066e515403e819928a6057c63c8a4d02da1d3c07f41138cf2025c9b6815d0ec6003c2b6807d030a53d4319862528a61c1c93d81130246063c39b841b255a16549798679012e4db40ae8763001e15b43838737083653d42578c24831f05a437484b303d600a4b154123812e488ca7a407d830a025ca7a863528a619e4116823100fa048c0894185812e53d431a94530e0e1d8c007867924f61cf439d817d08361ba4089957d0c12121c117812282fb1cf439d841b235105969fa80772c55057e02b812682271d8c007927b012e1c1c9b6815d024e4d0c0af811315122b2c5628ac70dc20aa4380824c82bf1c1c9a1936d0a8e1d8c5e28b0d178e2a9c370836f268a2edc162839a82270a441cd81130b9a0cdc276411382fa044c82e817d0226066c7904075828201d4007815f0282025c13e814100ea003c022838b02ca0d149848cc10e6d01d60a0939b030a01d20a0c96d260e312c97c8b8d18be07e41c581652646475c0a0415f871605941a2839728ca4072022c38b272e0e5c38387130e1e1c4436086c325f6058c0af816506be51c404a818f046218fc0108099054637c44ff80eb02fe0fc406a80450761063e11890372d163c1407c82a308fa04ea0c6d01709b6515489887252245062e62481f9170d03de07b805a803f0e741438297065a030400f818b095501fe07484190039006e0d1801a805f198405d846b08c200bc03f8198800b5b040028c2082770bec14d89a282570fa438a4121883a054c00f40fd8e6203f2056c13b015a420204ec18d025605d42e78121013a48f42b5418da79604820c5d3cb19f630920c3d3af27ea37fa03fc2b900fd0616280809681b72ccc5948b0d04922bf2061c0db018505ce04b8ef882e3159c15f856882131c4c73440f382f605fc08480f2826f05ec048817e824f48f42b641258a2615b208dc5550aa2315c3b5876918a6009c62a410780222d7207fc0d9036230ea042c42d0c7e1aec02d8503018207fc4cb859d024e07f4010407d810a01f424340f781fe1544083812481e304dc6d390d709463e7a064d627028d025e04b80f10a9603dc08d81710eda03245e792f918c1032604b80f10a9603dc08d811f05de12d40b8876d0b4a2f3c3638381071605cc1538b330416032480b4173891e08f436f8c4281ef025c07881710eda09649b19699166603dc15486e1091e0dec9ad92b518c103de3b6817104b24c1c5e740f182e21db40788c55171e154c2c340f182e20bbc078844a812f1db4626876d02e206144b680f70eda05c40c28b8f070219a40c39443179e31843638c550556025c0b99380830f1db462641858dae31320c0c6e7257505ce401867d244d05c633c80bc82bb156c02b415b88b216b20a6c26f0061052e0078587040503c607b855301e1041e36782b9020e098a0a2c54b02371c140f68747023504f629a95932422111209bcda70942129c7d141299d5a04a48c384a71fa904a6251813680b715442a080ff025215042a882532bb203dc71396232a92016c77c412d8ca21b5413f875080b7120c24291f10c6618fc31585512a56125409e85030182016c09686c30b26554c277405b8c6618fc096968d00b61682096c2dd1f7608ac49186c3038103de2a8812d0a8249243198e270cf25134832813d170203dc062821b009104f62a8952b092a13a427395530ac504de2508fd0825b19e42a08551289a03fca7083cd23e504a6a708202824b1c643024123817609e208dc2ab06ee123c30e8277091e594208bd5b10cc202ec0cc835d05c1044e0c781851e1904469fa811301910416957839c82072b240088aec81e703ec16b40f1801e080a04cc31d014637bc9c3831d013203e2055cf9103123bb204cc0a314620264158831d1bde0d9434d81690e8a03c4173815301560ba400f9297258903c60a8816f0a1a13442b440a381e2045c07980f126960ac417282a1063a05a4051836524a6000407cc00b0ad903ce15080f1063a0ac417d86b107260fcc995841d070503c6158816905ce0bac358833f01470c6c05140ef80720302072c06f0e6d038e390916281bf014c39e40dd832e0f5a06dd39f220a0b2c8a740d98a6e14e45fd40bda63e3a62048c14f2b6d01ce29c80058a7630ea000c0bf27ea197405f93f5053e054415f82a114d2012c20e83f3082a0fd414d9591017a56dc0b4963700023ce46b58005108a29341c0837b16dd01c642280058e9e2932000c2c305360a8483c8e6d0ad23bfc73c804f0cf2004c1c985590e86) (q (ReplayFast.packedGroup 6 0x120c00092a901f1008e14d804f0542000c1cb8021083e008c62b85410112031c51b81f5150a0cac04840378846301a018c003072e0a6c91b814f02c9008e60393451c7631ba009c00301620e5a001c0070006004c1c980231bfe0abc197801701de00be2b68cfb0001008e00180070146004c1c84007805e000c0119353000e004c1c98391022224d40758037066100be003800307260e244a082b118b227fc8b5803915ba00bc0a38530805f008c0038c5900060ac401c9353002605c40438558800f000c0098393000e025c98f803109e201240208cb7009a3be449a8dff038604340a8805109fe10544928095005e031429d808c809b13c404b940d02ae059c13e87590755010681c883502e500c6003809718ca000c1c9805701aa00c475d806f03ca065a018c2550e9e37f4071915e800f0a6414a800300260e4c020830500d201341c8817d00ba3b7441a8080800b15a459d82088007004c0018063000a005c2b34005800a018c14d8003000e004c1c980170ada1a4459a8c6904aa0dbc56840058006018c3b480072d5e0e4c1508013002e244c14f856d0182052491e8b330a8e0a6c00281610aa200c462686fd057a2f3a002c0051eca0dbc5674063800e008a001c0070006008e00980bc80070a6c278800700260e4c05f800300460e44986816100c601943b48b3480cb0dbc54d83210ed21d3c04a8ae3023e40ba031cc4d16660dbc54d8af715b206041a98aea8047000c14d80070712008c018c195031d008e14d801300060e243b48dc4800702fc14d800700260dcc1468003166600c41048023014a4f2c1c4800102f2055ca758f650ed21d2c54a8b1b04721df494040038062000c01140318026005a001c389000602fc14d829f05420e4c10493cb0002244c0bc966d29d620f4035872304da51cc96f8f85063200a435e81f30d0e06ba001c033017e0a6c14f82a1000e025c1c98c4d00620bbc1c4809504124f2c000891302f210c4b36865929d620f47b2806b026a09b4a3992df1f0a0c640148fe50d7a07cc28780030d0e199477583270fe61fec43488910a7a1dbc07f8bce8063004c00b802380260e440b080bf261a08249e58559037d001e0278007004605fc0318007004605d4018810102fe013cabf805680c7140402b4031800e008c0ba925702fe00c4027815d037d008e0038031009e3e6401180ad02ba05ea011c007072605bc01182090e79008e1c98013009e495c0188f990046023c032829900c608ac0c28e2100d20e4403780092d65019607d818a80c70bb401bc5f10445008e01892571f3205bc7b281bf072620f4003871d0432008c2f880371d3e3c947fc813900ca1e3c3fa832705de475c033403784322b9c1cf8143035638dc3d480630fea062419382ef05e2475c7a04023872600c47cc9257107a08640b78f6515ce03ec01180070e3a004c01b839f028606ac71b87a907ea018c3fa8189064e39cc177811f07220634ac2800907ae3d8c6048f5e806f0e4c0188f9924ae20f410c803702de3d940df8ae701f6001c38e80131d3e3c947fc80cd011604e4032878f0f161fd43dc8783064e0fd41778067023a0e448ff818d005a06b413e825107a21dc40e783b52181019604580cd2a7a029c86182510abe1d82011cf990062013c00983930e16008c04192572b6e06fc0a889151d72555438a873b0be204ac64886b500c9023e8488f370312403a032c0fb072231640cd824b00c9020e67d814080470e4c7cc8031009e020c08c95b70046444c0a0408380f6054448a8eb90216020a035cdc3107a212c1648fb103123cda003c04f072602a4018800701ce004c1c9804d0a1614041198225052a023c03583910a8a1c340c38318800f4f2c073804f0e3a0e4c1c4814d015201342858501041a08cc112812f1de620f40a081bf02da157c09a80c306521fcc3cb814523c6001c7fc4145828a16ea061cb4b1f723ed47e7843681531cf406a823308ca017405d96b2806300c414a83930532013c061806900ba09f4b594083861e020c05440c380620a6414a804f00d20e4c02e80c32b2e5aca061c01300620e443868299052a013c0348393009a05f463f85c7277200fc2a3955500ba0dcc14681491c4207c429085b910ee11bcb59888f046e030c0aa8669197d05563a681550d0632fa0aac8a10fa60552061c76b24161bf4113406b809e004c1c9839118b227fc127870d0412039c03c8fbb0d760c647cc938d02f10186043816711a609ca018c04f00260e4c3a7819d1b8a0e2462c8031007a093c05982092b6e053406140318712013c0098393007a058412780b316aa01840b18209020e039c01890790dd208cc035419d8e921d3c1b9876b033a2a4401e836d162e0e240b080b3049e2d440ab85010cde25dc5a4419d86de0dac5588389007a058454d80b3049e2ba415381570a0228bcb2b419b8b6603ec13482710c22115c001816b04fa0d520c2c41d0309065e1c9962e832b0dbc599418f9f362cca0c6c04f0317316408c4187a81656720c2c15100a10536115814c83070c1c81b41818a9e1da462640538e6a014a0b2d6af001628da054c73f040202a2025c5452c2d007e025801e828b050c7d5934c828338ac6ea8f0082471da45674113853a4a7a07fc48b0dfa153c0c040418e1a0cdc0b4937f0a120102075c2af0e1a) (ReplayFast.packedGroup 6 0x8401b875b0072020c3a0803502da03cc0174035806e00e402780350112025403180b1134500d601b804f011201a46f480390ada013402b80210eb6018c3a080bd00ca027c2cf816b02d203ec1e78035176e2fec037805f01b60dac0d84035804200dc3ad874100d2018c01c804f0ada01942cf808900ae37a402680bd013e05ac07d83cf1fca247c0b482f3046e0494038820704a200d4010837300d201bc02f8e3301b6022c328807312f6038c0558bc3094a0b2c88a408b80e63d9201ac037009e02240348de9007215b40268741017a027c010875b00c601942cf805702d603ec1e781690a8e0dcc0788c3b084601bc02f80db17860dac01a4071806e1d040348039009e15b40448de9009a02f402cc09f2b41013e01b8039009e05fc027803700421d6c01c80690e8201641b3406b8002015202cc1690abe01c4034808300c6022c050805920f1013e034816d01f64fe403880370abe01540768041005d00de041804f040601ac000803680d3154c000808f019a020c1018037815214340a9802e8037006c01b405980de017cb45802e809f1c4c034401b81ae006c77d81911ff500de0738d728013002404b80988013013c004954b028d0026aa58097048e033c063804f0a8e05840228009036e0d34000808d015a01f4082802f014a0dcc2ac822d06964f6c0c1813302f203e40ab846f02363f3401b805901b203c41d9813d1d39016662295ff1e5e3d3414090a0806f016401b8c45091a147c431882d0512301a02cc05901b32fec29c82890fe220a202cc25101b23d947a687f11bb620a43d3880906e20dd41448b7a809f025c046954b005e016402740e78c1e0682071d05322ea44dc88d81cd1fa5037e8b5816d1085016e02d8c6e81af006c0c981a71de1035604b8501007d01460178347069203cc0cc80e9040e010c4d1400780a2001a03ac67900e9014e029800680030004003401f803e001a00ac6790029034e33c815e819f044c00340938cf2024a066c109000d026604c8006819719e40ad403f8cf200fa042c085000d03260658006818b035c00340c38cf20352060c0df000d026e04d800680bf017c00340a18142001a024c049000d00ee01d8006804f009c00340bf8cf25aca00bc017000d02f63428006816317d400340af941a001a056d42f000d02a65188006814f19e425740a38cf237c204ac2d1000d023eac58006811b2444003408b86b2001a044d6af000d020eb54800681030a5c003407da4aa001a037d627000d01b6060800680d74b4c0034069a0d6001a033c5e9000d0196345800680c719cc00340618cb2001a02ec485000d015e241800680ab1a6c003405180020e62027d54b0405006e0d2801a809b149c4d54049800259da020c235024100e6064815c806b194407a4033866e00ba018c0b90411001e0038c40805f0e5c001839c800f013c024804d171a047c0188035070a1bf424580410dbe00bc29b801316a20a9c003874f063e00cc17b402f805e01345c68049006200e40208055006a01441a984f10ab2080a028cb510682001a017c049009a2e3408f8039005e043c0039455207d00be0188035009a2e341ba8041009200bc5f3811f091600e402a836f15d206dc08781311a9e19bc067404d8062013401a404f80624c7c01a4041808201440188035069a0e1c0fb88d50ffe4d6c0278b3080a300c401c91c700820d34018803500724c7c027800716920cdc1b582bd0dfe2e32026c04d263d01060308bcc806301d45e6804102ae01b40188c52808300c4629802106e60a4c2a992e90082300c673852d159a2cc4a9381d906b6082a020c5410526154c01683c90a4608fc024802106e6109c5a386cf00a22b34329836d2502200c400928f1b7e01040f881c10386099405295fd03ba082445f40419f120102028c427005a150405d95fd03b6223a024c039189500c6010803900ea00c45ef838d00922e345a4824900263192018c0210dbe00c4b328041871a2e3201ac05700a2010465785370072015464e848b0222013c53b934b01662e341c081570e0a047c28c9049200a218443380031b7e21243d190231296131c0d4803500f9015e0208caf007201545b3804917ee015caa5836115ea055c1b78bf480af01046578b6700922fdc02885370072015464e848b0dbe2e34382811f054e4cc43d6861725722bd413e81b7186a04c405986510846353c0ab958080a300e404a404180c20104027c013000e0cac0b9404197ee00e464e848b0dbe2d9c1b582a912664d6c40080410066368a020c7050dee013c5c64039808200e46338769009f3194026c337000d01260ac837d06d60aa430a861306ae201cabd4041809214dc0208b8c8093016c6294007873a001c1cb40418072319c1ba84bb166100e60498c650dae2e34124803180ea2f32017c36b1f8d008e1c6802080272ea4001898e800300041508003072e11f42a2856d2b2202ba000c29f0002004c0184001805e008c3a980f9002e0a6c51b8039000100be011829f000648dc0608753002e00ba011c0230a8e013c001804900820e5a024c29f017e15ac018c031018100e614d80d28047000c011955d053e02fc01880c1002e15b2017c29b005e28da011c023009e000c010839700721564020c0952d0900e6001839700420a6c15085410112031c09d8a371b8a)))) (q (q (ReplayFast.packedGroup 5 0x3601480450a7600dc3b5800d00e500de3b580370052011429d8020806f12d404b8037007a00fc017802b018602140349455247a433201fc161005a014401f4029817600a4299959702f6024401740298a6600a4ad8922f008e04540ef8116805300a403980448053004c04b800100510036006805a811b0034083408b801a040a008c00d0021021600689e0802f003400b4083801a204203fc00d0e5501e6006825e80eb00345a74071801a3712037c00d02ed01ae0068ab480d300341c84065801a2f8a031c00d169901860068c6280b300346344051801a1562026c00d18ad012e0068b348073003458d4035801a2a52018c00d17e100960068c5c804700345ae4021988a003601a800d001f004c04b400d804a013401880750eda025c0108003001a02ec926805100720164025400d812e008400180230e0e003c03a8741029600e406180d3005e4ebc05f802f008a01cc07980b31e9a02dc06580a70cfa05b415a840d1fae465c82c8129001a463a028c02124a2000c6124031809a01d400787410042052c061813f012e1d6c028402d805e00ae015951d005a1584035402d8056054c01680a901921432016c0010057025c01e8097068200ac01880648057025c1a0802b00fe0822015c06306820d1c19b87330e5a0114007951d1dfa0194284806f00c25824ad9802b005a5614038862900d2164421f81e7016e3a32038c0dd07320b8c0bc406faa3a3b14220843b1d1a03847a580690d1206241a140699cb219f46ef40638682054c03140658a120072030c25b0cfa19ec89f405f8e161ba401787370bfa0072026c093012d0116022804d00420e3401a8bb7012e024c0de80f9017e04bc01e81270406004c3838bfb0e8200bc07980cb00be0dac58e405f828202440d8404d809a301a00fc09b003e00ba012c553004901160268045180d013674e876b007a03240174005800a159a00dc06108d1001e9b28389012e001a00ac373000e49f400a837300362884773401b813a006c06a9102802b0dcc003809706e60e5c9b2814706920d1c1b9805f131e0e6403180c3009a066400a40638a121ccc39680790411017e06480c4809f1544012404d80064bec01786bb0d860d24072401f866a007a014c541010e00942a98176804b00942a080f72a56492412985690ace140428186ef005202140eb806c80530354012c02904a60094b1193e51086006c0b3804d00d2017402b839105ea00ba026c5410ace094c012962327ca00a442181670036003c1c880378066025a014c54104a600a4abf8566806b011401b8039006a05e401b808327ea00d401c817b06d24f2c3a78140806b) (ReplayFast.packedGroup 4 0x6a008c003058600340178235069601b42b6841d003e001c00085c7007601140088071004a2bbc03c4011800600bc11a806d058600341a5856d083a007c2b48547000e003409186af001a171c068823b0de6316a007c003001a00bc11a806d0ada0104027904e801b000c029802e80071dac010800f00261dac36f8537003200ac001834d00ea021423f4003805e00ac00c8097007a004c007876b002214dc323800d011a008c1b78291002a44f40019166801b0c7c00c8097007a004c29b800f001a191c3b5802900e201fc01c8083059e44f408680a302fd00a604b86e90e8a00a401f402b8032025c01e80130a6e003c287800d0c8e1dac01a808b15361ba44a4806b0e8a00fc01780298e16140447a80fd0186558c02f40198026003c3b58007012e0cdc008801900621ba48c2802d2771006600985370dbe191c007800d0ed6001c03880188027025c00985010059004e009800d012e00f419b824e802700343b580970052004c01e80c3010e48f4042806900e200ac1a4807680570034752809680531dac026400d812e00cc006402380462e2c4a48030801b003401b876b012e004c01e802f0052018c01f802b28aa01941b4836b024a3d92014c097005e0d1c1a480130a02030c1bc819901224ac40bf80b7014e0ad420686eb11e9)) (q (ReplayFast.packedGroup 3 0x1b402a400980060002002c003000e0014013802d0181001600180070002015402e8049058600241018561005e40dc04089a3000a05ec9de80de8013000c003800100aa051c02e8049058600bc00489a3029e002c02182068017051c01782c3026d001e001800d005e001c03d833502a6053c044800b13460026001807d001201a2003c003002e000c017823500da0b0c006834b000e15b42b4841d0a8e007c0088067001e00340918769179e318437d80d0801f000c017823500da0004057856d0082004c022801100ce003c161800d0696107400f84f1000e0c7c2e38071009a016403085390dea04b2009c0030172) (q (ReplayFast.packedGroup 1 0xc004800b00aa017402b801d0169002e00080050006001c02980b4800f000402580058012000c04c806e8003000c000802f0006001400383350666) (ReplayFast.packedGroup 0 0xbc0008005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33823 : (runProg 6 (evenMask 217) (s33823,get4 s33823 0) p33823).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3927 := (m.poolC true [37] [1, 2] 1 0 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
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
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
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
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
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
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h15 h23 h39 h62 h64 h78 h87 h94 h96 h103 h106 h112
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u80 := (R u112 (R u96 (R u78 Z800 78) 96) 112)
  have u32 := (R u96 Z1606 96)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33823 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3593,(R Z7196 u80 80),(R u1 Z7 1)⟩,⟨Z958,(R (R Z4550 u39 39) u103 103),Z958,Z958⟩,⟨(R u4 Z1833 4),(R (R Z5658 u39 39) u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2709,(R Z6537 u94 94),Z2709,Z2709⟩⟩,⟨⟨(R u68 Z171 68),Z3787,(R Z7359 u94 94),(R u68 Z171 68)⟩,⟨(R u23 Z1135 23),Z4728,(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨Z2072,(R Z5780 u106 106),Z2072,Z2072⟩,⟨(R u64 Z2879 64),Z6734,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4142,Z7516,(R u65 Z424 65)⟩,⟨Z1373,Z5319,Z1373,Z1373⟩,⟨(R u112 Z2274 112),Z6074,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u57 Z3013 57),Z6911,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z706 15),Z4356,Z7804,(R u15 Z706 15)⟩,⟨(R u23 (R u15 Z1570 15) 23),Z5451,(R u23 (R u15 Z1570 15) 23),(R u23 (R u15 Z1570 15) 23)⟩,⟨Z2560,(R (R Z6310 u80 80) u94 94),Z2560,Z2560⟩,⟨Z3352,Z7037,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3645,Z7232,(R u65 Z27 65)⟩,⟨(R u4 Z990 4),(R Z4577 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1871,Z5684,Z1871,Z1871⟩,⟨(R u53 Z2735 53),(R Z6560 u94 94),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3826,(R Z7419 u80 80),(R u65 Z219 65)⟩,⟨(R u96 Z1228 96),Z5097,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2147,Z5823,Z2147,Z2147⟩,⟨(R u57 Z2917 57),(R Z6785 u80 80),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z517,Z4180,Z7576,Z517⟩,⟨Z1398,Z5354,Z1398,Z1398⟩,⟨Z2322,Z6134,Z2322,Z2322⟩,⟨(R u64 Z3069 64),(R Z6934 u80 80),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u15 Z722 15),Z4400,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u1 Z1663 1),Z5482,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2610,(R Z6362 u94 94),Z2610,Z2610⟩,⟨Z3424,(R Z7076 u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3712,(R Z7254 u94 94),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 (R u23 Z1039 23) 53),Z4620,(R u53 (R u23 Z1039 23) 53),(R u53 (R u23 Z1039 23) 53)⟩,⟨Z1942,(R (R (R Z5713 u39 39) u103 103) u106 106),Z1942,Z1942⟩,⟨(R u117 Z2752 117),Z6618,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u23 (R u15 Z295 15) 23),Z3868,(R (R Z7445 u80 80) u94 94),(R u23 (R u15 Z295 15) 23)⟩,⟨Z1282,Z5137,Z1282,Z1282⟩,⟨Z2207,Z5870,Z2207,Z2207⟩,⟨(R u121 Z2937 121),Z6823,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4282,Z7665,(R u4 Z561 4)⟩,⟨(R u96 Z1433 96),(R Z5379 u106 106),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u112 (R u78 Z2378 78) 112),(R Z6193 u94 94),(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6961 u94 94),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z859,Z4484,Z859,Z859⟩,⟨Z1734,Z5531,Z1734,Z1734⟩,⟨Z2662,Z6418,Z2662,Z2662⟩,⟨Z3500,Z7126,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3737,(R (R Z7297 u80 80) u94 94),(R u4 Z155 4)⟩,⟨Z1099,Z4680,Z1099,Z1099⟩,⟨Z1970,(R (R Z5744 u39 39) u103 103),Z1970,Z1970⟩,⟨(R u117 Z2789 117),Z6682,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3891,(R Z7474 u80 80),(R u68 Z361 68)⟩,⟨Z1334,Z5162,Z1334,Z1334⟩,⟨Z2234,Z6014,Z2234,Z2234⟩,⟨(R u62 (R u57 Z2953 57) 62),(R Z6886 u80 80),(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨(R u78 Z632 78),Z4324,Z7724,(R u78 Z632 78)⟩,⟨(R Z1496 u94 94),Z5409,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u112 Z2491 112),Z6246,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨(R Z3259 u128 128),(R Z6995 u94 94),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z903,(R (R Z4521 u39 39) u103 103),Z903,Z903⟩,⟨Z1789,Z5556,Z1789,Z1789⟩,⟨Z2689,Z6474,Z2689,Z2689⟩,⟨Z3550,(R Z7178 u94 94),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3599,(R Z7200 u80 80),(R u1 Z12 1)⟩,⟨(R Z968 u87 87),(R Z4556 u106 106),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u4 Z1838 4),(R Z5663 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2715,(R Z6542 u94 94),Z2715,Z2715⟩⟩,⟨⟨Z175,Z3793,Z7395,Z175⟩,⟨(R u23 Z1153 23),(R (R Z5077 u39 39) u103 103),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2083,(R Z5787 u106 106),Z2083,Z2083⟩,⟨Z2895,Z6751,Z2895,Z2895⟩⟩,⟨⟨(R u65 Z431 65),(R Z4149 u106 106),(R Z7522 u94 94),(R u65 Z431 65)⟩,⟨Z1381,Z5326,Z1381,Z1381⟩,⟨(R u112 Z2285 112),Z6086,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u121 Z3027 121),Z6915,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u15 Z710 15),Z4366,Z7813,(R u15 Z710 15)⟩,⟨(R u96 Z1580 96),(R (R Z5456 u39 39) u103 103),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2582,(R Z6322 u80 80),Z2582,Z2582⟩,⟨Z3359,(R Z7043 u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3671,(R Z7238 u94 94),(R u65 Z31 65)⟩,⟨(R u68 Z1006 68),(R Z4586 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1907 117),Z5695,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2739 117),Z6570,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3835,(R Z7428 u80 80),(R Z250 u14 14)⟩,⟨(R u57 Z1242 57),(R Z5105 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2157,Z5829,Z2157,Z2157⟩,⟨(R u57 Z2922 57),(R Z6790 u80 80),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z540 u79 79),Z4254,(R Z7589 u94 94),(R Z540 u79 79)⟩,⟨(R Z1420 u32 32),(R (R (R Z5363 u39 39) u103 103) u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2342,Z6146,Z2342,Z2342⟩,⟨Z3076,(R Z6938 u80 80),Z3076,Z3076⟩⟩,⟨⟨(R u15 Z731 15),Z4408,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u65 Z1694 65),Z5494,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2621,Z6372,Z2621,Z2621⟩,⟨Z3471,(R Z7080 u80 80),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3719,Z7261,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1059 117),Z4632,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1949,(R (R Z5720 u39 39) u103 103),Z1949,Z1949⟩,⟨(R u53 Z2756 53),Z6638,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z3876,(R (R Z7451 u80 80) u94 94),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1302,(R (R Z5142 u39 39) u103 103),Z1302,Z1302⟩,⟨Z2216,(R Z5970 u80 80),Z2216,Z2216⟩,⟨(R u121 Z2941 121),Z6833,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4296,Z7685,(R u68 Z574 68)⟩,⟨(R u96 Z1439 96),Z5386,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2413,Z6206,Z2413,Z2413⟩,⟨(R u64 (R u62 Z3171 62) 64),Z6973,(R u64 (R u62 Z3171 62) 64),(R u64 (R u62 Z3171 62) 64)⟩⟩,⟨⟨Z879,Z4496,Z879,Z879⟩,⟨Z1741,(R (R Z5536 u39 39) u103 103),Z1741,Z1741⟩,⟨Z2667,Z6430,Z2667,Z2667⟩,⟨Z3527,(R Z7133 u94 94),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3743,(R Z7302 u80 80),(R u68 Z159 68)⟩,⟨Z1103,Z4690,Z1103,Z1103⟩,⟨Z1974,(R (R Z5751 u39 39) u103 103),Z1974,Z1974⟩,⟨(R u53 (R u23 Z2810 23) 53),Z6704,(R u53 (R u23 Z2810 23) 53),(R u53 (R u23 Z2810 23) 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3927,(R Z7479 u80 80),(R u68 Z373 68)⟩,⟨Z1338,Z5168,Z1338,Z1338⟩,⟨Z2238,Z6036,Z2238,Z2238⟩,⟨(R u121 Z2974 121),Z6892,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z645,(R Z4329 u106 106),(R Z7738 u94 94),Z645⟩,⟨Z1505,Z5416,Z1505,Z1505⟩,⟨(R (R u112 (R Z2504 u80 80) 112) u128 128),Z6258,(R (R u112 (R Z2504 u80 80) 112) u128 128),(R (R u112 (R Z2504 u80 80) 112) u128 128)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z6999 u94 94),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z913,(R (R Z4530 u39 39) u103 103),Z913,Z913⟩,⟨Z1805,Z5563,Z1805,Z1805⟩,⟨Z2693,Z6486,Z2693,Z2693⟩,⟨Z3570,Z7182,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3621,Z7212,(R u1 Z18 1)⟩,⟨(R u4 Z976 4),(R Z4565 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1854 68),(R Z5668 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2722 53),(R Z6549 u94 94),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3799,(R (R Z7401 u80 80) u94 94),(R u65 Z202 65)⟩,⟨(R u23 Z1186 23),Z5084,(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨(R u57 Z2100 57),Z5802,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2904,Z6758,Z2904,Z2904⟩⟩,⟨⟨(R Z462 u14 14),Z4158,(R Z7529 u94 94),(R Z462 u14 14)⟩,⟨Z1387,Z5331,Z1387,Z1387⟩,⟨Z2296,(R Z6110 u80 80),Z2296,Z2296⟩,⟨(R u121 Z3037 121),(R Z6922 u94 94),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z714 15),(R (R Z4378 u39 39) u103 103),Z7835,(R u15 Z714 15)⟩,⟨(R (R Z1605 u79 79) u87 87),(R (R Z5463 u39 39) u103 103),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨Z2600,(R Z6337 u80 80),Z2600,Z2600⟩,⟨Z3376,Z7049,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z35,Z3689,Z7245,Z35⟩,⟨(R u68 Z1013 68),Z4597,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1924,Z5701,Z1924,Z1924⟩,⟨(R u117 Z2743 117),Z6585,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u78 Z262 78),Z3841,(R (R Z7434 u80 80) u94 94),(R u78 Z262 78)⟩,⟨(R u121 Z1268 121),Z5111,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2161,Z5836,Z2161,Z2161⟩,⟨(R (R u57 Z2929 57) u61 61),Z6797,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R Z545 u79 79),Z4266,Z7600,(R Z545 u79 79)⟩,⟨Z1424,(R (R Z5369 u39 39) u103 103),Z1424,Z1424⟩,⟨Z2347,Z6162,Z2347,Z2347⟩,⟨Z3093,(R Z6943 u80 80),Z3093,Z3093⟩⟩,⟨⟨(R u1 Z819 1),Z4420,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1706,Z5502,Z1706,Z1706⟩,⟨Z2639,Z6394,Z2639,Z2639⟩,⟨Z3477,Z7086,Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3725,Z7281,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1076,Z4640,Z1076,Z1076⟩,⟨Z1957,(R (R Z5727 u39 39) u103 103),Z1957,Z1957⟩,⟨(R u62 (R u53 Z2761 53) 62),Z6654,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R u4 Z340 4),Z3880,(R Z7459 u80 80),(R u4 Z340 4)⟩,⟨Z1312,(R (R Z5147 u39 39) u103 103),Z1312,Z1312⟩,⟨Z2221,Z5986,Z2221,Z2221⟩,⟨(R u121 Z2945 121),Z6861,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4304,(R Z7695 u94 94),(R u68 Z587 68)⟩,⟨(R Z1469 u61 61),Z5393,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u112 Z2428 112),Z6218,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z6980,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z888,Z4510,Z888,Z888⟩,⟨Z1761,(R (R Z5541 u39 39) u103 103),Z1761,Z1761⟩,⟨Z2673,Z6442,Z2673,Z2673⟩,⟨Z3534,Z7150,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3775,Z7321,(R u68 Z163 68)⟩,⟨Z1115,Z4700,Z1115,Z1115⟩,⟨Z2042,(R Z5764 u106 106),Z2042,Z2042⟩,⟨(R u117 Z2833 117),Z6720,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4126,(R Z7486 u80 80),(R u1 Z389 1)⟩,⟨Z1349,Z5184,Z1349,Z1349⟩,⟨Z2242,Z6046,Z2242,Z2242⟩,⟨Z2999,(R Z6902 u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z687 78),Z4336,(R Z7756 u94 94),(R u78 Z687 78)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5422,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6282,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3317,Z7009,Z3317,Z3317⟩⟩,⟨⟨Z917,(R (R Z4536 u39 39) u103 103),Z917,Z917⟩,⟨(R Z1816 u103 103),Z5576,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2699,Z6502,Z2699,Z2699⟩,⟨Z3579,Z7186,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3637,Z7219,(R u65 Z23 65)⟩,⟨(R u4 Z984 4),(R Z4572 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1862 68),Z5676,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2728 53),(R Z6554 u94 94),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3806,(R (R Z7413 u80 80) u94 94),(R u65 Z212 65)⟩,⟨(R u96 Z1222 96),Z5090,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2125 121),Z5808,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2909 u128 128),Z6762,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R Z490 u106 106),Z4170,Z7553,(R Z490 u106 106)⟩,⟨Z1391,Z5337,Z1391,Z1391⟩,⟨(R Z2318 u61 61),Z6126,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u121 Z3041 121),Z6927,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u15 Z718 15),Z4385,Z7846,(R u15 Z718 15)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R Z5472 u106 106),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩,⟨Z2606,Z6350,Z2606,Z2606⟩,⟨Z3417,(R Z7069 u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3696,(R Z7250 u94 94),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 (R u23 Z1027 23) 53),Z4604,(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨Z1933,(R (R (R Z5708 u39 39) u103 103) u106 106),Z1933,Z1933⟩,⟨(R u117 Z2748 117),Z6602,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z269 78),Z3860,(R Z7440 u80 80),(R u78 Z269 78)⟩,⟨(R u121 Z1276 121),Z5129,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2194,Z5861,Z2194,Z2194⟩,⟨(R u121 Z2933 121),Z6809,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4273 u106 106),Z7628,(R u4 Z554 4)⟩,⟨Z1429,(R Z5374 u106 106),Z1429,Z1429⟩,⟨(R u62 Z2356 62),Z6182,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R Z3100 u128 128),Z6950,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4474 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1723,(R Z5522 u106 106),Z1723,Z1723⟩,⟨Z2649,(R Z6410 u94 94),Z2649,Z2649⟩,⟨Z3491,Z7098,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3730,Z7288,(R u4 Z151 4)⟩,⟨Z1090,Z4676,Z1090,Z1090⟩,⟨Z1963,(R (R Z5738 u39 39) u103 103),Z1963,Z1963⟩,⟨(R u117 Z2782 117),Z6668,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3884,(R Z7464 u80 80),(R u4 Z347 4)⟩,⟨Z1322,(R Z5154 u106 106),Z1322,Z1322⟩,⟨Z2225,Z5998,Z2225,Z2225⟩,⟨(R u57 Z2949 57),Z6876,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u15 Z615 15),Z4312,Z7708,(R u15 Z615 15)⟩,⟨(R Z1473 u61 61),Z5404,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z6234 u80 80),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3254,Z6989,Z3254,Z3254⟩⟩,⟨⟨Z895,(R (R (R Z4516 u39 39) u103 103) u106 106),Z895,Z895⟩,⟨Z1765,(R Z5547 u106 106),Z1765,Z1765⟩,⟨Z2680,Z6462,Z2680,Z2680⟩,⟨Z3540,(R Z7173 u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3782,Z7341,(R u68 Z167 68)⟩,⟨Z1125,Z4718,Z1125,Z1125⟩,⟨(R Z2056 u48 48),(R Z5775 u106 106),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2859,Z6725,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z415 65),Z4132,Z7499,(R u65 Z415 65)⟩,⟨Z1366,Z5313,Z1366,Z1366⟩,⟨Z2266,(R Z6061 u94 94),Z2266,Z2266⟩,⟨(R u57 Z3003 57),(R Z6907 u94 94),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),Z4348,Z7783,(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨Z1566,Z5430,Z1566,Z1566⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6298 u80 80),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3337,Z7025,Z3337,Z3337⟩⟩,⟨⟨(R u23 Z935 23),(R (R Z4541 u39 39) u103 103),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R u4 Z1825 4),Z5585,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2704,Z6526,Z2704,Z2704⟩,⟨Z3586,(R (R Z7192 u80 80) u94 94),Z3586,Z3586⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3594,(R Z7197 u80 80),(R u1 Z8 1)⟩,⟨(R Z964 u87 87),(R (R Z4551 u39 39) u103 103),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u4 Z1834 4),(R (R Z5659 u39 39) u103 103),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2710,(R Z6538 u94 94),Z2710,Z2710⟩⟩,⟨⟨(R u68 Z172 68),Z3789,Z7367,(R u68 Z172 68)⟩,⟨(R u23 Z1146 23),Z5073,(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨(R u112 Z2073 112),(R Z5782 u106 106),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2882,Z6740,Z2882,Z2882⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4145 u39 39) u103 103),Z7517,(R u65 Z427 65)⟩,⟨Z1375,Z5321,Z1375,Z1375⟩,⟨(R u112 Z2275 112),Z6076,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u57 Z3014 57),Z6912,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z707 15),Z4358,Z7806,(R u15 Z707 15)⟩,⟨(R u23 Z1571 23),Z5453,(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨Z2573,(R Z6314 u80 80),Z2573,Z2573⟩,⟨Z3353,(R Z7038 u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3647,Z7234,(R u65 Z28 65)⟩,⟨(R u68 Z999 68),(R Z4578 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1879 53),Z5686,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z6561 u94 94),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨Z225,Z3829,(R Z7420 u80 80),Z225⟩,⟨(R Z1231 u87 87),Z5099,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2149,Z5824,Z2149,Z2149⟩,⟨(R u57 Z2918 57),(R Z6786 u80 80),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z523,Z4185,Z7579,Z523⟩,⟨(R Z1415 u32 32),Z5359,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2325,Z6138,Z2325,Z2325⟩,⟨(R u64 Z3070 64),(R Z6935 u80 80),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u15 Z723 15),Z4402,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1680,Z5483,Z1680,Z1680⟩,⟨Z2611,(R Z6364 u94 94),Z2611,Z2611⟩,⟨Z3467,(R Z7077 u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3713,(R Z7255 u94 94),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1043 53),Z4625,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1945,(R (R (R Z5714 u39 39) u103 103) u106 106),Z1945,Z1945⟩,⟨Z2753,Z6622,Z2753,Z2753⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z3873,(R (R Z7447 u80 80) u94 94),(R (R Z328 u79 79) u87 87)⟩,⟨Z1288,(R (R (R Z5138 u39 39) u103 103) u106 106),Z1288,Z1288⟩,⟨Z2210,(R Z5914 u94 94),Z2210,Z2210⟩,⟨(R u121 Z2938 121),Z6827,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4290,Z7674,(R u4 Z563 4)⟩,⟨Z1435,(R Z5381 u106 106),Z1435,Z1435⟩,⟨(R u78 Z2383 78),(R Z6194 u94 94),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6962,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z864,Z4490,Z864,Z864⟩,⟨Z1735,(R (R (R Z5532 u39 39) u103 103) u106 106),Z1735,Z1735⟩,⟨Z2663,Z6422,Z2663,Z2663⟩,⟨Z3501,(R Z7129 u94 94),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3738,(R Z7298 u80 80),(R u4 Z156 4)⟩,⟨Z1100,Z4682,Z1100,Z1100⟩,⟨Z1971,(R (R Z5746 u39 39) u103 103),Z1971,Z1971⟩,⟨(R Z2805 u126 126),Z6690,(R Z2805 u126 126),(R Z2805 u126 126)⟩⟩,⟨⟨(R u68 Z366 68),Z3892,(R Z7475 u80 80),(R u68 Z366 68)⟩,⟨(R Z1335 u94 94),Z5164,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2235,Z6018,Z2235,Z2235⟩,⟨(R u57 Z2954 57),Z6887,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4325 u39 39) u103 103),Z7728,(R u78 Z633 78)⟩,⟨(R Z1497 u94 94),Z5411,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R u112 Z2501 112) u128 128),Z6252,(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩,⟨(R Z3260 u128 128),(R Z6996 u94 94),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z905,(R (R Z4522 u39 39) u103 103),Z905,Z905⟩,⟨(R Z1790 u39 39),Z5558,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2690,Z6478,Z2690,Z2690⟩,⟨Z3563,Z7179,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3601,Z7202,(R u1 Z14 1)⟩,⟨(R Z969 u87 87),(R Z4557 u106 106),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u68 Z1848 68),(R Z5664 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2716,(R Z6544 u94 94),Z2716,Z2716⟩⟩,⟨⟨(R u1 Z176 1),Z3794,(R Z7398 u80 80),(R u1 Z176 1)⟩,⟨(R u23 Z1155 23),(R Z5078 u106 106),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u57 Z2086 57),Z5792,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2897,Z6753,Z2897,Z2897⟩⟩,⟨⟨Z436,(R Z4150 u106 106),(R Z7523 u94 94),Z436⟩,⟨Z1384,Z5328,Z1384,Z1384⟩,⟨(R u112 Z2287 112),Z6092,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u121 Z3028 121),(R Z6917 u80 80),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u15 Z711 15),Z4368,Z7819,(R u15 Z711 15)⟩,⟨(R u96 Z1583 96),(R (R Z5458 u39 39) u103 103),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2585,(R Z6326 u80 80),Z2585,Z2585⟩,⟨Z3372,Z7044,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3674,Z7239,(R u65 Z32 65)⟩,⟨(R u68 Z1008 68),(R Z4587 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1914 117),Z5697,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2740 117),Z6576,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z251,Z3837,(R Z7430 u80 80),Z251⟩,⟨(R u57 Z1248 57),Z5106,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2158,Z5831,Z2158,Z2158⟩,⟨(R u57 Z2926 57),(R Z6791 u80 80),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z541 u79 79),Z4256,(R Z7595 u94 94),(R Z541 u79 79)⟩,⟨(R u96 Z1421 96),(R (R Z5364 u39 39) u103 103),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2344,Z6150,Z2344,Z2344⟩,⟨Z3086,(R Z6940 u80 80),Z3086,Z3086⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z4410,(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R u65 Z1698 65),Z5495,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,Z6378,Z2623,Z2623⟩,⟨Z3472,Z7082,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3721,Z7262,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1067 117),Z4634,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1950,(R (R Z5721 u39 39) u103 103),Z1950,Z1950⟩,⟨(R u62 (R u53 Z2758 53) 62),Z6640,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨Z334,Z3877,(R Z7455 u80 80),Z334⟩,⟨Z1305,(R (R Z5143 u39 39) u103 103),Z1305,Z1305⟩,⟨Z2217,Z5974,Z2217,Z2217⟩,⟨(R u121 Z2942 121),Z6834,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4298,(R Z7691 u94 94),(R u68 Z580 68)⟩,⟨Z1444,Z5387,Z1444,Z1444⟩,⟨(R u15 Z2414 15),Z6210,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R u64 (R u62 Z3172 62) 64),Z6976,(R u64 (R u62 Z3172 62) 64),(R u64 (R u62 Z3172 62) 64)⟩⟩,⟨⟨Z882,Z4500,Z882,Z882⟩,⟨Z1744,(R (R Z5537 u39 39) u103 103),Z1744,Z1744⟩,⟨Z2668,Z6434,Z2668,Z2668⟩,⟨Z3528,(R Z7135 u94 94),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3749,(R Z7303 u80 80),(R u68 Z160 68)⟩,⟨Z1105,Z4692,Z1105,Z1105⟩,⟨Z1975,(R Z5757 u106 106),Z1975,Z1975⟩,⟨(R u53 Z2817 53),Z6714,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z3930 u39 39) u103 103),(R Z7480 u80 80),(R u68 Z379 68)⟩,⟨(R Z1339 u94 94),Z5169,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2239,Z6038,Z2239,Z2239⟩,⟨(R u121 Z2976 121),Z6895,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4330 u106 106),(R Z7743 u94 94),(R Z651 u79 79)⟩,⟨(R u62 Z1507 62),Z5419,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R u112 (R Z2505 u80 80) 112) u128 128),Z6260,(R (R u112 (R Z2505 u80 80) 112) u128 128),(R (R u112 (R Z2505 u80 80) 112) u128 128)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7003,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z914,(R (R Z4532 u39 39) u103 103),Z914,Z914⟩,⟨(R Z1813 u103 103),Z5565,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2694,(R Z6493 u94 94),Z2694,Z2694⟩,⟨Z3574,Z7183,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,Z7216,(R u65 Z20 65)⟩,⟨(R u4 Z978 4),(R Z4566 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1857 68),(R Z5669 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2724 53),(R Z6550 u94 94),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3800,(R Z7408 u80 80),(R u65 Z206 65)⟩,⟨(R Z1208 u32 32),Z5085,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u57 Z2102 57),Z5804,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z2906 u128 128),Z6759,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R Z466 u14 14),Z4160,Z7531,(R Z466 u14 14)⟩,⟨Z1388,Z5332,Z1388,Z1388⟩,⟨Z2299,Z6114,Z2299,Z2299⟩,⟨(R u121 Z3038 121),Z6923,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u15 Z715 15),(R (R Z4380 u39 39) u103 103),Z7838,(R u15 Z715 15)⟩,⟨(R u96 Z1637 96),(R Z5464 u106 106),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2601,(R Z6338 u80 80),Z2601,Z2601⟩,⟨Z3380,Z7050,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3690,Z7246,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1015 68),Z4598,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1925,Z5702,Z1925,Z1925⟩,⟨(R u117 Z2744 117),Z6592,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z263 78),Z3854,(R Z7435 u80 80),(R u78 Z263 78)⟩,⟨(R u121 Z1270 121),Z5112,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2162,Z5854,Z2162,Z2162⟩,⟨(R u121 Z2930 121),Z6798,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z546,(R (R Z4269 u39 39) u103 103),Z7601,Z546⟩,⟨(R u96 Z1425 96),(R (R Z5370 u39 39) u103 103),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2348,Z6170,Z2348,Z2348⟩,⟨Z3094,(R Z6944 u80 80),Z3094,Z3094⟩⟩,⟨⟨Z833,(R (R Z4469 u39 39) u103 103),Z833,Z833⟩,⟨Z1712,Z5505,Z1712,Z1712⟩,⟨Z2645,Z6402,Z2645,Z2645⟩,⟨Z3483,Z7087,Z3483,Z3483⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3726,Z7283,(R u4 Z148 4)⟩,⟨Z1082,Z4646,Z1082,Z1082⟩,⟨Z1959,(R (R Z5728 u39 39) u103 103),Z1959,Z1959⟩,⟨(R u62 (R u53 Z2762 53) 62),Z6658,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u4 Z341 4),Z3881,(R Z7461 u80 80),(R u4 Z341 4)⟩,⟨Z1313,(R Z5148 u106 106),Z1313,Z1313⟩,⟨Z2222,(R Z5989 u94 94),Z2222,Z2222⟩,⟨Z2946,Z6864,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z592 68),Z4309,Z7705,(R u68 Z592 68)⟩,⟨(R Z1470 u61 61),Z5394,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u112 Z2430 112),Z6221,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3211,(R Z6982 u94 94),Z3211,Z3211⟩⟩,⟨⟨Z890,Z4512,Z890,Z890⟩,⟨(R Z1762 u106 106),(R Z5542 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2677,(R Z6453 u94 94),Z2677,Z2677⟩,⟨Z3536,Z7163,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3776,Z7329,(R u68 Z164 68)⟩,⟨Z1118,Z4706,Z1118,Z1118⟩,⟨Z2046,(R Z5765 u106 106),Z2046,Z2046⟩,⟨(R u117 Z2834 117),(R Z6721 u94 94),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4127,(R Z7491 u94 94),(R u1 Z392 1)⟩,⟨Z1358,Z5186,Z1358,Z1358⟩,⟨Z2245,Z6050,Z2245,Z2245⟩,⟨(R u57 Z3000 57),Z6904,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z696 78),Z4340,(R Z7757 u94 94),(R u78 Z696 78)⟩,⟨Z1553,Z5423,Z1553,Z1553⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6284,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3319,Z7020,Z3319,Z3319⟩⟩,⟨⟨(R u23 Z922 23),(R (R Z4537 u39 39) u103 103),(R u23 Z922 23),(R u23 Z922 23)⟩,⟨(R Z1817 u103 103),Z5577,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2700,Z6510,Z2700,Z2700⟩,⟨Z3582,(R Z7189 u80 80),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3639,Z7221,(R u65 Z24 65)⟩,⟨(R u4 Z986 4),(R Z4573 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1863 68),Z5679,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2729 53),(R Z6556 u94 94),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3808,(R Z7414 u80 80),(R u65 Z213 65)⟩,⟨(R u96 Z1223 96),(R (R Z5091 u39 39) u103 103),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u121 Z2126 121),Z5811,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2910 u128 128),(R Z6780 u80 80),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z493,Z4172,Z7557,Z493⟩,⟨Z1392,Z5339,Z1392,Z1392⟩,⟨(R Z2319 u61 61),(R Z6129 u94 94),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3050,Z6928,Z3050,Z3050⟩⟩,⟨⟨(R u15 Z719 15),Z4388,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),Z5476,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨Z2607,Z6354,Z2607,Z2607⟩,⟨Z3418,(R Z7071 u80 80),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3707,(R Z7251 u94 94),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1032 53),Z4608,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1935,(R (R (R Z5709 u39 39) u103 103) u106 106),Z1935,Z1935⟩,⟨(R u117 Z2749 117),Z6606,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z274 78),Z3861,(R Z7441 u80 80),(R u78 Z274 78)⟩,⟨(R u121 Z1277 121),Z5130,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2196,Z5863,Z2196,Z2196⟩,⟨(R u121 Z2934 121),Z6810,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4274 u106 106),Z7641,(R u4 Z555 4)⟩,⟨Z1430,(R Z5376 u106 106),Z1430,Z1430⟩,⟨(R u62 Z2365 62),Z6184,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R Z3101 u128 128),Z6956,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4476 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1724,Z5524,Z1724,Z1724⟩,⟨Z2658,(R Z6412 u94 94),Z2658,Z2658⟩,⟨Z3493,Z7099,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3732,Z7290,(R u4 Z152 4)⟩,⟨Z1093,Z4677,Z1093,Z1093⟩,⟨Z1966,(R (R Z5740 u39 39) u103 103),Z1966,Z1966⟩,⟨(R u117 Z2783 117),Z6674,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3885,(R Z7466 u80 80),(R u4 Z351 4)⟩,⟨Z1328,(R Z5156 u106 106),Z1328,Z1328⟩,⟨Z2228,Z6000,Z2228,Z2228⟩,⟨(R u57 Z2950 57),Z6879,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z618,Z4314,Z7712,Z618⟩,⟨Z1485,Z5405,Z1485,Z1485⟩,⟨(R u112 Z2481 112),(R Z6236 u80 80),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3256,Z6990,Z3256,Z3256⟩⟩,⟨⟨Z897,(R (R Z4517 u39 39) u103 103),Z897,Z897⟩,⟨Z1779,(R Z5548 u106 106),Z1779,Z1779⟩,⟨Z2681,Z6468,Z2681,Z2681⟩,⟨Z3543,Z7175,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3783,(R Z7343 u94 94),(R u68 Z168 68)⟩,⟨(R Z1126 u94 94),Z4719,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u112 Z2067 112),(R Z5776 u106 106),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u64 Z2876 64),Z6726,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4134,Z7501,(R u65 Z418 65)⟩,⟨Z1367,Z5315,Z1367,Z1367⟩,⟨(R Z2267 u48 48),(R Z6064 u94 94),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u57 Z3010 57),Z6908,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),Z4350,Z7785,(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨(R u23 (R u15 Z1567 15) 23),(R (R Z5443 u39 39) u103 103),(R u23 (R u15 Z1567 15) 23),(R u23 (R u15 Z1567 15) 23)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6302 u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3339,Z7028,Z3339,Z3339⟩⟩,⟨⟨Z941,(R (R Z4542 u39 39) u103 103),Z941,Z941⟩,⟨(R u4 Z1827 4),(R (R (R Z5653 u39 39) u103 103) u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2705,(R Z6533 u94 94),Z2705,Z2705⟩,⟨Z3587,(R Z7193 u80 80),Z3587,Z3587⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3595,(R Z7198 u80 80),(R u1 Z9 1)⟩,⟨(R Z966 u87 87),(R (R Z4552 u39 39) u103 103),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u4 Z1836 4),(R (R Z5660 u39 39) u103 103),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2713,(R Z6540 u94 94),Z2713,Z2713⟩⟩,⟨⟨(R u68 Z173 68),Z3791,Z7380,(R u68 Z173 68)⟩,⟨(R u23 Z1147 23),Z5074,(R u23 Z1147 23),(R u23 Z1147 23)⟩,⟨(R u112 Z2076 112),(R Z5783 u106 106),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2891,Z6742,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4146 u39 39) u103 103),Z7518,(R u65 Z428 65)⟩,⟨Z1377,Z5323,Z1377,Z1377⟩,⟨Z2276,Z6078,Z2276,Z2276⟩,⟨(R u57 Z3015 57),Z6913,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z708 15),Z4360,Z7808,(R u15 Z708 15)⟩,⟨(R u15 Z1572 15),(R (R (R Z5454 u39 39) u103 103) u106 106),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2576,(R Z6316 u80 80),Z2576,Z2576⟩,⟨Z3355,Z7040,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3649,Z7235,(R u65 Z29 65)⟩,⟨(R u68 Z1002 68),(R Z4580 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1903 117),Z5693,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2737 117),(R Z6562 u94 94),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z228,Z3830,(R Z7421 u80 80),Z228⟩,⟨Z1235,Z5101,Z1235,Z1235⟩,⟨Z2151,Z5825,Z2151,Z2151⟩,⟨(R u57 Z2920 57),(R Z6787 u80 80),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z529,Z4186,Z7586,Z529⟩,⟨Z1418,Z5360,Z1418,Z1418⟩,⟨Z2334,Z6140,Z2334,Z2334⟩,⟨(R u64 Z3071 64),(R (R Z6936 u80 80) u94 94),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u15 Z724 15),Z4404,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u65 Z1689 65),Z5485,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,Z6368,Z2613,Z2613⟩,⟨Z3469,(R Z7078 u80 80),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3716,Z7258,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1056 117),Z4626,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1946,(R (R (R Z5716 u39 39) u103 103) u106 106),Z1946,Z1946⟩,⟨(R u53 Z2754 53),Z6630,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3874,(R (R Z7449 u80 80) u94 94),(R (R Z329 u79 79) u103 103)⟩,⟨Z1299,(R (R Z5139 u39 39) u103 103),Z1299,Z1299⟩,⟨Z2212,Z5954,Z2212,Z2212⟩,⟨(R u121 Z2939 121),Z6831,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4292,Z7675,(R u4 Z564 4)⟩,⟨Z1436,Z5382,Z1436,Z1436⟩,⟨(R u112 (R u78 Z2389 78) 112),(R Z6196 u94 94),(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6964,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z873,Z4492,Z873,Z873⟩,⟨Z1736,(R (R Z5533 u39 39) u103 103),Z1736,Z1736⟩,⟨Z2665,Z6424,Z2665,Z2665⟩,⟨Z3505,(R Z7131 u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3739,(R Z7299 u80 80),(R u4 Z157 4)⟩,⟨Z1101,Z4684,Z1101,Z1101⟩,⟨Z1972,(R (R Z5747 u39 39) u103 103),Z1972,Z1972⟩,⟨Z2806,Z6694,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z367 68),Z3914,(R Z7476 u80 80),(R u68 Z367 68)⟩,⟨(R Z1336 u94 94),Z5166,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2236,Z6022,Z2236,Z2236⟩,⟨(R u57 Z2955 57),Z6888,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4326 u39 39) u103 103),Z7730,(R u78 Z634 78)⟩,⟨(R Z1498 u94 94),Z5412,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u112 (R Z2502 u80 80) 112),(R Z6253 u94 94),(R u112 (R Z2502 u80 80) 112),(R u112 (R Z2502 u80 80) 112)⟩,⟨(R Z3261 u128 128),(R Z6997 u94 94),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z908,(R (R Z4524 u39 39) u103 103),Z908,Z908⟩,⟨(R Z1791 u39 39),Z5560,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2691,Z6482,Z2691,Z2691⟩,⟨Z3566,Z7180,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,Z7204,(R u1 Z15 1)⟩,⟨Z970,(R Z4558 u106 106),Z970,Z970⟩,⟨(R u68 Z1851 68),(R Z5666 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2717,(R Z6545 u94 94),Z2717,Z2717⟩⟩,⟨⟨(R u1 Z180 1),Z3795,(R Z7399 u80 80),(R u1 Z180 1)⟩,⟨Z1182,Z5080,Z1182,Z1182⟩,⟨(R u57 Z2089 57),Z5793,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2898,(R Z6754 u94 94),Z2898,Z2898⟩⟩,⟨⟨Z440,(R Z4152 u106 106),(R Z7525 u94 94),Z440⟩,⟨Z1385,(R (R Z5329 u39 39) u103 103),Z1385,Z1385⟩,⟨(R Z2292 u106 106),Z6094,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z3029 121),Z6920,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u15 Z712 15),Z4374,Z7821,(R u15 Z712 15)⟩,⟨(R u96 Z1586 96),(R (R Z5460 u39 39) u103 103),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2598,(R Z6330 u80 80),Z2598,Z2598⟩,⟨Z3373,Z7047,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3675,Z7242,(R u65 Z33 65)⟩,⟨(R u68 Z1010 68),(R Z4588 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1917 117),Z5698,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2741 117),Z6578,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z254 u14 14),Z3839,(R Z7431 u80 80),(R Z254 u14 14)⟩,⟨(R u57 Z1251 57),Z5107,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2159,Z5832,Z2159,Z2159⟩,⟨(R u57 Z2927 57),Z6793,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z543,Z4258,Z7597,Z543⟩,⟨Z1422,(R (R Z5365 u39 39) u103 103),Z1422,Z1422⟩,⟨Z2345,Z6154,Z2345,Z2345⟩,⟨Z3088,(R Z6941 u80 80),Z3088,Z3088⟩⟩,⟨⟨Z811,Z4412,Z811,Z811⟩,⟨(R u65 Z1700 65),Z5498,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2634,Z6382,Z2634,Z2634⟩,⟨Z3473,Z7083,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3722,Z7263,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1069 117),Z4636,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1951,(R (R Z5722 u39 39) u103 103),Z1951,Z1951⟩,⟨(R u53 Z2759 53),Z6642,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3878,(R Z7457 u80 80),(R u4 Z335 4)⟩,⟨Z1310,(R (R Z5144 u39 39) u103 103),Z1310,Z1310⟩,⟨Z2219,Z5978,Z2219,Z2219⟩,⟨(R u121 Z2943 121),Z6835,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4300,(R Z7692 u94 94),(R u68 Z581 68)⟩,⟨Z1447,Z5389,Z1447,Z1447⟩,⟨(R u15 Z2417 15),Z6214,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R u64 (R u62 Z3173 62) 64),Z6978,(R u64 (R u62 Z3173 62) 64),(R u64 (R u62 Z3173 62) 64)⟩⟩,⟨⟨Z885,Z4502,Z885,Z885⟩,⟨Z1750,(R (R Z5538 u39 39) u103 103),Z1750,Z1750⟩,⟨Z2671,Z6436,Z2671,Z2671⟩,⟨Z3530,Z7145,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3756,(R Z7304 u80 80),(R u68 Z161 68)⟩,⟨Z1108,Z4696,Z1108,Z1108⟩,⟨Z1976,(R Z5758 u106 106),Z1976,Z1976⟩,⟨(R u53 (R u23 Z2819 23) 53),(R Z6716 u80 80),(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩⟩,⟨⟨(R Z384 u80 80),(R Z3934 u106 106),(R Z7483 u80 80),(R Z384 u80 80)⟩,⟨(R Z1340 u94 94),Z5171,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2240,Z6040,Z2240,Z2240⟩,⟨(R u121 Z2981 121),Z6897,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4333,(R Z7744 u94 94),(R u78 Z683 78)⟩,⟨(R u62 Z1509 62),(R (R Z5420 u39 39) u103 103),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R u112 (R Z2506 u80 80) 112) u128 128),Z6262,(R (R u112 (R Z2506 u80 80) 112) u128 128),(R (R u112 (R Z2506 u80 80) 112) u128 128)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7005,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z915,(R (R Z4533 u39 39) u103 103),Z915,Z915⟩,⟨(R Z1814 u103 103),Z5573,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2697,(R Z6494 u94 94),Z2697,Z2697⟩,⟨Z3575,Z7184,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R Z7217 u94 94),(R u65 Z21 65)⟩,⟨(R u4 Z980 4),(R Z4568 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1859 68),(R Z5671 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2725 53),(R Z6552 u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3801,(R Z7411 u80 80),(R u65 Z207 65)⟩,⟨(R u96 Z1219 96),Z5087,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u121 Z2121 121),Z5806,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2907 u128 128),Z6760,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u78 Z472 78),Z4166,Z7542,(R u78 Z472 78)⟩,⟨Z1389,Z5334,Z1389,Z1389⟩,⟨Z2308,Z6118,Z2308,Z2308⟩,⟨(R u121 Z3039 121),Z6924,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4381 u106 106),Z7840,(R u15 Z716 15)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z5467 u106 106),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2602,(R Z6340 u80 80),Z2602,Z2602⟩,⟨Z3412,(R Z7053 u80 80),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3691,(R Z7248 u94 94),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1016 68),Z4600,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1929,Z5704,Z1929,Z1929⟩,⟨(R u117 Z2745 117),Z6594,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z264,Z3858,(R Z7436 u80 80),Z264⟩,⟨(R u121 Z1271 121),Z5114,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2189,Z5856,Z2189,Z2189⟩,⟨(R u121 Z2931 121),Z6800,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4270 u39 39) u103 103),Z7621,(R u4 Z548 4)⟩,⟨(R u96 Z1426 96),(R (R Z5372 u39 39) u103 103),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2353,(R Z6174 u80 80),Z2353,Z2353⟩,⟨Z3098,Z6946,Z3098,Z3098⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4470 u39 39) u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1715,Z5507,Z1715,Z1715⟩,⟨Z2646,Z6406,Z2646,Z2646⟩,⟨Z3488,Z7089,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3727,Z7284,(R u4 Z149 4)⟩,⟨Z1087,Z4648,Z1087,Z1087⟩,⟨Z1961,(R (R Z5729 u39 39) u103 103),Z1961,Z1961⟩,⟨(R u53 Z2763 53),Z6662,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3882,(R Z7462 u80 80),(R u4 Z345 4)⟩,⟨Z1316,(R Z5149 u106 106),Z1316,Z1316⟩,⟨Z2223,(R Z5990 u94 94),Z2223,Z2223⟩,⟨(R u62 (R u57 Z2947 57) 62),Z6867,(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨(R Z595 u80 80),Z4310,Z7706,(R Z595 u80 80)⟩,⟨(R Z1471 u61 61),Z5396,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u112 Z2433 112),Z6222,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u64 Z3221 64),Z6983,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z891,(R (R (R Z4513 u39 39) u103 103) u106 106),Z891,Z891⟩,⟨(R Z1763 u106 106),(R Z5543 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2678,(R Z6454 u94 94),Z2678,Z2678⟩,⟨Z3538,Z7165,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3778,Z7334,(R u68 Z165 68)⟩,⟨(R Z1123 u94 94),Z4708,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2052 u39 39) u48 48),(R Z5767 u106 106),(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,⟨(R u117 Z2843 117),Z6723,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z395 1),Z4128,Z7492,(R u1 Z395 1)⟩,⟨Z1363,Z5189,Z1363,Z1363⟩,⟨Z2246,Z6054,Z2246,Z2246⟩,⟨(R u57 Z3001 57),Z6905,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),Z4345,(R Z7759 u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨(R u23 Z1564 23),Z5425,(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6286,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3321,Z7023,Z3321,Z3321⟩⟩,⟨⟨(R u23 Z924 23),(R (R Z4538 u39 39) u103 103),(R u23 Z924 23),(R u23 Z924 23)⟩,⟨Z1818,Z5581,Z1818,Z1818⟩,⟨Z2701,Z6514,Z2701,Z2701⟩,⟨Z3583,(R Z7190 u80 80),Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,(R Z7228 u94 94),(R u65 Z25 65)⟩,⟨(R u4 Z987 4),(R Z4574 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1864 68),Z5681,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2731 53),(R Z6557 u94 94),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3809,(R Z7415 u80 80),(R u65 Z214 65)⟩,⟨Z1224,(R Z5092 u106 106),Z1224,Z1224⟩,⟨(R u121 Z2128 121),Z5813,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2911 u128 128),(R Z6782 u80 80),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u15 Z505 15),Z4174,Z7562,(R u15 Z505 15)⟩,⟨Z1393,(R (R Z5352 u39 39) u103 103),Z1393,Z1393⟩,⟨(R Z2320 u61 61),(R Z6130 u94 94),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3052,Z6929,Z3052,Z3052⟩⟩,⟨⟨(R u15 Z720 15),Z4397,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),Z5478,(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128)⟩,⟨Z2608,Z6358,Z2608,Z2608⟩,⟨Z3420,(R (R Z7072 u80 80) u94 94),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3708,(R Z7252 u94 94),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 (R u23 Z1036 23) 53),Z4617,(R u53 (R u23 Z1036 23) 53),(R u53 (R u23 Z1036 23) 53)⟩,⟨Z1937,(R (R (R Z5711 u39 39) u103 103) u106 106),Z1937,Z1937⟩,⟨(R u117 Z2750 117),Z6610,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z277,Z3863,(R Z7442 u80 80),Z277⟩,⟨(R u121 Z1279 121),Z5133,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2198,Z5865,Z2198,Z2198⟩,⟨(R u121 Z2935 121),Z6813,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4276 u106 106),(R Z7648 u94 94),(R u4 Z557 4)⟩,⟨(R u96 Z1431 96),(R Z5377 u106 106),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R Z2370 u14 14) u48 48),Z6186,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,⟨(R Z3103 u128 128),Z6957,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u65 Z851 65),Z4480,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1726,Z5528,Z1726,Z1726⟩,⟨Z2660,Z6414,Z2660,Z2660⟩,⟨Z3495,Z7122,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3733,(R Z7295 u80 80),(R u4 Z153 4)⟩,⟨Z1097,Z4678,Z1097,Z1097⟩,⟨Z1968,(R (R Z5742 u39 39) u103 103),Z1968,Z1968⟩,⟨(R u117 Z2785 117),Z6677,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3888,(R Z7468 u80 80),(R u4 Z352 4)⟩,⟨Z1329,Z5157,Z1329,Z1329⟩,⟨Z2230,Z6006,Z2230,Z2230⟩,⟨(R u62 (R u57 Z2951 57) 62),Z6884,(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨Z619,Z4316,Z7719,Z619⟩,⟨Z1487,Z5407,Z1487,Z1487⟩,⟨(R u112 Z2482 112),Z6242,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3257,(R Z6992 u94 94),Z3257,Z3257⟩⟩,⟨⟨Z899,(R (R Z4518 u39 39) u103 103),Z899,Z899⟩,⟨(R Z1787 u39 39),(R Z5550 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2683,Z6470,Z2683,Z2683⟩,⟨Z3546,Z7176,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3784,(R Z7353 u94 94),(R u68 Z169 68)⟩,⟨(R Z1127 u94 94),Z4720,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u112 Z2070 112),(R Z5778 u106 106),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u64 Z2877 64),Z6727,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4135,Z7510,(R u65 Z421 65)⟩,⟨Z1370,(R (R Z5316 u39 39) u103 103),Z1370,Z1370⟩,⟨(R Z2268 u48 48),Z6066,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R u57 Z3011 57),Z6909,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4352,Z7797,(R (R u78 Z703 78) u94 94)⟩,⟨(R u23 Z1568 23),(R Z5444 u106 106),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6306 u80 80),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3341,Z7031,Z3341,Z3341⟩⟩,⟨⟨Z945,(R (R Z4544 u39 39) u103 103),Z945,Z945⟩,⟨(R u4 Z1828 4),(R (R Z5654 u39 39) u103 103),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2706,(R Z6534 u94 94),Z2706,Z2706⟩,⟨Z3589,(R Z7194 u80 80),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3596,(R Z7199 u80 80),(R u1 Z11 1)⟩,⟨Z967,(R Z4553 u106 106),Z967,Z967⟩,⟨(R u4 Z1837 4),(R (R Z5662 u39 39) u103 103),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2714,(R Z6541 u94 94),Z2714,Z2714⟩⟩,⟨⟨(R u68 Z174 68),Z3792,Z7386,(R u68 Z174 68)⟩,⟨(R u23 Z1151 23),Z5076,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R Z2079 u103 103),(R Z5785 u106 106),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2892,(R Z6749 u80 80),Z2892,Z2892⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4148 u39 39) u103 103),Z7520,(R u65 Z430 65)⟩,⟨Z1379,Z5324,Z1379,Z1379⟩,⟨Z2278,Z6082,Z2278,Z2278⟩,⟨(R u121 Z3026 121),Z6914,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u15 Z709 15),Z4365,Z7810,(R u15 Z709 15)⟩,⟨(R u23 (R u15 Z1573 15) 23),(R (R Z5455 u39 39) u103 103),(R u23 (R u15 Z1573 15) 23),(R u23 (R u15 Z1573 15) 23)⟩,⟨Z2581,(R Z6318 u80 80),Z2581,Z2581⟩,⟨Z3357,Z7042,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,Z7236,(R u65 Z30 65)⟩,⟨(R u68 Z1004 68),(R Z4585 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1905 117),Z5694,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2738 117),(R Z6564 u94 94),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3833,(R Z7425 u80 80),(R Z249 u14 14)⟩,⟨(R u57 Z1239 57),(R (R Z5104 u39 39) u103 103),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2154,Z5827,Z2154,Z2154⟩,⟨(R u57 Z2921 57),(R Z6789 u80 80),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z535,Z4188,(R Z7588 u94 94),Z535⟩,⟨(R Z1419 u32 32),Z5362,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2336,Z6142,Z2336,Z2336⟩,⟨Z3072,(R Z6937 u80 80),Z3072,Z3072⟩⟩,⟨⟨(R u15 Z725 15),Z4406,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u65 Z1692 65),Z5487,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2618,Z6370,Z2618,Z2618⟩,⟨Z3470,(R Z7079 u80 80),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3718,Z7259,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1058 117),Z4628,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1948,(R (R Z5717 u39 39) u103 103),Z1948,Z1948⟩,⟨(R u62 (R u53 Z2755 53) 62),Z6634,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),Z3875,(R (R Z7450 u80 80) u94 94),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1300,(R (R Z5140 u39 39) u103 103),Z1300,Z1300⟩,⟨Z2215,Z5958,Z2215,Z2215⟩,⟨(R u121 Z2940 121),Z6832,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4294,Z7683,(R u4 Z566 4)⟩,⟨(R u96 Z1438 96),Z5385,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2401,Z6202,Z2401,Z2401⟩,⟨(R u64 (R u62 Z3170 62) 64),Z6969,(R u64 (R u62 Z3170 62) 64),(R u64 (R u62 Z3170 62) 64)⟩⟩,⟨⟨Z877,Z4494,Z877,Z877⟩,⟨Z1738,(R (R Z5534 u39 39) u103 103),Z1738,Z1738⟩,⟨Z2666,Z6426,Z2666,Z2666⟩,⟨Z3506,(R Z7132 u94 94),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3741,(R Z7301 u80 80),(R u4 Z158 4)⟩,⟨Z1102,Z4689,Z1102,Z1102⟩,⟨Z1973,(R (R Z5749 u39 39) u103 103),Z1973,Z1973⟩,⟨(R u53 Z2807 53),Z6702,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3915,(R Z7477 u80 80),(R u68 Z372 68)⟩,⟨(R Z1337 u94 94),Z5167,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2237,Z6034,Z2237,Z2237⟩,⟨(R u57 Z2956 57),(R Z6891 u94 94),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4328 u39 39) u103 103),(R Z7737 u94 94),(R u78 Z635 78)⟩,⟨Z1499,Z5414,Z1499,Z1499⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),(R Z6254 u94 94),(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,⟨Z3263,(R Z6998 u94 94),Z3263,Z3263⟩⟩,⟨⟨Z911,(R (R Z4529 u39 39) u103 103),Z911,Z911⟩,⟨Z1799,Z5562,Z1799,Z1799⟩,⟨Z2692,Z6484,Z2692,Z2692⟩,⟨Z3568,Z7181,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3620,(R Z7205 u94 94),(R u1 Z16 1)⟩,⟨(R u4 Z973 4),(R Z4560 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1853 68),(R Z5667 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2718,(R Z6546 u94 94),Z2718,Z2718⟩⟩,⟨⟨(R u1 Z186 1),Z3797,(R Z7400 u80 80),(R u1 Z186 1)⟩,⟨(R u23 Z1185 23),Z5082,(R u23 Z1185 23),(R u23 Z1185 23)⟩,⟨(R u57 Z2095 57),Z5795,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2901,Z6756,Z2901,Z2901⟩⟩,⟨⟨(R Z461 u14 14),Z4154,(R Z7527 u94 94),(R Z461 u14 14)⟩,⟨Z1386,(R Z5330 u106 106),Z1386,Z1386⟩,⟨Z2295,Z6102,Z2295,Z2295⟩,⟨(R u121 Z3036 121),Z6921,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z4377 u39 39) u103 103),Z7828,(R u15 Z713 15)⟩,⟨Z1592,(R (R Z5461 u39 39) u103 103),Z1592,Z1592⟩,⟨Z2599,(R Z6334 u80 80),Z2599,Z2599⟩,⟨Z3375,Z7048,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3677,Z7244,(R u65 Z34 65)⟩,⟨(R u68 Z1012 68),Z4589,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1919 u103 103),Z5699,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2742 117),Z6582,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z258,Z3840,(R Z7432 u80 80),Z258⟩,⟨(R u121 Z1265 121),Z5109,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2160,Z5834,Z2160,Z2160⟩,⟨(R u57 Z2928 57),(R Z6796 u94 94),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z544 u79 79),Z4260,Z7598,(R Z544 u79 79)⟩,⟨Z1423,(R (R Z5368 u39 39) u103 103),Z1423,Z1423⟩,⟨Z2346,Z6158,Z2346,Z2346⟩,⟨Z3092,(R Z6942 u80 80),Z3092,Z3092⟩⟩,⟨⟨(R u1 Z814 1),Z4418,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),Z5500,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2635,Z6386,Z2635,Z2635⟩,⟨Z3475,(R Z7085 u94 94),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3724,Z7265,(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1070 u87 87),Z4638,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1954,(R (R Z5724 u39 39) u103 103),Z1954,Z1954⟩,⟨(R u53 Z2760 53),Z6646,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3879,(R Z7458 u80 80),(R u4 Z339 4)⟩,⟨Z1311,(R (R Z5145 u39 39) u103 103),Z1311,Z1311⟩,⟨Z2220,Z5982,Z2220,Z2220⟩,⟨(R u121 Z2944 121),Z6858,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4302,(R Z7693 u94 94),(R u68 Z586 68)⟩,⟨Z1452,Z5392,Z1452,Z1452⟩,⟨(R u15 Z2420 15),Z6217,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R u64 (R u62 Z3174 62) 64),Z6979,(R u64 (R u62 Z3174 62) 64),(R u64 (R u62 Z3174 62) 64)⟩⟩,⟨⟨Z887,Z4504,Z887,Z887⟩,⟨(R Z1760 u106 106),(R (R Z5539 u39 39) u103 103),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2672,Z6440,Z2672,Z2672⟩,⟨Z3531,Z7148,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3763,(R Z7305 u80 80),(R u68 Z162 68)⟩,⟨Z1114,Z4698,Z1114,Z1114⟩,⟨Z2030,(R Z5760 u106 106),Z2030,Z2030⟩,⟨(R u53 (R u23 Z2821 23) 53),Z6718,(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩⟩,⟨⟨Z387,Z3958,(R Z7484 u80 80),Z387⟩,⟨Z1341,Z5182,Z1341,Z1341⟩,⟨Z2241,(R Z6042 u80 80),Z2241,Z2241⟩,⟨(R (R Z2998 u106 106) u126 126),Z6901,(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨(R u78 Z685 78),Z4334,(R Z7746 u94 94),(R u78 Z685 78)⟩,⟨(R u62 Z1518 62),(R Z5421 u106 106),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2507,Z6276,Z2507,Z2507⟩,⟨(R u64 (R (R Z3289 u32 32) u48 48) 64),Z7006,(R u64 (R (R Z3289 u32 32) u48 48) 64),(R u64 (R (R Z3289 u32 32) u48 48) 64)⟩⟩,⟨⟨Z916,(R (R Z4534 u39 39) u103 103),Z916,Z916⟩,⟨Z1815,Z5574,Z1815,Z1815⟩,⟨Z2698,(R Z6496 u94 94),Z2698,Z2698⟩,⟨Z3577,Z7185,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,Z7218,(R u65 Z22 65)⟩,⟨(R u4 Z982 4),(R Z4570 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1860 68),Z5675,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2726 53),(R Z6553 u94 94),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3803,(R Z7412 u80 80),(R u65 Z208 65)⟩,⟨Z1221,Z5088,Z1221,Z1221⟩,⟨(R u121 Z2123 121),Z5807,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2908,Z6761,Z2908,Z2908⟩⟩,⟨⟨(R u78 Z478 78),Z4168,Z7544,(R u78 Z478 78)⟩,⟨Z1390,Z5336,Z1390,Z1390⟩,⟨(R Z2316 u61 61),Z6122,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u121 Z3040 121),Z6926,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4382 u106 106),Z7844,(R u15 Z717 15)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R Z5470 u106 106),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,⟨Z2605,(R Z6342 u80 80),Z2605,Z2605⟩,⟨Z3413,(R Z7068 u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3692,(R Z7249 u94 94),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1023,Z4602,Z1023,Z1023⟩,⟨Z1931,Z5706,Z1931,Z1931⟩,⟨(R u117 Z2747 117),Z6596,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z268 78),Z3859,(R Z7439 u80 80),(R u78 Z268 78)⟩,⟨(R u121 Z1274 121),(R Z5128 u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2191,Z5859,Z2191,Z2191⟩,⟨(R u121 Z2932 121),(R Z6808 u94 94),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4272 u39 39) u103 103),Z7623,(R u4 Z551 4)⟩,⟨(R u96 Z1427 96),(R Z5373 u106 106),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u62 Z2354 62),Z6178,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R Z3099 u128 128),(R Z6949 u94 94),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4472 u39 39) u103 103),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1718,(R (R Z5521 u39 39) u103 103),Z1718,Z1718⟩,⟨Z2647,(R Z6409 u94 94),Z2647,Z2647⟩,⟨Z3489,Z7091,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3729,Z7287,(R u4 Z150 4)⟩,⟨Z1088,Z4674,Z1088,Z1088⟩,⟨Z1962,(R (R Z5731 u39 39) u103 103),Z1962,Z1962⟩,⟨(R u117 Z2780 117),Z6666,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3883,(R Z7463 u80 80),(R u4 Z346 4)⟩,⟨Z1317,(R Z5152 u106 106),Z1317,Z1317⟩,⟨Z2224,Z5994,Z2224,Z2224⟩,⟨(R u57 Z2948 57),Z6872,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z599,Z4311,Z7707,Z599⟩,⟨(R Z1472 u61 61),Z5403,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2439,Z6226,Z2439,Z2439⟩,⟨(R Z3237 u61 61),Z6985,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z894,(R (R (R Z4514 u39 39) u103 103) u106 106),Z894,Z894⟩,⟨(R Z1764 u106 106),(R Z5545 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2679,(R Z6456 u94 94),Z2679,Z2679⟩,⟨Z3539,Z7168,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3780,Z7337,(R u68 Z166 68)⟩,⟨(R Z1124 u94 94),Z4717,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2055 u39 39) u48 48),(R Z5774 u106 106),(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,⟨(R (R Z2857 u87 87) u103 103),Z6724,(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩⟩,⟨⟨(R u1 Z396 1),Z4130,Z7495,(R u1 Z396 1)⟩,⟨Z1364,Z5191,Z1364,Z1364⟩,⟨(R Z2264 u48 48),Z6058,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u57 Z3002 57),Z6906,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z4346,(R Z7761 u94 94),(R (R u78 Z700 78) u80 80)⟩,⟨(R u15 Z1565 15),Z5427,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6294 u80 80),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3331,Z7024,Z3331,Z3331⟩⟩,⟨⟨Z926,(R (R Z4540 u39 39) u103 103),Z926,Z926⟩,⟨(R u4 Z1822 4),Z5583,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2703,Z6518,Z2703,Z2703⟩,⟨Z3585,(R Z7191 u80 80),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3642,Z7229,(R u65 Z26 65)⟩,⟨(R u4 Z989 4),(R Z4576 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1865,Z5683,Z1865,Z1865⟩,⟨(R u53 Z2732 53),(R Z6558 u94 94),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3823,(R Z7418 u80 80),(R u65 Z218 65)⟩,⟨(R u96 Z1226 96),Z5094,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2131 u106 106),Z5815,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2914 57),(R (R Z6783 u80 80) u94 94),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u15 Z512 15),Z4178,Z7567,(R u15 Z512 15)⟩,⟨Z1394,(R Z5353 u106 106),Z1394,Z1394⟩,⟨(R Z2321 u61 61),(R Z6132 u94 94),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u64 Z3057 64),(R Z6933 u80 80),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u15 Z721 15),Z4398,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1659,Z5480,Z1659,Z1659⟩,⟨Z2609,(R Z6361 u94 94),Z2609,Z2609⟩,⟨Z3422,(R Z7074 u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3710,(R Z7253 u94 94),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 (R u23 Z1038 23) 53),Z4618,(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨Z1939,(R (R (R Z5712 u39 39) u103 103) u106 106),Z1939,Z1939⟩,⟨(R u117 Z2751 117),Z6614,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z281,Z3866,(R (R Z7444 u80 80) u94 94),Z281⟩,⟨(R u121 Z1280 121),Z5135,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2206,Z5867,Z2206,Z2206⟩,⟨(R u121 Z2936 121),Z6816,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4277,Z7661,(R u4 Z560 4)⟩,⟨(R u96 Z1432 96),(R Z5378 u106 106),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u112 Z2376 112),Z6188,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R Z3104 u128 128),Z6960,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u65 Z854 65),Z4482,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1729,Z5529,Z1729,Z1729⟩,⟨Z2661,Z6416,Z2661,Z2661⟩,⟨Z3498,Z7124,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3735,(R Z7296 u80 80),(R u4 Z154 4)⟩,⟨Z1098,Z4679,Z1098,Z1098⟩,⟨Z1969,(R (R Z5743 u39 39) u103 103),Z1969,Z1969⟩,⟨(R u117 Z2786 117),Z6678,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3890,(R Z7472 u80 80),(R u4 Z353 4)⟩,⟨Z1330,Z5160,Z1330,Z1330⟩,⟨Z2233,Z6010,Z2233,Z2233⟩,⟨(R u62 (R u57 Z2952 57) 62),Z6885,(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨(R u78 Z631 78),Z4322,Z7723,(R u78 Z631 78)⟩,⟨(R Z1495 u94 94),Z5408,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u112 Z2485 112),Z6244,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨(R Z3258 u128 128),(R Z6993 u94 94),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z901,(R (R Z4520 u39 39) u103 103),Z901,Z901⟩,⟨(R Z1788 u39 39),Z5555,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2684,Z6472,Z2684,Z2684⟩,⟨Z3548,Z7177,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3786,(R Z7357 u94 94),(R u68 Z170 68)⟩,⟨(R Z1128 u94 94),Z4726,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u112 Z2071 112),(R Z5779 u106 106),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2878,(R Z6733 u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z422 65),Z4136,(R Z7512 u94 94),(R u65 Z422 65)⟩,⟨Z1372,(R Z5317 u106 106),Z1372,Z1372⟩,⟨(R u112 Z2273 112),Z6070,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u57 Z3012 57),Z6910,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),Z4354,Z7801,(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨(R u15 Z1569 15),Z5446,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6309 u80 80) u94 94),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3351,Z7034,Z3351,Z3351⟩⟩,⟨⟨Z952,(R (R Z4549 u39 39) u103 103),Z952,Z952⟩,⟨(R u4 Z1831 4),(R (R Z5655 u39 39) u103 103),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2707,(R Z6536 u94 94),Z2707,Z2707⟩,⟨Z3591,(R Z7195 u80 80),Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33823 ok33823)
