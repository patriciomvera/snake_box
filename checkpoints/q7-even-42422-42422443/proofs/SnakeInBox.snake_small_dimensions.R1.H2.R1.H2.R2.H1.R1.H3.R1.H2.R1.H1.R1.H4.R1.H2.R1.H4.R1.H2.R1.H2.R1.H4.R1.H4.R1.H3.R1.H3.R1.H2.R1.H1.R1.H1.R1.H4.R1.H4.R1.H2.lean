import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s17525 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9298167931624653324364) (lf 155653) (lf 155653)) (lf 11585104751532957909034) (lf 16175145191) (lf 3408207)) (node (node (lf 3825475609) (lf 8560009903114404757516) (lf 3825475609) (lf 3825475609)) (lf 13758980291) (lf 13577312605488510795824) (lf 3408255)) (node (node (lf 126456052375714) (lf 7674737328758622568468) (lf 126456052375714) (lf 126456052375714)) (lf 1098995421161226388) (lf 16577667257) (lf 131953073193006)) (node (node (lf 131953275027628) (lf 7674692301558441803812) (lf 131953275027628) (lf 131953275027628)) (lf 17114587351) (lf 3211535) (lf 1026943867054456890))) (node (node (node (lf 204817) (lf 1080981565830021206) (lf 204817) (lf 204817)) (lf 140200551833775) (lf 1941675) (lf 3473755)) (node (node (lf 10805764239) (lf 8559955861018387841038) (lf 10805764239) (lf 10805764239)) (lf 936861435992506508) (lf 811059) (lf 638981)) (node (node (lf 3959775267) (lf 7969786155846221561878) (lf 3959775267) (lf 3959775267)) (lf 135804653068487) (lf 1007707) (lf 9298194936729743179822)) (node (node (lf 93091568025198314593337380) (lf 1153024870511509552) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 141302345490641) (lf 3244321) (lf 15435874382))) (node (node (node (lf 2214731791) (lf 846759199962005526) (lf 2214731791) (lf 2214731791)) (lf 14295802051) (lf 7315497005) (lf 3309929)) (node (node (lf 158336117121040) (lf 6493929535256949604372) (lf 158336117121040) (lf 158336117121040)) (lf 12396644407632502292496) (lf 7852564565) (lf 9297942734051098345516)) (node (node (lf 95119232770189) (lf 7674593220167616217120) (lf 95119232770189) (lf 95119232770189)) (lf 14564384981) (lf 14093884496544365527102) (lf 12214288438)) (node (node (lf 34638441930791) (lf 8191210156016643063868) (lf 34638441930791) (lf 34638441930791)) (lf 1859747) (lf 3326257) (lf 131955757547606))) (node (node (node (lf 10182981059645284720644) (lf 1044938474623098940) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 126458200121538) (lf 7449927759) (lf 3424627)) (node (node (lf 125906229502117) (lf 7674593213570546450452) (lf 125906229502117) (lf 125906229502117)) (lf 117661972979906) (lf 7986798679) (lf 8486421102795223040044)) (node (node (lf 105015240155307) (lf 8560145022098342395936) (lf 105015240155307) (lf 105015240155307)) (lf 8389304397) (lf 141304224686305) (lf 9298167919530025418806)) (node (node (lf 9076653869361651925158) (lf 1153035867104346182) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 108203214782563847118798918) (lf 3473723) (lf 138553766936676)))) (node (node (node (node (lf 548875) (lf 1144031961552699470) (lf 548875) (lf 548875)) (lf 68723570860077) (lf 1974505) (lf 3244369)) (node (node (lf 1319053) (lf 7969786150348663422988) (lf 1319053) (lf 1319053)) (lf 5167996941) (lf 141303419117745) (lf 3539327)) (node (node (lf 3825541159) (lf 1153035863748902932) (lf 3825541159) (lf 3825541159)) (lf 52232775720983) (lf 17248887001) (lf 8265060175009817395246)) (node (node (lf 3691421747) (lf 6789194543922755797030) (lf 3691421747) (lf 3691421747)) (lf 6510338129) (lf 3195157) (lf 13690945612))) (node (node (node (lf 1155085) (lf 9372026971011221946454) (lf 1155085) (lf 1155085)) (lf 4765294659) (lf 1663147) (lf 3490145)) (node (node (lf 1564823) (lf 8560009904213916385294) (lf 1564823) (lf 1564823)) (lf 1062963875027648652) (lf 2007251) (lf 737285)) (node (node (lf 11745452195) (lf 8560136009401529499670) (lf 11745452195) (lf 11745452195)) (lf 8191327264458147414166) (lf 8389566525) (lf 12080234548)) (node (node (lf 99517816152213) (lf 1153029268558086192) (lf 99517816152213) (lf 99517816152213)) (lf 141302345375905) (lf 3195173) (lf 117661971955796))) (node (node (node (lf 3288473613) (lf 846773493613166640) (lf 3288473613) (lf 3288473613)) (lf 15369609413) (lf 16175177901) (lf 3441003)) (node (node (lf 2617548835) (lf 8559964871516177481748) (lf 2617548835) (lf 2617548835)) (lf 132506252353741) (lf 2007269) (lf 11543199788)) (node (node (lf 130303739076749) (lf 7674638256163890004000) (lf 130303739076749) (lf 130303739076749)) (lf 1777877) (lf 9445881521099734106334) (lf 117659958689846)) (node (node (lf 93696104730988573316399126) (lf 8191291220809935880252) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 107598678076773038304280612) (lf 3522869) (lf 15301640282))) (node (node (node (lf 10256632912558071889926) (lf 140754334236734) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 1908935) (lf 7449731119) (lf 3449251)) (node (node (lf 125356406571173) (lf 7674638249566820237332) (lf 125356406571173) (lf 125356406571173)) (lf 5973385237) (lf 2023655) (lf 8412526041208705155118)) (node (node (lf 131403519221903) (lf 7969930276531855818784) (lf 131403519221903) (lf 131403519221903)) (lf 69825498701915) (lf 3416479) (lf 14362001466)) (node (node (lf 9076653868811560468630) (lf 1153040265822011472) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 135805324288167) (lf 3547567) (lf 139653412798566)))) (node (node (node (node (lf 106501) (lf 1080987063388209230) (lf 106501) (lf 106501)) (lf 16980091053) (lf 909411) (lf 3178841)) (node (node (lf 1548429) (lf 1153024868095590412) (lf 1548429) (lf 1548429)) (lf 7315496973) (lf 974965) (lf 94564040146949)) (node (node (lf 7046766629) (lf 6493974572352735019030) (lf 7046766629) (lf 7046766629)) (lf 103367511432038939215151126) (lf 1153056760913527000) (lf 1035923578652573742)) (node (node (lf 12148170915) (lf 1153024869840420902) (lf 12148170915) (lf 12148170915)) (lf 53332689952801) (lf 3326229) (lf 131955086458956))) (node (node (node (lf 13758734477) (lf 9298194964217533874272) (lf 13758734477) (lf 13758734477)) (lf 14161600707) (lf 8389533805) (lf 3424613)) (node (node (lf 1827007) (lf 7674638246268285353998) (lf 1827007) (lf 1827007)) (lf 52232104501263) (lf 2023603) (lf 15301640197)) (node (node (lf 33538393350181) (lf 8560226081394077073430) (lf 33538393350181) (lf 33538393350181)) (lf 9076798001593970114710) (lf 1153060609606975676) (lf 123157382692916)) (node (node (lf 134702591025301) (lf 8191291214212866113584) (lf 134702591025301) (lf 134702591025301)) (lf 1153045214162190496) (lf 3309863) (lf 126458065109076))) (node (node (node (lf 5436219409) (lf 140754334122032) (lf 5436219409) (lf 5436219409)) (lf 1630279) (lf 16980484301) (lf 3285391)) (node (node (lf 12013854883) (lf 6936696429023057936404) (lf 12013854883) (lf 12013854883)) (lf 5839167571) (lf 16980549845) (lf 117659287601196)) (node (node (lf 1433647) (lf 1153018272367902752) (lf 1433647) (lf 1433647)) (lf 6510305357) (lf 17249067261) (lf 126456051843126)) (node (node (lf 105015777091735) (lf 8560262131081817030716) (lf 105015777091735) (lf 105015777091735)) (lf 134705812644005) (lf 3211577) (lf 17046683738))) (node (node (node (lf 14362787991) (lf 6493920523659648335884) (lf 14362787991) (lf 14362787991)) (lf 1777873) (lf 17114718439) (lf 3391869)) (node (node (lf 88859811120682653817520134) (lf 1153018271562596372) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 119311307530389) (lf 17114783959) (lf 11677417518)) (node (node (lf 8781505959783715618958) (lf 8191327234213792120864) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 52232909938767) (lf 3211529) (lf 15435874362)) (node (lf 1405154423445192728) (lf 9076870067985174806694) (lf 3293509) (lf 1008918473160114252)))) (node (node (node (node (lf 122887) (lf 1144046255204073550) (lf 122887) (lf 122887)) (lf 69823216705591) (lf 614443) (lf 3293529)) (node (node (lf 1319063) (lf 1153043559793541132) (lf 1319063) (lf 1319063)) (lf 114912724033677) (lf 1007735) (lf 12214255623)) (node (node (lf 1400875) (lf 8560027923010472411158) (lf 1400875) (lf 1400875)) (lf 119311441649815) (lf 1153056760108089528) (lf 1008901980485795886)) (node (node (lf 33538930286629) (lf 7674674293757002055728) (lf 33538930286629) (lf 33538930286629)) (lf 53332287299617) (lf 3277079) (lf 14362001486))) (node (node (node (lf 81605370723237347941498886) (lf 846753702403866636) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 11953868503918561476612) (lf 7315693645) (lf 3424615)) (node (node (lf 1318945) (lf 1153030365788028942) (lf 1318945) (lf 1318945)) (lf 53331750412365) (lf 9224480056518695862450) (lf 16912449541)) (node (node (lf 90673421238059478307651620) (lf 6493992592248802672672) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1549287205854937112) (lf 69826975227967) (lf 138550545711156)) (node (node (lf 9002839869819446395028) (lf 1153043562209460272) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 811043) (lf 3457325) (lf 14362034262))) (node (node (node (lf 1220629) (lf 891816086956720188) (lf 1220629) (lf 1220629)) (lf 12027736550504384708614) (lf 8523751535) (lf 3457393)) (node (node (lf 88255274378863047984037892) (lf 1153009475469443092) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 6107586579) (lf 16443416757) (lf 126455380754476)) (node (node (lf 34637770743823) (lf 7674692299359418548256) (lf 34637770743823) (lf 34637770743823)) (lf 8389353549) (lf 17249067233) (lf 918834384776822838)) (node (node (lf 135802102669463) (lf 1153049060572987452) (lf 135802102669463) (lf 135802102669463)) (lf 9003056068993060733092) (lf 3326265) (lf 138553498501216))) (node (node (node (lf 5972893719) (lf 7674521151578461880332) (lf 5972893719) (lf 5972893719)) (lf 1663051) (lf 62129454063665) (lf 3506557)) (node (node (lf 127005875298467) (lf 8191201126827155750932) (lf 127005875298467) (lf 127005875298467)) (lf 134704470204565) (lf 16577650871) (lf 117659421818926)) (node (node (lf 62125695672361) (lf 6936768495413189017636) (lf 62125695672361) (lf 62125695672361)) (lf 12913288357932668993614) (lf 3195149) (lf 112155421147194)) (node (lf 94905178124558541550665770) (lf 62129454243881) (lf 3227975) (lf 8265096220299510841420))))) (node (node (node (node (node (lf 548869) (lf 1080980466318344270) (lf 548869) (lf 548869)) (lf 1548349) (lf 16175145189) (lf 3440975)) (node (node (lf 5972959257) (lf 1153011673955860492) (lf 5972959257) (lf 5972959257)) (lf 13691871426) (lf 141303419363561) (lf 3441023)) (node (node (lf 126456052433063) (lf 8560181044298291658772) (lf 126456052433063) (lf 126456052433063)) (lf 1098997070629994644) (lf 17248985321) (lf 138550143057966)) (node (node (lf 16107577518) (lf 8560136017098110894116) (lf 16107577518) (lf 16107577518)) (lf 139653010940118) (lf 3244303) (lf 13690847308))) (node (node (node (lf 335897) (lf 1135024762163773526) (lf 335897) (lf 335897)) (lf 17114325175) (lf 1958115) (lf 3490139)) (node (node (lf 14966595735) (lf 6493929531958414721038) (lf 14966595735) (lf 14966595735)) (lf 8707800064226900869260) (lf 111830139851395718072385586) (lf 14227767301)) (node (node (lf 3959775243) (lf 1153018271696814102) (lf 3959775243) (lf 3959775243)) (lf 122609976533143) (lf 1007675) (lf 100067638165556)) (node (node (lf 93091568025196665124454420) (lf 7674701315354766327856) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 141302345441489) (lf 3277089) (lf 16107044942))) (node (node (node (lf 3288473615) (lf 846764697520144416) (lf 3288473615) (lf 3288473615)) (lf 117111747289283) (lf 16175177957) (lf 3342697)) (node (node (lf 1297089471455625232) (lf 6789077440436839301140) (lf 1297089471455625232) (lf 1297089471455625232)) (lf 12396716473473078771728) (lf 7852564533) (lf 98967589650476)) (node (node (lf 103915728511141) (lf 8560036935707285307424) (lf 103915728511141) (lf 103915728511141)) (lf 15101272279) (lf 115457101795695841518534718) (lf 112162400469046)) (node (node (lf 34638441930775) (lf 1153029269363392572) (lf 34638441930775) (lf 34638441930775)) (lf 1876069) (lf 3375413) (lf 138552827412566))) (node (node (node (lf 14295670933) (lf 140750105829436) (lf 14295670933) (lf 14295670933)) (lf 1630405) (lf 7449927727) (lf 3473779)) (node (node (lf 98967590576290) (lf 8560036929110215540756) (lf 98967590576290) (lf 98967590576290)) (lf 1744981) (lf 7986798647) (lf 1008900880974069804)) (node (node (lf 97318524510351) (lf 7674728328156437577760) (lf 97318524510351) (lf 97318524510351)) (lf 1826911) (lf 17248952545) (lf 13690830906)) (node (node (lf 9076653869361651925142) (lf 1153043563685855302) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 108203214782563847118798886) (lf 3506491) (lf 139653278580836)))) (node (node (node (node (lf 286739) (lf 131948912263246) (lf 286739) (lf 286739)) (lf 68723570810925) (lf 909421) (lf 3260753)) (node (node (lf 1548449) (lf 8560081960708442816524) (lf 1548449) (lf 1548449)) (lf 5436448837) (lf 9445818464107210014928) (lf 11543085061)) (node (node (lf 7046766631) (lf 8560262109091584475156) (lf 7046766631) (lf 7046766631)) (lf 48934106488855) (lf 17248886969) (lf 963865983540903982)) (node (node (lf 3959857203) (lf 8560081975002093977638) (lf 3959857203) (lf 3959857203)) (lf 6510338081) (lf 3227925) (lf 123158993305676))) (node (node (node (lf 9887652990688889487364) (lf 1135030259721961562) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 13624713411) (lf 9224444023323630321834) (lf 3514795)) (node (node (lf 1826967) (lf 7305658328797149446158) (lf 1826967) (lf 1826967)) (lf 52232238784583) (lf 2007219) (lf 737287)) (node (node (lf 95669055742114) (lf 1153024868766679062) (lf 95669055742114) (lf 95669055742114)) (lf 9076798002144061571222) (lf 14020088513050675347516) (lf 116560312827956)) (node (node (lf 103916265447589) (lf 7674737344151785357360) (lf 103916265447589) (lf 103916265447589)) (lf 1013431976446263456) (lf 3309861) (lf 14227816532))) (node (node (node (lf 5435957261) (lf 936845486160740400) (lf 5435957261) (lf 5435957261)) (lf 15369674949) (lf 16980484325) (lf 3457387)) (node (node (lf 11208532131) (lf 6051252713483388846100) (lf 11208532131) (lf 11208532131)) (lf 16175079633) (lf 2007253) (lf 112161729380396)) (node (node (lf 8707655931444491223180) (lf 7969786161343779700768) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1843417) (lf 9445881521099734106302) (lf 12214550582)) (node (node (lf 105015777091763) (lf 8560226102284798001212) (lf 105015777091763) (lf 105015777091763)) (lf 107598382910851810972958756) (lf 3408183) (lf 15435874394))) (node (node (node (lf 10256777027746147745798) (lf 5903597691702104670220) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 1712325) (lf 16175194343) (lf 3187075)) (node (node (lf 1368103) (lf 7969786154746709934100) (lf 1368103) (lf 1368103)) (lf 48933972254741) (lf 2023639) (lf 8486313017503677579310)) (node (node (lf 7010555477762724118670) (lf 8191291205416773091360) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 53332690001999) (lf 3514795) (lf 737338)) (node (node (lf 1515577) (lf 1153043564356943952) (lf 1515577) (lf 1515577)) (lf 9076870068535266394310) (lf 3178821) (lf 138554572243056)))) (node (node (node (node (lf 172037) (lf 1135030259721961550) (lf 172037) (lf 172037)) (lf 138551150149804) (lf 909387) (lf 3211609)) (node (node (lf 10805747853) (lf 8560226075896518934540) (lf 10805747853) (lf 10805747853)) (lf 100344827885064449117683724) (lf 958563) (lf 11677319173)) (node (node (lf 3825606697) (lf 6789122477532624715798) (lf 3825606697) (lf 3825606697)) (lf 103367511432038389123694614) (lf 1153056760913526968) (lf 1135002771931119662)) (node (node (lf 12282388643) (lf 8560181054193896308774) (lf 12282388643) (lf 12282388643)) (lf 6510288977) (lf 3162391) (lf 138552156323916))) (node (node (node (lf 13691617421) (lf 9298240000213807661152) (lf 13691617421) (lf 13691617421)) (lf 14161633475) (lf 7584194637) (lf 3457381)) (node (node (lf 14966513807) (lf 7969786151448175050766) (lf 14966513807) (lf 14966513807)) (lf 61029271330831) (lf 2056403) (lf 15435874309)) (node (node (lf 26941055082509) (lf 1153035863883120662) (lf 26941055082509) (lf 26941055082509)) (lf 1777753) (lf 1153060609606910140) (lf 125356405981236)) (node (node (lf 6936804533563976614036) (lf 8560226095687728234544) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 827491) (lf 3326247) (lf 131955623329876))) (node (node (node (lf 1543675923) (lf 846777891659677752) (lf 1543675923) (lf 1543675923)) (lf 56630687948871) (lf 16980484269) (lf 3375473)) (node (node (lf 8338730055520019054755) (lf 7674566191972782178324) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 6107603027) (lf 16980549813) (lf 11543461932)) (node (node (lf 34637904994343) (lf 6936804522011184791584) (lf 34637904994343) (lf 34637904994343)) (lf 8389402715) (lf 141304359002353) (lf 131953610063926)) (node (node (lf 135802505339063) (lf 1153040264479834172) (lf 135802505339063) (lf 135802505339063)) (lf 128108474179749) (lf 3227961) (lf 125359358771296))) (node (node (node (lf 1677910037) (lf 7674512144379207122956) (lf 1677910037) (lf 1677910037)) (lf 1908945) (lf 16040911023) (lf 3416479)) (node (node (lf 88859811120685952352403462) (lf 7674674278363839266836) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 117112149942421) (lf 17114783927) (lf 112161863598126)) (node (node (lf 8781505959233624260750) (lf 1153040262600785952) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 69825364451415) (lf 3227913) (lf 16107044922)) (node (lf 1405154423310975000) (lf 1908841) (lf 3342661) (lf 1026932871938031692)))) (node (node (node (node (lf 188423) (lf 1008922871206723668) (lf 188423) (lf 188423)) (lf 69823216705583) (lf 109412288176133264657432618) (lf 3342681)) (node (node (lf 1319055) (lf 1153049057351761932) (lf 1319055) (lf 1319055)) (lf 130306155323533) (lf 974947) (lf 475141)) (node (node (lf 3154485291) (lf 7305658333195195957270) (lf 3154485291) (lf 3154485291)) (lf 135804250415255) (lf 1153055660596461752) (lf 1135002771931217966)) (node (node (lf 33538930286613) (lf 8560118009296671146032) (lf 33538930286613) (lf 33538930286613)) (lf 12986944728738332016672) (lf 3326231) (lf 737358))) (node (node (node (lf 9961593105863934074886) (lf 846754801915494414) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11953940561512599404548) (lf 7315693613) (lf 3457383)) (node (node (lf 158331889188880) (lf 1153035863346249742) (lf 158331889188880) (lf 158331889188880)) (lf 62127843434573) (lf 8389566565) (lf 16912449543)) (node (node (lf 90673421238057828838834188) (lf 6789140497428692369440) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 1549291054346977304) (lf 14093884496544902529118) (lf 139650057355316)) (node (node (lf 9002857884217955877012) (lf 7674692312553558081592) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1876195) (lf 3522861) (lf 123159664394326))) (node (node (node (lf 10182836929063844724740) (lf 936852083230507068) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 12027736550504854511622) (lf 7584211023) (lf 3482023)) (node (node (lf 88255274414891845003001860) (lf 6493992585651732906004) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 14430150867) (lf 8523800679) (lf 131952938975276)) (node (node (lf 34637770711055) (lf 7969840204539308245024) (lf 34637770711055) (lf 34637770711055)) (lf 6510256205) (lf 141304358904033) (lf 8265060179407863906358)) (node (node (lf 100617327796375) (lf 1153040264614051902) (lf 100617327796375) (lf 100617327796375)) (lf 9003074083391570215076) (lf 3359035) (lf 139653010145376))) (node (node (node (lf 2214797333) (lf 8559964867118130970636) (lf 2214797333) (lf 2214797333)) (lf 5302231115) (lf 13577312605488510992464) (lf 3539325)) (node (node (lf 127005875364007) (lf 8560136008302017871892) (lf 127005875364007) (lf 127005875364007)) (lf 1098997070630109380) (lf 17249001705) (lf 11677679662)) (node (node (lf 11216124826914795094032) (lf 1153018272636338212) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 140202833862871) (lf 3244301) (lf 1008918473160097850)) (node (lf 11585104751533025091634) (lf 1621353597059760168) (lf 3260743) (lf 9298113888429124780108))))) (node (node (node (node (node (lf 90119) (lf 117653784674382) (lf 90119) (lf 90119)) (lf 33539064504365) (lf 16175145189) (lf 3457359)) (node (node (lf 5973155865) (lf 6789194529629104635916) (lf 5973155865) (lf 5973155865)) (lf 1679437) (lf 141303419347177) (lf 3473791)) (node (node (lf 2751782949) (lf 7969930269934786052116) (lf 2751782949) (lf 2751782949)) (lf 1761367) (lf 17248985305) (lf 139649654702126)) (node (node (lf 16107577516) (lf 1153024869706203172) (lf 16107577516) (lf 16107577516)) (lf 1843297) (lf 3260687) (lf 116561923440716))) (node (node (node (lf 9740061028098951397380) (lf 1144031961552732246) (lf 9740061028098951397380) (lf 9740061028098951397380)) (lf 17114325167) (lf 1958091) (lf 3162463)) (node (node (lf 14966841505) (lf 6493974567954688507918) (lf 14966841505) (lf 14966841505)) (lf 1062963875027697804) (lf 2023669) (lf 14227767303)) (node (node (lf 11745468587) (lf 7674692293861860409366) (lf 11745468587) (lf 11745468587)) (lf 135804116066455) (lf 2072827) (lf 12080070708)) (node (node (lf 101716973740181) (lf 1153025970023153712) (lf 101716973740181) (lf 101716973740181)) (lf 123709622460577) (lf 3293473) (lf 16912449614))) (node (node (node (lf 5435957263) (lf 846766896543399972) (lf 5435957263) (lf 5435957263)) (lf 125907840311491) (lf 16980517101) (lf 3359083)) (node (node (lf 1297089471455625232) (lf 7674521155976508391444) (lf 1297089471455625232) (lf 1297089471455625232)) (lf 15101206733) (lf 7852433461) (lf 100067101294636)) (node (node (lf 97318390243469) (lf 6789194540624220913696) (lf 97318390243469) (lf 97318390243469)) (lf 1777879) (lf 141304358887647) (lf 12214452278)) (node (node (lf 31339772698647) (lf 1153030368875036732) (lf 31339772698647) (lf 31339772698647)) (lf 57731139018789) (lf 3424565) (lf 139652339056726))) (node (node (node (lf 14228553877) (lf 140754334220348) (lf 14228553877) (lf 14228553877)) (lf 1712327) (lf 8523735119) (lf 3539315)) (node (node (lf 125355869642914) (lf 6936768486617095995412) (lf 125355869642914) (lf 125355869642914)) (lf 5973385299) (lf 7986667575) (lf 98967723868206)) (node (node (lf 97318524477583) (lf 8560172043696106668064) (lf 97318524477583) (lf 97318524477583)) (lf 53332690034775) (lf 1157564759124345056) (lf 639034)) (node (node (lf 9076626847213796245654) (lf 8191327260602071187536) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 108203214782563297027211302) (lf 3522875) (lf 131956831289446)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138546787336270) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 12685058221) (lf 893027) (lf 3424599)) (node (node (lf 1220749) (lf 1153018271025725452) (lf 1220749) (lf 1220749)) (lf 5436448781) (lf 9445818464107210014896) (lf 11543085063)) (node (node (lf 3288670245) (lf 1153040261795479572) (lf 3288670245) (lf 3288670245)) (lf 52232641372183) (lf 17248755897) (lf 95663552053294)) (node (node (lf 3959873587) (lf 1153018272770555942) (lf 3959873587) (lf 3959873587)) (lf 53332690018385) (lf 3277077) (lf 125358016593996))) (node (node (node (lf 9887797105876965343236) (lf 1144037459110920282) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 14161584323) (lf 1941613) (lf 3375461)) (node (node (lf 1564815) (lf 6789194530728616263694) (lf 1564815) (lf 1564815)) (lf 44535523106831) (lf 2056439) (lf 15033171973)) (node (node (lf 1417261) (lf 7674737329858134196246) (lf 1417261) (lf 1417261)) (lf 9076770979996205891734) (lf 1153060609606975724) (lf 117659824472116)) (node (node (lf 103916265447573) (lf 1153030368069730352) (lf 103916265447573) (lf 103916265447573)) (lf 1153045214564909216) (lf 3162407) (lf 123159530176596))) (node (node (node (lf 3288604689) (lf 936845487771353136) (lf 3288604689) (lf 3288604689)) (lf 125908377247941) (lf 15906676941) (lf 3506539)) (node (node (lf 11476967587) (lf 6493974571253223391252) (lf 11476967587) (lf 11476967587)) (lf 131956429430988) (lf 2007221) (lf 11543363628)) (node (node (lf 8707709976289488486540) (lf 8191147090228696973344) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 12765696389844703002698) (lf 9445881521099733975230) (lf 123157516910646)) (node (node (lf 101717107957927) (lf 1153035866433257532) (lf 101717107957927) (lf 101717107957927)) (lf 107598678076771388835266596) (lf 3424567) (lf 16107044954))) (node (node (node (lf 10256777044238889312262) (lf 6493893502061884063756) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 1777861) (lf 17114734831) (lf 3219847)) (node (node (lf 56628540203047) (lf 8191147083631627206676) (lf 56628540203047) (lf 56628540203047)) (lf 5704818709) (lf 2023607) (lf 9297969756748374245422)) (node (node (lf 8781505959783715651750) (lf 8560226086891635212320) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 69825498701911) (lf 3383707) (lf 15033172026)) (node (node (lf 11511025036863824265240) (lf 1153049061915164752) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 9076870068535266394278) (lf 3195205) (lf 139654083887216)))) (node (node (node (node (lf 303109) (lf 1144037459110920270) (lf 303109) (lf 303109)) (lf 1564735) (lf 909355) (lf 3227993)) (node (node (lf 12684894357) (lf 1153035863212032012) (lf 12684894357) (lf 12684894357)) (lf 114912724082829) (lf 958547) (lf 11677319175)) (node (node (lf 7046832169) (lf 7674566193072293806102) (lf 7046832169) (lf 7046832169)) (lf 119311441748119) (lf 1153056760913395896) (lf 963865983809404974)) (node (node (lf 100067639189666) (lf 8560226090190170095654) (lf 100067639189666) (lf 100067639189666)) (lf 6510288929) (lf 3211543) (lf 139651667968076))) (node (node (node (lf 9961448974183116652550) (lf 9298194966416557129828) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 1613893) (lf 7584194605) (lf 3506533)) (node (node (lf 14966841487) (lf 1153018271159943182) (lf 14966841487) (lf 14966841487)) (lf 100949364644900102929465414) (lf 2056371) (lf 15435874311)) (node (node (lf 33538393350157) (lf 8560262110191096102934) (lf 33538393350157) (lf 33538393350157)) (lf 53332287348821) (lf 1139548161054703804) (lf 126455917625396)) (node (node (lf 9002857885867424759972) (lf 1153035865627951152) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 843875) (lf 3375405) (lf 138552693194836))) (node (node (node (lf 3422724115) (lf 855787289937690684) (lf 3422724115) (lf 3422724115)) (lf 12027664488512300269574) (lf 15906480301) (lf 3408241)) (node (node (lf 1351717) (lf 7969714097152671875092) (lf 1351717) (lf 1351717)) (lf 6107619411) (lf 16443547861) (lf 123156845821996)) (node (node (lf 26941189316623) (lf 7674674284960909033504) (lf 26941189316623) (lf 26941189316623)) (lf 6107603021) (lf 141304359002337) (lf 138550679928886)) (node (node (lf 101717107859607) (lf 8560289152679581302844) (lf 101717107859607) (lf 101717107859607)) (lf 9003074085041039229124) (lf 3277113) (lf 126458870415456))) (node (node (node (lf 2214797335) (lf 8559955859918876213260) (lf 2214797335) (lf 2214797335)) (lf 1908953) (lf 17114718383) (lf 3441021)) (node (node (lf 100617059360931) (lf 8560117993903508357140) (lf 100617059360931) (lf 100617059360931)) (lf 119311307415701) (lf 16577781975) (lf 11677581358)) (node (node (lf 1450033) (lf 1153043561135718432) (lf 1450033) (lf 1450033)) (lf 69825364451407) (lf 3260681) (lf 16912449594)) (node (lf 12416639157) (lf 62129454243941) (lf 3162439) (lf 1080976068271784012)))) (node (node (node (node (lf 319495) (lf 1135023662652145748) (lf 319495) (lf 319495)) (lf 69823216672815) (lf 1958125) (lf 3359067)) (node (node (lf 1564833) (lf 6493920524759159963662) (lf 1564833) (lf 1564833)) (lf 130305886822541) (lf 974931) (lf 13690830853)) (node (node (lf 3959791659) (lf 6789194535126662774806) (lf 3959791659) (lf 3959791659)) (lf 122609976631495) (lf 1024123) (lf 8855446057362144362542)) (node (node (lf 31339638464533) (lf 1153022671488221232) (lf 31339638464533) (lf 31339638464533)) (lf 123710025179345) (lf 3178785) (lf 15033172046))) (node (node (node (lf 1425551) (lf 846758100450377748) (lf 1425551) (lf 1425551)) (lf 11953940565910645915652) (lf 8389501005) (lf 3178857)) (node (node (lf 1297089471455625232) (lf 1153043559927758862) (lf 1297089471455625232) (lf 1297089471455625232)) (lf 62128917192783) (lf 8389566549) (lf 17046683653)) (node (node (lf 97318390292645) (lf 6936714450018637217824) (lf 97318390292645) (lf 97318390292645)) (lf 1549291054346960920) (lf 14093884496544902529086) (lf 8855355988668131672116)) (node (node (lf 9002857885867424645268) (lf 8560136028093227171896) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1892579) (lf 3440943) (lf 125358687682646))) (node (node (node (lf 10182981044251920580612) (lf 972880880249536572) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 15503909063) (lf 7584210991) (lf 3359091)) (node (node (lf 99517413499043) (lf 7674584206371291693076) (lf 99517413499043) (lf 99517413499043)) (lf 14295916739) (lf 8523800663) (lf 138550008840236)) (node (node (lf 91277957943850287122169894) (lf 8191201133424225517600) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 8389402709) (lf 17249050865) (lf 1135007169977630774)) (node (node (lf 135801968320663) (lf 8560226106682844512324) (lf 135801968320663) (lf 135801968320663)) (lf 1892455) (lf 3391803) (lf 126459138850916))) (node (node (node (lf 3825410069) (lf 6493974566855176880140) (lf 3825410069) (lf 3825410069)) (lf 6107537483) (lf 13577312605488510992432) (lf 3359103)) (node (node (lf 100067236438178) (lf 1153024868632461332) (lf 100067236438178) (lf 100067236438178)) (lf 972894631594852500) (lf 17249001689) (lf 123156980039726)) (node (node (lf 132503030849709) (lf 7674674287159932289060) (lf 132503030849709) (lf 132503030849709)) (lf 15101321431) (lf 3260685) (lf 123151745400890)) (node (lf 11585104751533025091626) (lf 1621357445551800360) (lf 3342663) (lf 1008918473160212556))))) (node (node (node (node (node (lf 155659) (lf 1080981565829988430) (lf 155659) (lf 155659)) (lf 68723570860085) (lf 1908965) (lf 3490127)) (node (node (lf 1319061) (lf 7674638245168773726220) (lf 1319061) (lf 1319061)) (lf 5167996997) (lf 141303419314353) (lf 3506559)) (node (node (lf 3288670247) (lf 8560226080294565445652) (lf 3288670247) (lf 3288670247)) (lf 52232775721031) (lf 17248985273) (lf 918829986730311726)) (node (node (lf 1466419) (lf 7674737337554715590692) (lf 1466419) (lf 1466419)) (lf 6510338137) (lf 3178773) (lf 117661435084876))) (node (node (node (lf 1006739467) (lf 9371954913417183887446) (lf 1006739467) (lf 1006739467)) (lf 139650796011694) (lf 1958059) (lf 3318163)) (node (node (lf 1237135) (lf 7674566188674247294990) (lf 1237135) (lf 1237135)) (lf 1062962225558880396) (lf 2056437) (lf 14362001413)) (node (node (lf 11611234467) (lf 8191201127926667378710) (lf 11611234467) (lf 11611234467)) (lf 9076798002144061571270) (lf 2089211) (lf 112162266251316)) (node (node (lf 103915996995749) (lf 7674728336952530599984) (lf 103915996995749) (lf 103915996995749)) (lf 141302345441441) (lf 3178789) (lf 17046683726))) (node (node (node (lf 2214731789) (lf 846767996055027750) (lf 2214731789) (lf 2214731789)) (lf 14295867589) (lf 16175177933) (lf 3391851)) (node (node (lf 1843361) (lf 7969669061156398088212) (lf 1843361) (lf 1843361)) (lf 16174948557) (lf 2072821) (lf 7527091331768779194412)) (node (node (lf 130304007577765) (lf 7231916398394055458848) (lf 130304007577765) (lf 130304007577765)) (lf 15101272277) (lf 141304358887615) (lf 116560447045686)) (node (node (lf 93696104730989123407855654) (lf 7969930291925018607676) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 107598678076773038304280644) (lf 3473717) (lf 15033172058))) (node (node (node (lf 1237015) (lf 140750239850558) (lf 1237015) (lf 1237015)) (lf 1777863) (lf 8523735087) (lf 3252619)) (node (node (lf 125356406513826) (lf 7305703368091958116372) (lf 125356406513826) (lf 125356406513826)) (lf 5973385285) (lf 2089207) (lf 810743595673223214)) (node (node (lf 131403519221927) (lf 7674737335355692335136) (lf 131403519221927) (lf 131403519221927)) (lf 53332690034767) (lf 3195139) (lf 14227767354)) (node (node (lf 9076653869361651826838) (lf 8560262142076933308496) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 131407277777063) (lf 3350935) (lf 138553901154406)))) (node (node (node (node (lf 1589410) (lf 139646433181774) (lf 1589410) (lf 1589410)) (lf 16980091061) (lf 892971) (lf 3490135)) (node (node (lf 1548437) (lf 8191201122429109239820) (lf 1548437) (lf 1548437)) (lf 5167947789) (lf 8892402629997261095088) (lf 918828887084204037)) (node (node (lf 3825541157) (lf 1153049057888632852) (lf 3825541157) (lf 3825541157)) (lf 103367511432038939215151174) (lf 15638143161) (lf 1008901980485697582)) (node (node (lf 12282405043) (lf 8560118003799113007142) (lf 12282405043) (lf 12282405043)) (lf 53332690018337) (lf 3293461) (lf 126457528238156))) (node (node (node (lf 9887797121270329483268) (lf 1144052852273938522) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 13624729795) (lf 7584194661) (lf 3391845)) (node (node (lf 1826959) (lf 7010555459613533536270) (lf 1826959) (lf 1826959)) (lf 52232238784527) (lf 2023635) (lf 15033171975)) (node (node (lf 33538124898341) (lf 7969930271034297679894) (lf 33538124898341) (lf 33538124898341)) (lf 9076798002144061472918) (lf 9445872513900345131196) (lf 12080332852)) (node (node (lf 101716973625493) (lf 7969930285327948841008) (lf 101716973625493) (lf 101716973625493)) (lf 1153045214564843680) (lf 3211559) (lf 125358553464916))) (node (node (node (lf 5436088337) (lf 140749300326448) (lf 5436088337) (lf 5436088337)) (lf 1026937276964839618) (lf 15906676909) (lf 3539307)) (node (node (lf 12013838499) (lf 6789122476433113088020) (lf 12013838499) (lf 12013838499)) (lf 1728595) (lf 16980549861) (lf 116559775957036)) (node (node (lf 8707709974640019669132) (lf 8560081971703559094304) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 6510305365) (lf 9408965512754617893054) (lf 125356540198966)) (node (node (lf 101717107957911) (lf 8191327249606954909756) (lf 101717107957911) (lf 101717107957911)) (lf 130307766132901) (lf 3178809) (lf 16912449626))) (node (node (node (lf 14429905047) (lf 7674485122781442850828) (lf 14429905047) (lf 14429905047)) (lf 1908933) (lf 16175194287) (lf 3375485)) (node (node (lf 88859811084653856798556166) (lf 8560081965106489327636) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 119311307530437) (lf 17114783975) (lf 100067235512366)) (node (node (lf 8781442908838841073806) (lf 1153035864554209312) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 69825498701903) (lf 3178761) (lf 15301640250)) (node (lf 11511025036863824265240) (lf 9076843046387410583718) (lf 3260741) (lf 139654889193596)))) (node (node (node (node (lf 565253) (lf 1135039055815114830) (lf 565253) (lf 565253)) (lf 34638576148527) (lf 811051) (lf 3277145)) (node (node (lf 103364831641740) (lf 8560262104693537964044) (lf 103364831641740) (lf 103364831641740)) (lf 112713566560397) (lf 958515) (lf 12214255621)) (node (node (lf 7046897705) (lf 8560009908611962896406) (lf 7046897705) (lf 7046897705)) (lf 122610110881991) (lf 1108019664322756792) (lf 9298122879135705120814)) (node (node (lf 1482805) (lf 6936804530807277813808) (lf 1482805) (lf 1482805)) (lf 6510223393) (lf 3227927) (lf 14227767374))) (node (node (node (lf 9961593089371192508422) (lf 138001326563388) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 55531042086981) (lf 8389501029) (lf 3539301)) (node (node (lf 999903581619536014) (lf 1153024868229808142) (lf 999903581619536014) (lf 999903581619536014)) (lf 1712209) (lf 1728691) (lf 16107044869)) (node (node (lf 33538124849165) (lf 1153049058022850582) (lf 33538124849165) (lf 33538124849165)) (lf 12691792317210438565912) (lf 2089087) (lf 131953475846196)) (node (node (lf 9002857885867424759956) (lf 1153040263674527792) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 811075) (lf 3440941) (lf 139652204838996))) (node (node (node (lf 5570207763) (lf 882808887701962812) (lf 5570207763) (lf 5570207763)) (lf 12027736546106338197510) (lf 7584211047) (lf 3441009)) (node (node (lf 55528894341157) (lf 8560009907512451268628) (lf 55528894341157) (lf 55528894341157)) (lf 6107586627) (lf 16443547829) (lf 125355869110316)) (node (node (lf 34637904994319) (lf 8560118000500578123808) (lf 34637904994319) (lf 34637904994319)) (lf 8389353557) (lf 17249067249) (lf 139650191573046)) (node (node (lf 135802102669479) (lf 1153043563014766652) (lf 135802102669479) (lf 135802102669479)) (lf 9003074085041039229092) (lf 3309881) (lf 131956428636256))) (node (node (node (lf 3825410071) (lf 6493929530858903093260) (lf 3825410071) (lf 3825410071)) (lf 1044953874766020804) (lf 1974385) (lf 3473789)) (node (node (lf 127005338427555) (lf 7674692292762348781588) (lf 127005338427555) (lf 127005338427555)) (lf 134704738771093) (lf 16577781943) (lf 116559910174766)) (node (node (lf 62125695688749) (lf 1153049058693939232) (lf 62125695688749) (lf 62125695688749)) (lf 69825364418639) (lf 3326217) (lf 17046683706)) (node (lf 12416630964) (lf 57731273498665) (lf 3211591) (lf 954875277229064268)))) (node (node (node (node (lf 581639) (lf 9298167936022699835476) (lf 581639) (lf 581639)) (lf 12819292335) (lf 1941707) (lf 3391835)) (node (node (lf 1826977) (lf 7674512145478718750734) (lf 1826977) (lf 1826977)) (lf 1062963875027697860) (lf 974899) (lf 13690830855)) (node (node (lf 3959808043) (lf 7674638250666331865110) (lf 3959808043) (lf 3959808043)) (lf 118211661586583) (lf 1040507) (lf 9298167915131978907694)) (node (node (lf 33538661720085) (lf 8191201142220318539824) (lf 33538661720085) (lf 33538661720085)) (lf 141302345490649) (lf 3211553) (lf 15301640270))) (node (node (node (lf 1140973581) (lf 882786897469407252) (lf 1140973581) (lf 1140973581)) (lf 97926681115943859833552900) (lf 8389500973) (lf 3211625)) (node (node (lf 158336117121048) (lf 5903633724897170210836) (lf 158336117121048) (lf 158336117121048)) (lf 62128917192781) (lf 8389566517) (lf 95669054717996)) (node (node (lf 103915460059301) (lf 8560027928508030550048) (lf 103915460059301) (lf 103915460059301)) (lf 123709622509781) (lf 14093884496544902398014) (lf 8855464075059188760628)) (node (node (lf 1499191) (lf 1153024871048380472) (lf 1499191) (lf 1499191)) (lf 1859779) (lf 3244337) (lf 126458199326806))) (node (node (node (lf 83418980840614172431630340) (lf 999902478013808700) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 127008023044291) (lf 8523735143) (lf 3391859)) (node (node (lf 125905692565667) (lf 8560027921910960783380) (lf 125905692565667) (lf 125905692565667)) (lf 14430134467) (lf 8523800631) (lf 139649520484396)) (node (node (lf 97318524510375) (lf 1153024869437767712) (lf 97318524510375) (lf 97318524510375)) (lf 8389402701) (lf 17249050849) (lf 8412724203990356328502)) (node (node (lf 7010591510958326464662) (lf 7969930297422576746566) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 57731273252903) (lf 3440955) (lf 131956697071716))) (node (node (node (lf 5972893717) (lf 7674566187574735667212) (lf 5972893717) (lf 5972893717)) (lf 6107553867) (lf 111225344864161882050265136) (lf 3383707)) (node (node (lf 126455515504802) (lf 8560145015501272629268) (lf 126455515504802) (lf 126455515504802)) (lf 1098997070630109332) (lf 17249001657) (lf 125356003328046)) (node (node (lf 131953275027628) (lf 8560118002699601379364) (lf 131953275027628) (lf 131953275027628)) (lf 17114603743) (lf 3162383) (lf 131948912164922)) (node (lf 11585104750433446281258) (lf 15638257893) (lf 3490125) (lf 1135019264605634636))))))
set_option maxRecDepth 524288 in
private def p17525 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x95600f825484b7007c12d453f8a3e14fa1f1c3b507c518ae339862e8c1719fc32445ef8ca217ba2bec6510af9161632885848bf7194430545f98ca217ea2c5c6670b1517a633385f88b9317a42e445bb8bd216ea307c62b0c1d17fe31585fe8c87196c32546318cb619622e2c6690b8917ce33486308bcf179c2f946418bce190a30dc5e70c3517f62f385fc8c4f189c32045b18c4e16c22d5c6270b550036336800c8bdb19b42f646258cd618922d6c66b0b59128e33284a28c9b198c25146498cba128a20dc64f083515de326841a8ae3192420d40258aee00922b7c5710049159e2b78024801b159c0064a378a3e29120fcc52303f10806291820083f7148c0fd41ff8a4607fa2a1c51f0a850d36290834c87930ecc1e443cb87660f2a1e6c3b3079919c629386709407149452349ef88ca28da2a6c5270a99152e293854a8a93149c2a4454f8a4e153a298c52713dd0f06292853081a70f0406943f1877a0fc21ebc3bb07ad0f661dd83d887df0ef41f743ed877a0fb21f5c3bd07d5220e28e8a0287b70eec1ed45358a4a14d2299c5250a6514be292852e8a5b1494296482f8a3a20ba1eac44307a904c609a813111052aae026805112a92aa6012805b0b1215c2553c7eb0e0605dc36e42df85be003a141c233050527c601980968c0f117c1f1416193e2181a0afc16102be078250fc3bd01f6287a552c4c908061442551c43b01ae04e2417c5210a3e20ba41ac3b3076a20d2406c37d1411146e406851a954313ac26583410a2920361b783691019146e40983751055146628c84a50a352a7e1a583b0953b07dc2894a9b89960d242884a9993ea18b2231c3b508c6138c54c45bd886e12ec08f821b0b792a6607683e28b7b119c29ec51d0a790f9e03e83e682bb16f40ae4a97876618b42e183c903420fcc0f58512952b12ec21b852b8a3a14aa549c3bd143d2a2e2e385b98cb616e24fec11f13f9287e20084e9151514f62958a1f0a79181632d860495230dcc29d4a8f8a46047c10b81f8951b0684319c6330cb6171a330c669059e1982508ca1109452a2e23583ec87ab0eec1ea46398c7219a430143d58992100c1ea4a8986820c9a543c65b0c652a1622f83e08ae7199c2b98024950712ec21b83b3037206dc06a8203079214ac18bc6310cd219d205bc317063202da537c6110b2719ac2c9465f8ce6197c2514827904e1b2410386c2904f082410587248aeb15d40124597817a29bc2cb48258c2616263368588903b29c419e481b8b4203123fcc3530ff11ff640d83610ff91fe61ac83570ff12056029806a901320541b2836706d2202240ac81d102a0dc4413480f904a0dac407480586da0dbc4024a818fb629fe3e3881d86e61eea3ffc3570f591fee3ff87fb10020d5440f47fb869e0d443fd47ff90561ffc1ad881c94fb05ec0f885d30b7d29ee3f7821b0e0529e653687ee8b9b19a42e64a77898629d633486618cc2128a30ac6670c2929ce2ce857f8cd615fa538c0bd0c2a29be33385a094db1dd410c87548af319b42bc4a6b84e214422e5c5dd0b9515d62ba805d0ca21632534c33d02cf00940b3861693e718543338608860714944f942fd85fa12a41814a67824e003a532c523043218a2510c52514411836334860c8c03116c15d841b0c020ad2512c62b0c0d19f622c837309ba19122f2c5e90bc918ee32d863a8bb7148c10c8a248a7b19f42ed851f0a7a127c0fc4a63941a19ba530c47d02ea05b2514c3b51451297e26d845f0a75297612983e094b70bec52cc243001d295e2d18a5582ce0092323c5a10ba7199c2e946018c8e19cc30046198c32175e31385d694a7111c2454a5188b214ea325c64b083519c623685488ad315a43384a4f85761202526ca3d0855292e126829e94931154018814c8c3b19fc30e45418a3e1502523c4d10a61291623285408c53137c29f456b8ad618a2521c45909be14ea188c33506210cbe16e800e86530cbc25783289483119c28f84df043a14f24fcc51f09b6117c29e43e5876a0f92322c9f90a7515b62b68645083528fe20d866f0cfe1912311c56b0c45187e339861e947b0a040074a3b8a76282e505861e947328ac34143bf877e0f040074a3789ba0ddc29d4a3593ea194a519c4591463147c29e4a2f8776133c22583d6945b287c33e45bd8b7a28ae334863893ef27dc20d4a2984a60f92513c031029d28960c681f894470b44187453b8a3e14ea510c4d10a59287e33f866e943b03f4239810087cf07c401285d502cf19442ba40ff87ce059c07f4a1b8196039a0dec1d103ed06ce0d984ab037928662c4866d0b3d078e0c781e284c313dc13049459432251408b894e9433044c08a8956942f032c0724a15899a06da117c22f04c6099414f4939820e04544a1414982920a6c0194321822a044449c431d86420c7425c497792ee11e44b741bb899a06ea2d4c66d0b51040606581008beb19ac2fa4a13818e0dfc1d64a118cc219a42ef4a0f85a20cd41874a0d8cfe176a505c5690d0127ee1d984c3087627ea504c06f0655281e1dd83d4940b0eec12683da940712fc21f820b0a55280628f853f0a821244205852a93ff1a042eec6730bb927f60c581f893f7035c1e649f988361a044fbc6730c8d27d633f867c93e7134429a49f18ad61a1a130c3bd08e603ec1f8422f845e09824f7c4f30a9d) (ReplayFast.packedGroup 6 0x1cc325464989b619225c9c55f148915862b0817095a713bc5694b9188a20c0a50ec0cb14392ce610c8b390bb52e3e08e821903f12d765168b4495ab01fc5ae44d782fa2b521edc2110a65038626b80e10c5e0f6c533440b8816103c57e4b8d828a06125c5c31b00e108e61c9823885f3114429a42f385e60be425c4b77860e2dda5c4c01b00f215ca06cc10b078a032406c4039801200e21e9c2af00750ca61a1832881cf0f4c073448f8892123a2f7c57916f516ae14785808b4b16ac2d245cb8322003a0e4c18d0392172c0fc423985ce0a2c2f78238970f12a425785149037010440d4171888a28820b5c171084e05aa24cc49b0932106a5c2c3ff16290656225819497071a242a04b8184da0a7a0e9c2290556074a589c07316252dfe0278b4096fb0a345bdc02716f528162268a0496f700fc0164b79845209525bbc2ab04a92c0e1748b0283e706740f9433986722c1c30945ef8bde0cda3fbc2590fee08f21e8c4cd07a12dd65b6805a96e70e540624b6780f62d9a5b8c027007e00da5b7c0bb0c8e07c25b6c58916d7167c05d4b698b3e03125b3c05316b52d96145823883a70c3412a41cb83a6072c25c454d89e615325b1c01f0ae52d86147802c836301940d281b109712d7e00f87fd802e2d0230cc33d0c3207ca3fdc2af006d15d600985748ff3004c03f85748fef17b42fb424f845a093a0b4c1690ff61ff41ae835f0fed05a63fc87fa82c7058c0b4842a87a30f4450d4aed802a01e400d8aec96bb01744128336960b01cc58240038bf22954001825496b702f450c805c96b3005c52a4b578eda2c3610c874c8b33066c03e805a80d301cc02980688adf15cc2b7857b0b122c32035c59900d52d5632185e103fd2d4e0358a6f066d2d4603a806a969f130c1e281a0891b05f424644cf84220656267853482cf059c19b40d181a20652227c44f140d2d3618c80708bdf17bc30b4b4b863e0c9425c4b498196038a383c4d10cd11ba625f84bb0dd1141e15f82bd0e0d0f6e226824507b513fe27f850709712d1e16a834c968b137c518446b88d610042454b43945a14ea32cc3b50cb12a4626e8a90968315cc40d4b3f84f60ad259ec2bd04fe0ad259dc9f514bd2ce62f286891461281626a8a04966f28c420a81f8966b13d41f54b338c861932598c4af04de1442597c25313de0ddc342860505692cb60c784b89657116421982bf08f52ca608e81f8964f0da452f4b2587e605d423e4b23849a0f5207ec0cb01f918ae3158654964313b40fa81e2963f12fc103852a963b28d423d4b1b844601c2154c47302d90a86154841f0541175e0f6858f8bae163a077c3df01dd2c665388336962f06bc0324ad388e2153a38ac4a5095e0bfa386c41d084a0a92385c45515a50dae385836506d61c32385c71506ce1c2a57cc18f15f12c5627b847301f60fb20f3c4d30a69077e0f384b103bd2c4e029805c9623163c2eb81f2819f033c0734b0f8ba607ca586c05b000e00aa1ebc4c907ad2c2e0ec81cf09712c26575805c960f162402e4b0580a62c0e02e85870b26192a580c0f10b4f16b42d34581804e16022cac05b0b2a01aa2c0c0370b0215e40164aff8936128457eca3115f727fc0fc4af989da078257bc8270e72271e36e82050ee9256e4e789c70722256a18bc317078d127e24f81f895eb010c020894895e7013c02288a495e310fc25e852a8b2b16242ca4aef88ce150a271c18909c52bb60888a54846f10e411b4aeb8afa163256dc4ed15b52ba607d81e895cf07d456e4adb899a2b6a572c0d709860f22571c41904012b8624f854295bf081c3274add831e285256dc1f50a292b661ac879095af063c0fa81b495ab04940a64ad3824a10aa568c0d703412b3e2738acd868e144211bc237079906de03181b69597113426b8a06955b13245564ac989ce1532563ca3908c52b1627a83ec89c70ed42718a748ccb11a43324ac38c1619ba52bca5701750c461688310958310a40a641fb831a07ea26cc4d900c60bfa0dbc4d9036d090e12182fa957f00c40318096957b16242b74abb88a6084429a4ab980c60bf2556c4e9155919ae1ff866a956f13bc2388548956b115401882a49567131453a46098bd21822558c3f304a20faa556c3ff07d60fbc20e8473155a03f2516ca2d0a552abe06780e2955b032c1eb4a9780c6064452c8300950b11c4277826704ea0faa541c2db05f529762f380249497112c267852c849311341248a06948f197c340480d88962032522c4c70cd1289e085857293fb035c331466b889a19aa40ac24d05f520362678a068cff1134525467d88ea19ce27385488cdb113426a866b849a281a334c4510a59180e30186678c1a0c3a332c11b0c85198e2618a968cbb1474541465b8a3e19f2300c27b0c0119662708a5c8c0f0ed4303465189f22032327c52313f9192e00d88148c930ed4542462f88aa289a314c51f0c5107f629181fc878f0ecc1e3405b8026016a1f0c3b507c1036600a80d881b7005406d423f802e08fa11dc017047508e600b8238847b005c11e402b802200aa016c011005900be008802e80d7006c035406d803601b2034c01b00d1017e009805e806b006401a4039803200e201bc019006d00ee00c803a81df007407740f1803a03c2079c01d01e50186009806080bb004c02e4257803e095a12cc01f04b1)) (q (ReplayFast.packedGroup 6 0x278e1a08510835b06b40fb48bd93d6278c15688bc80bf10fc4fb400b80be002c06d4a7d804e2eea2fec4530a69160e0898a7c87cf1a042ee86830b8a1a142dc8a87087604740c582050986035c56785db027206845df81a3022a0f9a01cc0250ae617f42c1803904ad126e24d86429887082408e821b15c7119c24b441389ba104a100c37305aa104c57182010d0210542a14a2989c228a2620c68513dd30fe26d8542987b27fc5724ab385a62aca5e8c3b317a128fe1d98437147e2a5257dc49917c928c61e685f30cea2a5229eca87159d125e29e8a31092e2bea518ca31092214f25a2c21916890fc6218852a87db0fc413483ec945311845144a5389b62d0a407c809101d11b62368a52987709fc3cb44d784121b7a224c44909ad04ae066812a885310a414f421d843608743a04c3986ea1d925dfc13b009204e2323c081018a191c0f64b25843615024fbc11b13ed127e2a0853f082a127a189cb25062519c608f8bbe8ab7156c1bf8670986f0dd451b4ae18a3e119413d86430bc21a1457081f8986b10ec3214a118a3e063450885da986711642a04bfd87ea2ff25bac07b16e9102e26f840a9863007c00e83e4985f11941ba853a985b0d1c615c4cb0a2930a62758516963b116458e8a5095d72bac5894c27848e0bf2612c4450aba306a611c36d18431374528454d844615320b0c4df056a058429d4c1f867e0b6c3284c1d85b60d04195454f89ce153a01ac0270069306e263852c983326dc47882eb1351305e11a82fc982b08d45a9c059060100065a9800102cd304e1078a028aeb014c2ba4c1184fa190a607c20f088a0c0a606ca2f16920fb2605c20f03292f8e103873a87a701141e94ae589ba2f8a11bc4c1046d0f9626d83e482bb064c0ae4acf88762b9254bc4cb159d12ae2558a969813031c1be8bee951b10ec57280d71519301e1088c0588a60c0a601c37f0cf90f6e22983da89e313bc278440d881a2c7a600c3f317fd079e22281e689a7083c2694bff88b60af423d4bfd88ae11ea547c18d151d1656029859497f7047c0fc429d88660a72247c17d091d2b8e2ee861f15c5113e26a844e891b1124237848c89030af42404bf9857e10cc2404b3f88ca2ea215cc2b9167d2d4e03c8b5295c72b8c1a640e78196039a5fbc425054d134e26983c097eb148c08e84350c851fce15e82bf0fe52fce1b78a368ddb09b418046c18d8208343764bf197e21ce2344c12508de05f40b6462385b60cfc26c44138bca1a242f1862305aa0dcc2a1841306992fc610686dc97df0cfc1d64bed88ca11643d14beb8f3a0da43cd4be9949614b422287de97cf0ddc3dc4147823a051a5f2c46506ea150a5f1c46506ee150a226c4670899102e0c68219081614ac5f18be482df04940b7414788b22ce209ec13d028e10aa226c4650e25071e0f581c6848b113451e800f048a0a7a5f2c40b14592f8e3378415141a176a59ac47316692f7e5ef8684838f03ac0e34b5b88b22d6a5cfcb9f07e12f8620e870d156309ac153481188b2119440840c1823a2ce205fc27b08f62ac415a4021817e008406040f7825203da172c68305ca29d25efc523023a2ea613d8ba89417282c5484bdd88b22a420f2ca1703c92bf610d8467023e2bf2599c51f076a117c5994bdb88ca1e725ecca0d0c592f5e234827b0ad92efe13f8bbe8ccf199c341414d884e05325eac44902952f4e07a81e087cb117c1f24af184122bc2561c18b15862c7a5e8c42f0c852f3e0c9800e966f177425089f6882f147c20b41e3843e078a251c4ab030e14d410181f8882f10442518a750bca1a0c59b4411882e10425e6c9d313860bac47e4bcb844613cc2a54bc9841a2f1e0be8125149126be1cb89ae89e311c41f5422589e211d41c08224978b11d4112c2250a9d19ee1da846104fe190a2e4c5c90cf52f0e10f8a60976312f428e82d11761128620b84a103f12c9603380eb03d103de07b8b24978313b426681f50a2d0f161e2823a977f11a43214bbd8852052a2d2c5a501b52eee01b8a7394e602f25dcc44d140d2ede50c80bc88fb116c23e4bb1876a2ec25ccc19317312b5e2668ad695d3087c5744bb388b62eca5dac45103cd2ece15d847a8c5718ac23d4bb189c229d25d6c03117592ebe23884ef07d92eb6162870c9757107c214814e8a6311d41108530975311043214ba781ba053a527c031012d0a7622d8a4e852f0a5c14e842a974b182c3164ba387fe2e8627483ec87b313241ff8aad04c60f625cfc25f001d0aa607d82a895d313dc574423384660b82414c37110510a9651e82a48cbf1484169865e973b15b43294b2588e605b459283ec973703542314b99825203d40694463886e12ec1e4415d81f2034a076c0ed02ba118a5aac52316a929862398b1501f60fcc5304b5d84c209a458a4a2d945a28c2594cb1f14c62b7a231c3f508c518660c5820516510216042861896b710c45ae433980fe0ce2001c01f00052cc603d8b5a85df0bbc59846018866180259cc4df1671038610680e08b5700fc2d54b2f87162d9a57fc465165d10462088afe971f06345c74b4588b22d123fdc0450ff52e5e03d805c8b0300fc2c040ef821603ba567c559159d133e22684ce83cf083c0f34b958896133a57cc1f515f11966230865895eb011457a4af380a22bca335c4c90cd5181e26d86068c97) (ReplayFast.packedGroup 6 0x4c03e8b62801701f40ce800a8adf004c2b747f581062c6219cc30b00a60ce23bfc51d15851dee0c5860b13f90556453894102aa2522226c07508991b8e15f86e28e231c44439804911d11c46025805110e1198e0c582050cc5115e22e845b08ae1c4238ec2631511177e10285de8e1f1c7415d870e8dc70aec371463395a218cc4fd477989d63072221c4430ef60af43bc475d87ce308a376c4e907fe30322efc18b17b218641f985e10bbe146454385c503d629da35ec809100a203c41646b9897e081c20546b783220392359c37d07591ac626681f50a251a861df84b88d370fd456746918316254a347ca1f14d91a1e1b683731055196619786378dda0bfa307c60f0c6b1eac1ac87848c1f0d5c1b087888c0301e4185833a8bc70ed4129860083f3081c0fc4541843a1bbc10c86f08a7f1e440bb86f28947157c52541b5831e06d2036c1c300d9113601f8a730069105610d8aee861f0ef43078a2504a60c3a1dec3690d0e14fc1b486870a8213741b4868718660d4c22686350fca178c20a846506a20d3c27483bd102e201c3fa88030a4a131c22882db0efe128c25c444d8c6e30943438369089918de61283690d0e18d43f3444d946e1504314844c88d7131c2008a6b08d511362268a1f0eb918d622f8c3e8bff018c63d43e987d204022ddc52118210a661ca839312cd091614c82448527196414986ac88a70b6c1a0881485271acc3478c250d6e0a4c3588a4b0aa21af42298a5f0d0a18c42dd83f30bfe10d45ca868a8bff2ffc35045bb8d520d3c1a886a30cda1a72229c36f0d410a4e61286b7098e004400a8017085e320431a86370bfe16ec3488c1b0782114c22882030d161a7409d82bf08320a4a348cc250d6e32042f986570c5a27d41fa842f08ae154423d86bd0712297a347c6b906a61aa232cc68f0d5219641ab86a28cb30d6434e86b30cb21a6c3534659868e196434186910d7a31862ac8a128d37132c1a382db048e0bea32cc5f314561a6c358866d07e6196234dc015002e10dc63f469188be2a4232cc6590d411a3e35986b90d36320c5c98c6108a61a3c1aa869099071a6c2af86a30d16114c510469b8abe004400a8c2519061adc35184351406292c10186b1190218dc2dd813b023a1a6a641cb930d3a0d543544c81885e320251cc659147227ba2e0c6410b81320600a801707ea0f2a63fc4bb07992036225852d0a162032301c4e104a611841b8827f05aa180c15a4c5b80f2316a099c89102662612572ca2914722b9263ec07906160ab416044f3803e13ca559c5211565106e28e841a80bf147402f4a3f8a3a28fa407c385101d19c62908670951708145454c49897e3122177c42507d9093e177824e94df01cc537412988ea04a20dac4cd03692f862128be09667136c59940ed88ae03b232ec4cd0cb92cfe28f8b3e951b130c54642ef89520bba5a9c7fb072229ca537c05300b513ce0278a5480d701cc029830d001201aa207c38d14dd07e62b485dd03162c7c20781f882e713541268a0501aa037c0d1832f16a504a60c98223025203d427981728a7b14f43424535898e14d263dc2db06822f5a5b9ca4b0a122032538c39312d517e604982fc837313340dc458594e20cea298c08316e513ce29884f3016607a2187c46506de0b5413f830f07260ad2004c5850bf200dc004825498f301f40ce81ec98ef06940fb4c7589da145a544c2db09d62a2231cc4f900de0cb21f0c3e10c720ad25ebc4cb05fd02fe22d86310c0a0aec05f49e389d6132c4f14139886a046c0bb813897470814506c11d031619bc3beca0d03fd06b627681ac88870afc15d877c87b311cc5c28ba316920f621ebc44308060f5a537c07f06120cec537864a8957070c034429d896e12aa0acc43302ae056414e8bd70ca531ce2188217165131c61f98bae8cc7186406b8a0d0cc504de4d0888d026e25ea622c54b083a14b2568c4c315a126f662289bd033e23d2631c43b18c5313e263855f07812bf60c58afc8a5f1114263855d0a5d31160cc8c4495c7081c21ec21b15c5106e105843d0766035c63889fb050f0a1c1478c4f083531c6105843d0c5a18dc2b685bb051204ea571c11f15c531be104849695bf086c56f4c6d84f20a9a635c18912a5160615885809423137c5084c6987ce297a508c11d142115d600d857498cf11642188b42969f137c5084a77969e27ea4a9c3b314ed24ee49d819f12a5319625284af0601052e22a814a9447094c5114c63876615b42da8aa298c3157c60d4c5f80ca0bc417b84b8988b067447d4b6984ce0caa100c4df031a0802016cb690af21624622802c98bb01340624bb78b3e00824f9cbb700c10b0616089f3066d316e18581668b2b01cc2ca4a7f8afa00aa2bac0730ae920164028a7e96d715e45b541f38b42174c03e810f03e531661ca833c98af0a340174035807e00d22e7c5ad0b9e07b2554c053155131563e480d70da52af6030801f1579314e04a82fe98a302c40b94825904a0cf23abc777042e1d5a627c5bb02752f665678bd90c312f8e3f78be30eed3136204851687c713841f14c4b809a191a624c18b040e0682623c5130a2e0d0c2b24a8b8316130c08e80d715462a2c0d04c45800e2e5a5ddc07b017527de13e827f0f050f96195832d06c6094452f8a3907c927ae37d81770da527a61cb839513d1))) (q (q (ReplayFast.packedGroup 6 0x1ec0308a19074d005647788db11da23ac43888c1119a00540888309008e006c0b343eb91d623a438888c1113a31f447343a7817a011c020886c874b23b4438889d0b02239a19cc24713e10c5e01388b48533098c4d6424184ce26b20a9c27502a507161cb89b483770d7c1a9878882d71e2c1ac87c6800b00140b5850f02a505ae002827502d505e654a84bb062d05ae0b58063099a2e1c17f416b800a1424002815380c609bc17e4135857e0aec3ce40c588ee141c38787088087010c453408b899a03140dd408580fe172a002c16b01fa018c171808b011200140428479022a242444a8049013215d44994085832e226c487804913da27641468135005e15ec2c58a6f013224da002c0850a1a054c0bc847902d60264044808b01fa0b8c00280430092026c4374005822a065c0e28575125e001443c41c5822a15d443c81351249054e0bc811508f205ac04280990112022c07e817500c623dc43981350a1a018c0448873002223143888905171215ec0a94179810a143404280fd02d609040e280990112022c0cb82e309e616342c8857d0c360a6400d805302f20e9444b839306710e960288c56867301cc19e889682f301440bc87f9112e04d44e8429980a224a443d8135067109060e280890116018c171889313960264024813512622c4c2c6857d005e0a3c4ee82410aea0e940838994838b0224045817500c61c4443a88fb120e04d4146802f0af6185404c88c90a1a018c17182fd121601e41c983370616098c481416b81fa0a644bb816b00c6065c17181c507d611e448483a704ce27821f5c39713d907164bb83eb08f2071448443eb92ee0714487433998ae21ea14cc16b0a1a02120b5c5d7010a05ac031809703560bf407e819705c6098c31b829908f2259c48a88d3067225a214cc56f07d60a6231bc04d0c6e11e408a864700f60e9c030858d125a277c57689868c8f21cc48281a7118a00441ca801b14d118de35381c50531175e26c82db0c8e02122e5c39306790a662b788d71192242c46f81a70d4e006c00a810d14d105ae031809109b20b741d2816b08f2136416d80630e2a0bf413183ef01fa02140cb82e30c8e18dc2e58299074e24544a085d712d10e9e0098115009a01ec55e42998532277a0b5c0fd0ade136416d806305fa098c042819705c6191c0b583a7038a1a9e1cb839513cd0e9e4838397074d191e0fa80708b9707142e5463791c2241446289010baf0c2c1ef87be8b9724544b3896900a60c2c56a43a79192242c4718903020e0c2c35383a68adf0134028896c89e70184537807f12690fae49f8917021a15d21d4cbc500790e9e00d8c5a874b172c00780cb0375069e03a8083118d05ae49c894881fb09c40d3408593fa0212062c4b70c6d021603180c508f2021407e88f3032e0b8c4aa8aab02d50e8e00f8a5483e71b540bb86fc81fb09c407e41c580f6018450c8c5c838301ec4f9400580fe01842b7858d000a29fa0d3c063020103f603184cd0e2a145a042c2e3010a065c062811501f9040613582fc810b1334042898f095e144a042c3eb041e021426684770201054e01580270136227a080c56509ce0d2428b40858202031423c8063032e0b8c1c2808502a6235448683a91209021608a808482a7054c1d283a71211054e46983a311b104060cb80c5009a020405d8081022a0402062c9fd018a255c02682e300c623d403d819702a503160628077022627f4031819705c6069c02680770226040405d41a791ae2c445894101961e1682062c113032e0b8c06280fd80fa1bba062c9fd0202031403188d70102013408980fd11ae0e541cb898b121503f635786ad168103160318197070a188c06281a701fa063c03e8071122e24640f98c5c81fb044c46488d7009a191c0df8070818b03f403180c5037103f61c28113032e0b8c07e807d0bae01842c4859f18ba245c4a181c10152258207ec3850226018c0cb88e31192235c0268647038202a447f40c5870a044c031819705c6031403e85d700c206fc2c3858901fa15fc2cf815118ba245c0488881014e00d445440c58226232446b804d0102191c06281bf0b3a03f42bf81510122029c43a8035114104064fe8063032e0b8c080895711ea01340b5c07b02a72db40304101836e27f4080815300ee044c25b8063099a065c1718301133609ac0b580130bae2c4c0e2858d1286264c279899482d7235c48383970226238c46b81c51895054e0cb81130202054c03e82e30ddd054e0db818f00c6232447181750152029c47f815302d504060db818f0962018c0d98a1d020127f604583eb836e12dc4c7410182020fac4cdc4b704ce13624c7c063099a18da4c5c271120d1bbe588806084bb097459a416b842a07040b586ee9313150438245d780fa175c030494991ae15d448b48bd8992281a35ec3850d790d9e1b3836f0fa106a626681a9097122e60a28032905b20b445c8115020e263a45cc82d1312042c4cd482d8212045c089898a8a5b01d403988cc80d70aac035413795d600aa099c8bd055e0aac45c40a58aa2131c2738c450aa2131c273852d083a02942a44131826e04c4099482b8982197a235c4e908d5205e08e8c6e902b2e8c441480f84fe116c51f414188b20502404c43f1885050608e82091671038e5638a40819b050406680e2900b08a45b24803822e) (ReplayFast.packedGroup 6 0x14445a403f803200fc1a4803307b60d2c0b4413381da006426584e70a9a2a72025c4770b2900fe01f801901da19cc212841d04da15ea01fc0ed003219cc20e8c1b011603b400c867317c2001407680190ce61074510834708ee0b34564809d015a012c05482e30cfa099c1998097042604b4101854d08ee0b3410a8ab702b200fc09a8133072e1fc20acc2bb06d503b61bf827101d904de41383df0e7103f61cd879281db09d407680190162139c07e40ed89ce0064058854b083a04dc02140c588ae0314221844f03e6047c54583eb0dc61b8410b80ec826f00642738a9a807f22ec44a8027007d04ae3da83530f55040e23b81aa81fb03a42a540d3883a2fda066c4c70781022e30787b50f260d543e7408591e20bb44d44043983605a201fc933121204dc44a403586ba0d3c3e740198ab20d2400c826d0aa209c404682a102d1006604280cd015215bc04884fd007e0ea4286809d0a8e15ac284847704e206142938bc504460efc542810304ce20b4045801901a600d200cc04301fa00640958296806b00d42be40cd819a15aa074c41d084a2e02066c03f0a9e109420e8271170100fe138858b007e09b404682a0807f00fc04285090a1a162c0668159142a161c5658191048903362c58271012201de13682a0807f0d241cf8551010a1514284850d0a0a162c1098477030a09c42938587007e01dc07480cd07760a5c5dc4077842601dc39c872b06ba1cc201fc39f04da2ee4074819b0426067423c803e833b106c0ce4159942a1adc0d94085854600c42964019905a00d40ac80430032021400983a28a5b0d242ac852c854715642c083490b1a09b4138856b08aa0a8c5d5828100ca0374007458d8b1a16042d58096874705641d1801b155116ae23b8595013a153a2cac475030605322c6c39f0add162e1cf856a8b0f027c04b40fd82b203f41768965128e11e44b145818ab202442b7457d8526295a2b7c26d0ade15aa2bdc271054515be13882a08ad70d24296c55102d1069e20f8ac0829b10740a64035834e00d2283c11f101d13ce08e8b5488530474104880e87bf209c10286dc833b25e44cb819d11c900fe4de803f11bd0e6e1a887ce86d70dac39487350e5a180c397436b86d613cc1ef436b8852109c33c856b06d61c641ac870886d70dac1cd441b904e271a1f5c3eb08360af415f875888371d7c3b0841b0eb513ce2188427165219e43b687690ed615ac1b2839a8957107c5de43df8f4a1f0c3f386030f9d066e39482bd0e610666218842f0fc105564d389ab116226c44438039856216aa00cc01902b225b40aa895512ce229c25580431282004c03e83df0071021604288cb119e06644684077833601dc47b819d130112ae4b588a70562259a0cdc0770336066446e444f8fe61f4a214c7130e2e1c84301871a85770aec0624427897e0fc203bc97d11e6067c4dd4019803e007400c88aa806b00d445f8077119d0fae37186c685770fac15d87450f4a1ca4639876487d71bcc3c987430ec631cc39343a7884210a21d2c01b00ea1ff21d1c91108f2245a0a9cb49089e286a07ec159128a054c07e408b8036022a069c04d01a505660ac88d28087010c06941a780f6069a021c05100850e865b58b7a82d705ac3ec433981022dba0f9c731057e1c9a0d5c9eb154e0d4c0f94159919a11e446b4153929211e40d540fd8aea2452045c01f003a246a042c93b0336067449e403f92fe066c4c1403580fa01ec0398912800b001400ac063099a005406e8658802b0834031808a802326e41848922800b005404d80fd08ee00540c283a1000a018c0cb82e30022026401f803505fa0b8c13183a4806b001404c819705c60ce42c3858d0b2215fc2be861b010a2dec04e842716e200d4426884b02b2268a042c8b3010a22c201fc871110e222419c839300fe2092008c0150132001423b8015030a018c0a983a10746065c171809f013a099c01f80110a1a0e9a008c4f30022161c45188ad115e164c255401189e6109c00889b3022e26621d3c2e3074e15ec2c58b1312450e8e171888b111a02641d181170a1a22121d2c8eb11d20e4c1f543399626018403f8920807f23a414683a480231634008803f084e0ce2279cb1300c201f448e44278b0e16342bf857d16e20aec5bd43a3874621c219cc91f00e60ce21d3c8b516fa26d21d1c86d110e21dc02285748743018c1a482fd048e00ca025c3a10746012c022886a874721fc01f88a68743011c027804110dd0ce61d189aa864313b435841ab8aea24420d3c08100ea230a0b3c04f072e2d9a00ac3490029034e57a8af3116100560a9800500c6133423b84d90e2a12dc28b851117820ce410781ab002a15940b380af065e02b45e2854f15a6040c21380d282cf018c0cb800502a6136438a84cd0a2e2f0416d8071067206ac04882fd05c60e9c0d3826b0742059a0d3c8a510fa2334488894f064200fc2ba416782ce23bc47588711182236c0d38011008e006c28343a788ee06121d0c395135d00560318715099a145c19c81ab09b20b6c5e0851105fa065c171818501220e9c1c28071002a098c1f5816709e60c844a74015870a01c41d0801502ce252c488894d0612165200ac8c10a5a0052283c11114d10fae4748871051a0faa279c167114a244457a85748673018c19c82fc874f02bc13583aa82cf)) (q (ReplayFast.packedGroup 6 0x1dea0f2c4ed098e07943c58c4f0abe128c55d820f0f1a1b2c15d872683cb131c26e836d18661a0c340860d0bba0c440338abb03ca1b2c107865883cb131c55d81950d96079432cc6190e4d191e27584cb05b61a82322c4dd15220dcc16a86668adb116c2b6463784fe111203cc07900a62c0a315c76b04121b4a26bc4d70eed14d613389c48a5714d43b544f789ee14aa16fc651096e03d627c806f043e03d20f4c21b0df503d616f80f503d113863a18b450ec50efe1f98a8c833713840cd41a9877e06a2216c3bf0859108e1df842289ff0efc27f460f877e293209ec3bf027918261df8c5e85e70efc1794163877e058a0e5c3bf039506c61df81b0891f0efc5a5446f877e1c2a18ec3bf063910ae1df842a88c311bc2474413877e104a222c37308c10ea623383a885bb130c222424385ba090a0f1c06f03c517f60e68c768b0b020c2c245d7887e205a005c10f00150c3e270830e82d703f40b545cb85f22bda2e4c76d0daa08243ec45ab8da616561a786ce8b1b095c30482c28b17274c1c989cc8b0f0d1400c432d865a098c17d458184c618e22a3c4eb0682151a180c2db060115ee16d832c871b256c1c6857a829b1e143d583590f69000600d800081d303a40a6438d871e0e344ac413b81ae10ec09d457d89c2288a189c4b7059e094c270860d14560c4a0d9c55d03650f7e26183de8af727241cc895c8753086c1d48bfa880f147c233811b0c89092626484070491031621780c488c30b54230456f82ee1bda1bbc37706ea0dcc403437790160ddc410456b8ad60dd41b987988ad72f9c3cd454b89ca31aa2a3c4cb0a2d15162658acc8a832d743f2439b876a0e6a29ac2190e95077e0f581de86270c4c514452d93a624ac18489d68a5711cc05fc433017d066e129819a82df0fcc51c40b5816a05ba282c4bf0efd107e11a8178853f107c14f450389ca063453a42f184360bc432744fd897e2d6a245c3b309822842212c76d0fb6086c37e441f883e109424544fb80c607da20dc41b0f6913d61978a5a8973068c2e4852a894f10dc25d8a3088f3129c256851688d712bc17d41a788aa069c52482a7089f049c52c442d8a0613ec25c41df81f6077a211c4cd165904ae3ff87d8808704ac0218195084614d4297842d08a2113a230c45914160d32227c7bb0f8e1db43ed87d30daa1e2c3eb827d0766047432d44458766148c0c58ba513f5010e021812a873f148c348404380861dac2278767088a0e7a227cb9106070d443b1404380860c0c222c4510a69110e3ca83550f6d0c0e181844186a20d6c3d543038f1204de1a7878480872e4402187d106a21e52021c303088a30145c881950882010c3dc83510f0d010e2218043023a113c230872f026e1cda230c3510f9a1aac354875c889f0d443e444438d3e1a743c686cb0e4e1d743c8413784fa04da220c06313e1108e26385fc83cb063c0fa8ad709da079220dc6cf04121d9a20bc4a9095e14421c4c4090a210e1e1c3838888272c2c63a43eb93d225cc1c9896e8487132c121438987d629c44b84387870e0e2c1c4896887d70e541cb89e4878312ec5a142018e5e082c36941fb848e0a82095c1fb078207ec209812a826f0ecc217865a825700d407e87cf0fde1f0c34384dd05aa04ac10087390fde0fac2b28b230fc20ecc0c58afd09861c0c1cd84170d1e1f9a095c7cf0f860b543f784dd0d0e03f401a882f083604ac16a84dd16461f8409b820180c62b9c53682010ea904de09b8739178e062c38189530d06105220dca51000a1a0c34081370e72187c22a80310316254c3f0834d049a31b2209c1fb07820d4c3e88353006a03f43dc836d09ba104c1f5856516461f2421b84bb087a2d0c20586fb08be1d2c50f87ca8827082410386d3157e1cba1f5c9d3072a257a0fdc3eb08361eec3ec87db0eda1f1c1ab87ad00c62b9c3a682a3082607ea20dc3eb0e6205ac3b687d90f761f6c26e8afd0dfa106c2b28bc7102a1b5220dca810706275a1f5c3e10f8e1f641ab816b0eda1eb43ec820900c6293c36a43e18fb21db4103873087bf1a0c2e28685150e035c1edc9fb182a068a07ec1bb01f904ae3e683530fd500d601a812a87831dd41ddc3530ed5078e27c81e2875317945c1439f873e1daa1d1c2190ea50e7e1aa87628737147c26d8a4714bd0e461aa878a86d70dac3da87ab06a61eb21b5c0350fb20d5c3e3436780de2c8217bc77304361c02178c9ff08290aee21d866285472d5c3ed42978a821d5c4c4428784520962122c3910179088e50b820d1435085e02080bc83e7013c5a9415980f605620f0c5210cf505e621b81788387131c40641b3888a11aa036c07500d906ae0878c78833b1104143400180f200020cdc46107c105660238a7c82ab13d45cf414d8fb61e741ba87c68267269449181c3133903b622a84ab054d03a61b38beb0f4d031631583c8815b2d2455781e080871b2c36a83510da500fe21784350dad0066076801908ee00fc33e8182807f00fc0468271026603b400c86731592153433e84e7156e099c01f852704da09d41d7870d083a306c21188bd015a023c0a68043075e0bdc1788513097203a40f581a5018a0552099c27104ea03b400c86730e1a00fc20e8c1b018e05a4031813282072c6c564403f84e200fa074c3af020500fe00c80ed0ce603a401f4135808a) (q (ReplayFast.packedGroup 6 0x1c02d8197019a0f82099c07f0ff60aa2034c041012204d2033c06112a201d402080bb0b3e15e42ce859300ce01fc0e088f100a62dd40348197037e07dc09941c1811a04d6136888d1352009c5b0407f80c2070203cc06112a201045dd406180c2027c4dc406b861a0902030c079013622d403089b5026a01fc4db8099124601ac120406180c201fe043809b116a026449188f100a6103c03f89b4838300444a8414986a61cba03fc8f104e209ac13289b7135230644d6807f04520ac41838255160e17da030c271136d00ee01d8061136e020c063895080c300ec030892310a2031c4a8808100f6267447881490076031c4a88081133a0184491807b11e22144038819f839e07640fa860882930cfc18d80b7862a06c201dc06112460e140638951015626e405388b50082085c2ce859f0afe162405489a5016e01c42a6803b017315ac3e883710f8900ee01d8b71006e056c4468007131a023404881d511e226842cc899c816f018449180a9134a031c4a880b9136e02ac4dc8385014e22d410b859d0c4a15fc0208305016e01bc4d682b1007608741bc40b98666018449180b9026302ac1d640b980c202644914061818e018203cc08711e101b65848b7c80c32a7c030826b13510186030895100ea0e141ce89b705ce01b445a8041103901b60578061875a09c41d7405580ea06142ce8593008202344788b2f0c9602141868298805b031c1d64011936e0e540418011011a23c41748055116a01045b38b31005a248c00389b5015607cc4dc4055815e029c4dc8923061201e2016c9b70022023447882e9012226841ca80b916ce07044918197033e02ac4bd83ad029214cc1f04011936e0e54041888d008e02f42ce859f0afe15e40088055111a26dc0418395008e02f42cf85790b3a164c05580af0162248c45a89a5005a009c4ce8b6100da26a41858298805b223400889b701060e5402380bd0b3e16242bc802d032e018405580af124622d4537802711e200ac04781af0261018600889b701060e5402380bd0b3e15e42ce857f00ab26e402a88b5004e2dc45b082b1053226a202ac5a10c2a029c4918601072100464db8083072a011c05e859f0af226d45be8585116a02bc0538010805b07ac4db8083072a223402380bd0b3e16242bc80b9109e0c5c101808f11e20ba45cb8061005a2d9c0038055050a0a44144828f124600ac31980ab014e26e41d688b502b21eb41598715059a13cc5528780862f22344d0809700ca280c1f08af7075a04b4057831700550e4613289ac855309c44da41858716085a097c1850e7204bc39583570e5d077e0ef8c60825f1cbc09782db0e5a0aa439d837309ba1ca413f8c2f07031a0430f8b46825f04bc39d82a98ab20dfc39780c7156e284c5f783af0e6a0ccc39682b70c061ca2097c34709960bec11a872f030a1ce428e83810e6e10c422c82a90d0a1a0454385690e5209fc1ac8727049a1ccc25d8a9517a20f34101811901aa04bc31786c285532f7439686510e46137c15443818e5e061439c82c906b21c9a154cc2f0e5106162af8391068e0e0439d851f0ac21cdc60386c3086a031c5018a2114961c1c1d6820308421ccc393836306fa1c941d9872d0e5204742f18ae10e6a085410d82190dca1c8c0c282a88723131c395872f0abe19a41aa8726870315545094367818e1aca19bc4e70ab50b26063856305922a7a19ac3570d9d0c461a28c2885bf0ba419b421186f60eb20efc343003104ae1be82df10220e041b1812b06221e743eb87d303be15943ec83570f5a0d04265800513c62a0c1f083f3083d077e1d9827f098e084436a8bf503be1a143988367146d084660382110f5a0be41c841df8986062c21783b30d5e1ab408e83e7040a03045fa80d7066a28dc52f874d0b8e068410a87d500de077a188c37d0f8d04ae3e38311181604aa1b3c21506ce2c32095c7d7000a04aa188c7d7077e1cc41888c07099e0e443d6431190220f842b28311161a10943ec8b85097e10c452987d48623062c1d484c91866104434286830d0218c40fc88130e3e122c40f89e308a60fcc188448b85a61314559839b09be20c45c287608867093454143bf8e6220440c5879d0daa09fc08e8205086a0cd41df834105b613245418b390b021d321dfc7ad07b20b4c2628b330fa90cd637e842505e2193c2f2849886232004419843317650b7e1be83810fb507fe1a182de807f1e1c01f8743184a1e4422c81ff0f0a301c36583110f1a06543b1820301810c466128791000a1c9c60386cb0d3a1a7c26e83110f160db452883e70ec50c466128791000a1c9c60386cb0abe0d1c3b182190bbd07fe3a184c705a207fc3c58c4f09462aec101878d0d96122c3b141ff85a21d0c612879109ba147c1b68a510d0607fc3c683b3098229d40c6876283ff147c26e82d106da30943c88a510d061834507825103fe302c39341ff8e86131463584e30f1a2ab43c7403f8f0e00fc6128790807f1d8c27684c7007e1e1460380050d961c9c102818b03fe1e2c2af8347094630b4288878d03d60efa0ffc0050e4e062c60386cb040a047426e836d14a2079634085dd03fd00fe3b184ed09ba147c16881e504361bcc01f878b06da294419a86830c1a283c12882610f0615f43c7403f898e313c2af84a31576080c107878d007e1b2c39383b30982) (ReplayFast.packedGroup 6 0x20f2005c099001602ac42f400b80160e2c421400b8016007c41e8071003a0c14028401f814e20ec00f8857015221744218023007217b42cf8216803b210c00e804f04ca216a00ec00b00e20c7c1928305015221744218023106e0ee41d9801d032e13340d4848f108a0694429810f0b4a030a054c00b00e20c1418c805190b2007c42b83b5050e17a44218023014e206c41d401f803e2124135885b00a2008c1368099014e02a405588431076215442f838d02ae29cc1e940a384ce216200fc26b003d028601182de803f007c13680a1060a210c42d885d0732013c2c240a1801601c200fc01f00b709b442e401f803e214c42d83b704de098c430885901ca18f42fa8b770146217a00fc26f04c6218413688590176217442d800b07720edc1da83b3009e0e6400f883d00e20c1400e8259032e06bc2fb88450b52044406d401f90ba216c1cc804f003e008c1db83b50026028441c805b10760ab412b858d0bea11dc2b38111171a211202dc85d10b60e6402780b300b6217a050c85d10b60e6407f82ad02b102161318858803b019417187f48017002c423801d10ae021408580e6810b06fc1dc83b50016211c07883b30b66190400e885704de0fec430401d810a074442a800b108e007442e81bf07720edc1da83b3027a20f40508105021621144308b1705c608f42f885eb0b6217d4079815b107609a442c8259060e02cc42f413d803a217404281d110aa002c42381bf07720ed401c85f10b6203cc0ad80ff814e20ea073c26f10c1021642981bf07720ed40058847021203c42d9864101ca218404280a1837e0ee41da800b108e03c42d785ed003a21741db83b3004b0b9c11e400b803a217441b83b7076a0ecc0ea81db03ba214c01282e300160bcc42b823d0be217ac2f686270bea167c072886104d2216412c830710be028c059884310760104298400b804a075442981dd03b606fc41e8add0016174431f80a110ae039443080e703562112072c3b50766045c1fd40a1803a305c012400b907a0b8c4298837076616242d4800b108a032c50d84d5008b0cbc350402583aa214c0df8023076a0ecc0128861022e0fec32085d903e100e61db83b305d608f2012c039004a09a442c403984e6216c02780450636210a012c03903aa214c012808584de215a012c01d10ba007c0df8023076e0ecc00b8b59004a17542f3823d05d607bc41e819700c900e60ea885303ba076c41b8085021e044c4228849019609bc07f8857014200e407283cf080a05fc0af860f050610aa050c01d10ba008c1db830504e608e442d4039846604f200ec01d0072211c0ea81ec80730074084810b10a6143c430401d807220f400981bf00460ee41da80a1108e007407885ad0132210c053883b0082159a0cfc04f0489028605080bb8132210a050c1d510a606fc0e78338810b20dc0848117021e211c430884503b607740424039837e20dc1dc83b7076a0ecc18b80bb108600e403281d901260b8c17a88471072215c078828f0b5e17b411f4039862e067c42981bf00460ee41da81970072211c2e780f080730c5c05d88430146217c41b81dd0846018c049831505c220e40508231045a20ec42c803910ad0c5e0cf81ed90a6045c13a8860817706fc41b83b9076e0ed41d980bb00ca0b8c17a885703b2211c07885af0bda08f20ecc1db03ba182205dc19f10a606fc011819703da174c2d080bb039f013c184419f906e067a011c83707720ed4011836f108601ec041808100ea20f442e885310820de40df81cf03aa0764304884716020c5a1bcc36f108601d4420807b107a0204429808310ba20dc1db83b5076601c40308b4d060a0b8c17a88590fee215a1b7c099108201cc196c08710790c6e050883a862f0ee41d98197035e036c422430984e2216a17fc0050e4d098622c845b0f4d097e1268b72814b1544052858707d50616130818504be2f3a159c4eb188d0aae1a183aa8007013c155800282fb00c43448a1b02fa04945ea42a98a4209fc2b6428d88860a645c9828c85331edc1a787da851b1fbc144c3570f6d09f608f8a3e830311dc0c080110ade1b3a12ac42f0766148413e8b9d17f1093e15e84db06de2c72120c2ff049e0bf210ec35106aa1eb20f9c2d506e60e6a093c127174d071601f87948383035450d8c7108c506160378ae882e3119c5924155840a0bc209aca3d08dd04ce2178bfc81ef131c55d40c588b6120205bc55302e102c6002876681230fd4062408587a21a8203fc739025e0d4c1f0407985b60cb203bc1cf065501ae1a0801880d313e407d847301ee0552030c071171602da02ac4a508d500ee0d78b4880430074513401180c22544008802100c2254413881c480430aa4030895100aa248c03a804f007623c401085970c95008602a8923004201ac4dc4021804202bc45a403b856e00ec046888d051a01dc3c540678af22eda02dc3070b09015601080a71169008603089510082008405480b1124626e402a808f012223c4446838b165e056404282b1053101560308951004202a449180b1137201540308951004202c44dc80a9124601d40c2859f0af201fc02081c1012d008603f806112a201040338923015626e402d838b0042167c2bc81c080b701844a8807f00ce248c05589b911e201e42cf857900d226842c4859d0afe01ec01d838b0266))))) (q (q (q (ReplayFast.packedGroup 6 0x110c2af8065007d028e05180a70946157c14680a90e561a8c35287af0ece03dc61286cf0f660f9c5a28bdd03021d1c0ff87a881530d54053c7d10abe134c097876b0f3603dc251855f0f921b4c35486ab00ca0f9c4f787b88147157c26940a1893a18741a6409b8fba13dc3cf408d86ea01c2044c11d04fe147c30c8b370bca1a0457d4085867e0062041c7cd01030014397407b841a115401882c5024e0a9203bc45d08b61b9a03ac477030501ce047804280e307843428a5e80db2ad401884aa80cb0d0c1b34061899613fc276842d0a2d016e24184850855014e024817a80a303843d7404f83262f4a026c4b700ed01160d781f68083111c1368275053d00f6063803d068e158c16583b0807b010401e8c250f69010601e82c90c6900f616482e3184a022a01dc66d04e619fa01cc43b078100de329847e8067084c57b8000805711941298644804f0e4c57f40258ee60e8c3f640078062001a011c3c30381007e2918502802f2f240be40118062069a004c4af0625001e22a8a3d15622ad2001c4ad09660caa000c0070022162c01e800713a6000c495830b0012000c4958001160a23f2008c0031256000447e805300e6002402e85910c36001c19e89d28013001c4e980010081001e0038271139a000c495800111fa014c03980090136022445b806d112100260038271139a000c495800111fa059c4af4007800223f413680608003021c00089d312be002400b800113a60bd44e1895f00220b8c001892b00ea02f42cf85ed04ce271440280508003257c008801705c6007c4e18395000e000c49580230001001e00f89c3000e00e401281150222042c4d089851322051401d401f92be004400b8003125601d411a801f1342009c01589bf006609a413989c5139a0c2c114823880672764088810b130a26440d781528057001c00b810f021226144c8814500c62d2200fc95f009a009c089801f137d009e4af8395000624ac1d2895e803f005c4328115021a041c4ec898513220f4400f80cb0bfa0112003c95f1122011c00b82e3000e0d8c001892b00ea00ac4e98395017a167c0578579116e2df4013402b802e001c17a89c311220a3c4af8047000624ac03a80af074222da013c0031256257c03a8863001622dc2268027017a16742cf857f0af200dc5bd802b04f611a4148811b0aee289415a830b0fe9008e1858022802f005c4e9800712be00cc1ca808d019a22440238003125601d405e80af0b3e05a402d88b68067257c0088385002e274c0038003125601d405788b7017a167c2d085790c2a02344488b7b051e270c13186011389005e001892b12be01d400d8271139a013c01984a9095e09b41338275138627144ec8513002e08a41458b17130a044452e83c48067219401989bf0a0206c2019c271139a00cc001892b12be01d400d826d04ea270c4ec8017022e2dfa019c95f00130e5c028400792be275c1c58009000e275c001892b061a14d2003c0031256257c03a8011017a167c2bc859d0b2600245a88007011a22445b080328013000c29689d312be023444880470b09000e05580990006002408180430012026409840138ad61e9a004c08500120d2c1a487ac801302644af80ab13ae0e2c17180030132257c00489d304ce09c413a89c5139a013c009807080c30bb44e140138132257c190806511fa01ec05e85a113b20c8403288fd0026200c01089bf03aa2642008c04f00222732004c33305c6000c004804185d223f2004c07115b60192001c8650012000c4e28325063e018402082e3179a019426681b10a29010603089c30102273405589d70132257c00489d3071e020c0278041060a0a2c1604081800600f2030c023000702644af800913a6020c05589d7071e0c14020833b0c2217d45bc89c3000609ac4e64003860a010400489d30132257c04180ab13ae0e3c19d86110bea096c5bc89c30c2e17ec027800305860fe40124009868202644af80ab13ae01841c5800880c301bc03040098132257c04089cd00220022040c30506322714020809912be02ac4eb819f0b3a17d45bc803280130c644e2830500de0024030c09912be2194040807b137e018447e4009808202644af80bd0b46029c00488b6808302ac4eb80a7116e0abc15889cd007b09944e2401190ca013402380411342224445b8011007a0a5414d8162810b02644af80ab0716275a02dc2850bdd014613889cc806709b44e14011807a00cc028801104d6270c13989d9091a04541328271059a27144e98385018e257c026808316bd0146019812d1172261401e827302a205944ec826b04ca26444e189c5019203642d380ee807326fc08b802584de2762011c2631389007e0eb83e8803b002c047826b107d002e00e885704d6007442b805b10b6008c421832d003a215c0058841003e002c420864b0b36186c1c980a08047216c1cc804f003a215c0058841004602f42ce85f5010a0edc1da830b04b1007e1858084803b007c42e83b3076e0074012401f876e0ecc00e823b05160c2200ec00b1082007442e85eb0bea09c442d801f1076099c42c81d3015e217a00fc01d10ba17ac2fa80a3076e0ed41568256803b007442185ed0c26008c1738c58803b007400f885d05d60cb200fc27110b617ac2fa800b1082099c42c81d3013e217a00ec5e70b22002c42080871626) (ReplayFast.packedGroup 6 0x1e4029874e812b03dc03280950b2a1b5204ac06501d2309403e801b031603dc0cb811d040a025405384c505a602ac3e9879d0fae09fc21a8b3301121f541ec8424815703dc03280e9069e029e08e87af0f661e5c21a807107521ec41ec86f6812b081408e818b076610ec04a80a7148a036c05e83a901560d3c3d987b10d4a1a8c3a386f707ce061461187a8815701943ea874d0f3a1f5c37e827f0cb606143dd40a780ca04dc3c5409586aa039c3cb407d984a03dc36f801b0fda01f43f183b3086a08140c587a704c209fc279407d851a01943ed800d00a60a3403287ed0fb61f1435e83510f2a19ac33687a70fd20fcc15e809480a706542638065068a0b6c5418c53049a0b341c3401b8eee01943b6801b0ed61dbc1a8876300a601761a7876680a7309433580e50ee1006e3b5800d00ca03a4032876d098e03dc0cb801b0406172c181401b80a60d3c3b38c250ee601a43b884c30a3e131c02e87410312137c00d405d80ba1a14611876900f301bc3bc405d81ae2a1c2dc8acf02720fcc58a86f080a703dc364400d81ee0034364800d00a630943b9405381560334006805d00ca03641b1876f0ed6147c263845900d21dc402986f1023605dc12a876305f2080c631827f0ec901763b583630ede03643a0834f0606137c0c484c30a3e131c52282f90aba1d9c10187730037029c521400d819a02ac1b184c700ca062c00d82f904060ea400680bd00ba01f403c86ff0e9e014c3ee4079898e006c17c805d00ca0e0c1a284eb01560334006807d06c6080c52280bd023a062c1d4855d01b2147c1d984c3087601e407880530ea61d1422c834f04fe02ec3a340f18876130c1d9851f0dea11941a7827f0dee02ee05d857080f31d44037834f00f21ec2077c6f90d261c0434a80bf87ce2f7204dc6970ea61a643ae874880fb0d8c522811d0aba0f7452f82930d0a18ec61883e70fbe10d4038879e80bb0d8c05584c700360be4101800d023a062c02e81e514bd01761b180ab098e006c17c8203001a02f40c583a900ca1f2c3a580530df5003607b86d301ee006c522855d0db6033436b842f0156036400683f5049e1b32006c0ab00ca03dc00d8a450aba1b6c22c80cd0dae062c26382f904060d8c1d486bf0d161a3406c851f0db2008434286830d0218142ee80530d8a137c2ed8c6b0832048c09082d705b20b5400686cd0bee0af412c82b480a706141c1401b8156033406c836301ee006c36b86cb00a6309436d405388720ecc07b82bf00a61b6452f8a350265014e22c851f01ee13a4010868500a6047c35f8473017e1b32029c0f70c8609ec3664021984629940b886d10d8a061435f401b831602ac0668363023a081400d878d184a1f7c22c814707521d3c37f80210fba06143cf809b18821ef2010c51f076a297c3428ba90f3d006e102811d031602ac1b184c30876035c02e83dd09b60a4c0aa8069167618b42da85c3159e04ec5518bbf15a2068c1fb805300fa16fc07f85730042086400d81c880d3136c34d8a9914a1017621d83b3040a0474055851f00ae07143c7869f0d3a06cc1f387890f061e444fb80890552119463182150ca61384034853e80af035c26183b3040a04740c5851f01de116423380f3043214e407885c70c9a2b440d1805700fa03fc2db85f3159e08dc08b805d0b1e07c207fc0d708762a8c5df858281e3035c21d8a870b7203c456740f381ae10ec102811d17b218642f085b901e32a8c5df811502f617041fe40ef840a04740c5877d01ae0ecc28f862d033a27ea073c43b0766081408e818b08ca09ec5aa40d986c603dc03286af0d5a1b543e9876d07ce03643ea81b302561f5c61087ba81b3019407b86d50d5e1ab463440cd80ca03343b6819701ee039c06c80cd0ee2309406680ab01cb1d943b580f70d921dcc07284350ec6093c1a783f30cda1d9a073c0650705039603283510ed903360328383019a03dc03280e50daa039c1a0859481cf019407b86d5098e0d442d584330d95036627584c70a4a0ffc06c8a2f155e0c72072c0cd031602ac07b8197040a0394073836300ca0ea407787d5069e1ec2077c1b307b204ac1a786f681cf13ac1b184c701ee0d0405e807909d60c8c03780d90ea1039610284eb06c6131c1da845f01ca0d045418079049a01bc05e8a5f0e8a2f7c3a140e5823a062c22583631836036e26d83b50aba297c3418ab30f661e5c21a8070819b0334124878881b30ffc1f78b49145d033607b86d30156062c10283630191032e6118a5f0f7d032608e80bd07521d2c37d8b5d0f960ed452f8685167e1e6a055c7d10156019406487db098e0d443ca824d04be2a0c1c140c98fa2019414c40ab81560a343e840ab80ca1f8c05582db070502ae07b86df184a1fb43bb87d1040a04740c585230876130c1d984c701521e9c13080aa81870e7c36b40bd84322e3c4ff862881770b6c05440b3876a117c2dd40ab84fe15c2027c4d10342068c0f5805918ca0c0402781c5147a114415340a981ae17cc2e283da814f0ecc341866107bd028e0f4876a80cb157c03284e7183610741bf8548812b09fc0cd408988ca0222032c4a30abe131c5c98065068e280c12080950762028c13981ad0a89028e0328b930abe0d1c25184c7048202541d882730a3102562af8095140500de22d82a9006d01965c980a70146)) (q (ReplayFast.packedGroup 6 0x188c09d837d011e046c00e80c70555007609e823518f6016400e413d867e132c541411b841604ba00ec11b08d2023c21f87cd04fe147451f801d0cca19dc1ac8883026504ee3e6808f06a61f5a09cc4f9141104de1a38c6082671cf4124873e82631ecc093c7cd06ae023a091c37710522062090c43f00b2281406a84bf031612e207ac37d01e9045e13782fa81eb063c03784f901ea2da41984113825e0d4c39840e581ca0292043c2090db501ce0438072821b0474086402d8ab20dec19f802c82230014019410f88ca0ae200dc01b18f501fe03f872e80530ecc014401f876612ec00f410d843230f42ed41078ab20d0c083410b84d61182084c1f90d02081c24f8a63140102a61b4836d0151041e0638210820b0d4c1ae87aa820728f415340ff868e132c1be871d150501b622d8a870c620f2423d847d01aa0adc0ba806c81fb00c416282a08123115c04840f7869e01a2006c00d056503ce0068be280ff003403f40f1801a0daa077c00d0b91039e006814c81cb003453d40dd801a29e206dc00d15ed00d6006803481b3003407e40d7801a05aa045c00d011503360068198819700345f840c9801a1b02061c00d10690306006851a817f003453640bd801a159205dc00d0fc102de00686dc816700343c940af801a1aea056c00d0ea902ae00687028153003441140a7801a1f9a052c00d0ee9026e00687a4812b00343f7408f801a1faa044c00d0425020e006873880e300343da400783ea001c1068adc800f018c006807101ba001c0b4407d83ea13b42668c4c80e307d410681b480d300343ec4065801a1f3a02ec18b0a3a1a0c3408a750ad2103202bc00d0835014e27684091535013e00684d70fdd00ce0068032807f02bc628402b801a1f0a013c169001b009c015803f001a013c39581e70f65013e61280570bfe1f0201fc0270056013c032803f176a00143d5821d0f0900fe006872d0e5600fc63d83510e4e023c5c8404f804e01943d68005009d009e0138bb5009e0d3c01fc00d0e5d009e01f802706b61e2201fc03f00ca0b8c10e403f80ca0d3c3c5403b883207f2015c06500561f1c0278bb50f16083c29787d7000a0872015c00d005600ec397834f0e5500ee0158bb5060a134c2a88441038900ae006802b0106303c397402b807e014c015803b0aa21c1a029c0051826303c2a887ec807f0c1429b803f176a02ca01fc00d0e4a0034394803f01ee1b0c08e821904361c8c372800d01ee1b0c1b28053086a309402b4053801a1ca40388052807f119413f800d01ee1b0c26e852109a20c141878be506a21cd43428681007e177417c82030cd61c9439984a1023a30d202bc00d0e6d014e5ae8734809f01940068730807715440068065184a134c16680a50e6d00ae006873a80530b44260801e804314ac3e8401b89f62a82006c00d003600a400684e70aa2131c0108c45042a006c05b866901ee019416680a50db60aec3b94021801a006c0148021098e154433484e701ee01946128c45059a085405282bb0db500a626385510cd20194612802917d10086010876a80530b34052402180ba006e03280f70daa00342a884e7098e30945258c450fae161c3e982150bbe1db2006c0210fa2008407b86d3001a006c0108027040a00a40158c25031603dc0cb86ab0d521ee435e87cd09ba051c6118afd0e960f9c37d84ed0f92087c064803f140a09340e180ac8057309403c87cd028e1d2a014c02100521eac262801b001a01940748205004e30943e681470e9601bc21a84eb0316131c1d486fb030a1f2c3cd8069049e0e6c3e483f3059e292c188850d065500a601087b909ba006c010802706da05540cb8c25005600ec5f6802880770b443d5402b81ee0ecc1da86fb0f920f643e5402980360084013836d09ba062c29187ab0a761314523402780ca1f1a010c01b001a03dc032807d012a309401086d50fae081422c80270faa00a43dd807901821d32014c06501ee1b5461287d7086a04741b980710f39009e03280f70daa30943eb86ad0d5e065c01387bb09ba0dcc0aa86fd08e61bb405f87d2804f019407b86d5184a1f5c21a820500f22c34044879c80430254612807d0036003407b8369004e1b6c22c80290db2008434286830c0a00ac5448251167a1b32015c0f70da202ac26e82d5018500a603e80f7012a309401386db06d2006c00684db14be1a14341863b00521b4416a8351073e1b2c36b866d02de1b32014cc2501ee2a2412880530c920fd436b402780fa0da404a8c2500360034102803b00521f9404d8c250f821e8c13f8027005500a601d801b040a047403e8369012a30940c58523001a03dc0cb83dd014e1f0426e82d505e21c0423986ed0fbe0ecc26180d700ae254c16e8b4f0c1616dc11a87530b8604ec10f8029009d029e612809b80f202f43a9403b8036081408e809500fa062c291800d098e10d422c81470076026c16d8079014e1d141d984c304fe02a42b8409b8156026a059c3510389026e0c58369040a0ea40a38c250166026c5ae80ee81671d3c5ae86fe81570d44335803e807700ec00d820500fa051c21a8369012a003414986b50ea201e4065868507ce18c43ee83510f1e1e84600866c807701f400d8369040a051c22c8435023a025400683b500d201c452f868501662fd413c80a7007e00ec3cf40a7984a) (ReplayFast.packedGroup 6 0xdc07280bf030a07fc07480a700d2297c342834f005e01c201bc065005a025422c803700d2031c05882b706fa0d0c275809b04fe0dd451b86850d02181430f82b504a20c9c167834c806f0194016809506d230cc3428035005f03441a0802d012a18c45958015005e03d2016c02d00e201940ef80f6805b01ac29b80b3006e00bc05d809d019a001404184c309962a0c11a83c70be6195c01680d300d100de032806b000a14dc059802b01fa037c06680bb0766020c630806905aa0294291809b08b609fc1b880ed057a066c053847100ea286c02a8175006e11fc08f86570156152c5ae80ac81fb01ac032809b06e203f4630806881fb001406d80890016029405b811d086a020c03285370166026c07682bd04fe0aa40cd862d014e2b3c33580ba81eb033406940d1813a0fcc26589e3017a00340028c1f03ed02761f980050a4e027433680bb07ea029c26583410c8e11c45628c29039a0342076c3f3000a0c140768095003202cc33680bb07ea029c26584e709e22ebc28b8263143609940fb83a705f6057419740ed813618dc03240d397fe026a067c3570f2d02e607f808f0f8e01943e880b90ed601dc397818b021604c43e580cf01d2297a067c065097e1a0c34085c50ad2220c1ae835f152a1b4c3d5801502e61f2205cc7c700ca1dac06781370c561b4c05c86810ad22bc454a87ab02661f2205cc7d1017214ac5f9879a81731f4409881f50f96078c05c40cf83761f1a05cc6bd14bd02be098808f03d60a4c06780c9015e029c0328683076a136c05c818b07ce2acc05d80710496049a067c1310172220c33789f50cea1714105812d0316312456880d5028e1f743e98b2718a9032603480a7164e019205cc76b014a0d4c3b640b38166025205ac35100c902ce0328015008e0d440344047808e027608380d680730d3c038401581ae005404b8794802b035c04e80c7002a1e1c037837d055609941944015802a02d43c2401581ae137401c876301661e243798373082a1a042ee8adf025e202400a86ca816b02cc1ab878880731e243c1809d01ae1d8c05981ff0f0e137416a835713de1e1401e803905fd02763a187630166027435c8726813f12fc103851f1106047421f867709362d0a04ec08b007a035a045c0050115025e0ef8150812302d409d407f8a4e11d42374077840e01fa03ac4ef07d9014607380510d9d004e05c8012808b022406d89c0807f02f401940018062132c01f8045000208d41508273058a02f453540018002080c07a807507e605e40414075808a00fc1a484cb012e1442022c04500ea0004022806b0a4e050c01f84cb006211d403b851703ee2e6409a407784e607ea022c045007e000410180f501be00c422a8055044601dc17782a680ef035411a809c80ab00c402a40458062011402ac0ed089e052a022c03f000203d406f803108aa04b406a8223027e0154022809f01a60a9c1508279056e033c07e80bd00ee08840b6407780ee040c06486e901221baa081c2030e4a09f406540cf899629aa04fc2350002035410180f5013b129c04140458062015401f84cb008a01ac025c1f70a2d011601f803100aa01140258417012f04bc05e405584de09cc15040458996011413a8116808b132c0258bd7008a145a025c4cb068e02f454e403f8692004612380548003004409780bd0001004600880310096027404f854e802301ac12184e70a4e037c0188455012e0044533814f1436033c17980d300ea00fc5e240f581be1cca000c07f0001037e0188455140a093406f810281630df4155405780ae1d9c3db86cf02821d1a02bc0b101ea1eac02b87670f6e1b3c3d4845906e613745488c670d0a124c61d8bf4816302c421880050dee015c21e87b682b31dac0abc3570ecd055627680eb0c0e0f941f981d508f2104a085c7d10ed61ae43a5400982160022020c0410011014e029800882a71184004405b80b60022012c025001100f601e8008801b11dc0064017802e0022095c4770255054619b8008829b0e24004414787ae00220a2c46d001104f6224800882771a24004413797920022099cb23001104c650f8008824f0f5400441239526002208dc403001102f623b80bc821b100400440ff8aae0022047c5630011021e243800880fb120c0044067888e002202ec409001101662448008809b0b1c004404780323182020c34100f900e625f805c805f1354219402584e2010200ec4b1009900263d181270f6604ec0128c0900120dfc00e87ec80131f340478ad90276002406380250db630241c2802f0f9a0dc43e0402f80620a144ba8899008e019c0174025827600e400e87cd06ea156402c8c3714be0bdc3f281850049016600e837d0f9a11941ba827f024e1a1430280c705560adc15a825115121eca00ec7cd08ca0dd413f87c10f9a0e0454840098276002400e80398ab21fb200ec009003a04ec3808c030fd9002604380590012023c3e6837508ca0d6401c84dd0f8100e6047843f168600e425f8132801300743e6837508ca0164043808f087e09fc09d81270a3a1ecc3e08701068e136408d8773023a04342b88753043e00242a04087825a023c043877280b304ec07f8130803b04c400e87c10276007402c87cd026e048c047843f04fe1374203811b8f9a023c1d987df04922b6202cc1370fd9007609387b30276))) (q (q (ReplayFast.packedGroup 6 0x14340058017048e09dc541822e80430d8c03c8020805f028c012400b899613d2002c00b000900b600580368053002c085402780160392012c00b0fa1008e00580728043002c35e401f8016037200ec00b0085006e00583828033002c04a401781f2048a008c01101e1004e00580128023035c00084cb002e00440a6401781ae00040124013844e0a5c02240078016001c000876d00261f1c3ed80170daa006c10f813102761f543ce80eb13f22b9434080190f75006e00580170daa001c000876d0fb601a43a686b90e6204dc06b401780161db400987db00d22f6c2eb401380161f1c3ed8069000e00043b682a302621f5400986d5087e0474046879c8027000410a87c700d2001c0598249002d001e00580070eda10943e380130e9a002c3ed80190d0230dc3ce401980d200040fc873100821ffa009c00b0fb61f1c03486b906ae1cc42ff87ac800f1db4009800b084a01a43dd87c70dfa137416a837308ce150c34186810bba0d6456f80150e62006407780e1000e1f4c00f874c803317740348a8f09421d3400386d50076017a009c00b0fb5003602681fa8017000407f800b001a01340a2400d80020172005c00102a203fc273805d1536009a002c7d106a60252001c03d000300640058001005e00b421887d108b2000c05e879b000a14ac3a5810b0bae137c5a2818d0e5e020436986850d0613343d580e1175a173425e87c900da00a41f983f50f721f2c00681c717410016000802d005e11643cd843100261cbc00281e90bae01ec3694005800a087c0ff868515f21ee431d80eb01f628a43e5401395c62c7c37d866f13ea1e6c002c9ef03fe1ee2001c01900021f4422c800b005e00b400180050bae1b4c00986850d061a0454381f90e5e0204070820d0f561f241ae801b0f8e1d2c1a180290f71006e19083f317362b5a009c0010fa230cc51984dd0f720d0c0744005803200043e88459001600b42188215004207a4002801314be30843e581850f71004e34286810c7615a458f872f16422be4190806f01d603ec1f987b907c61f2a002c01303fe03a2001c01900021f4422c800b005a10c4001802103d22b6c397803303162c7c09286770cea19bc066863113ea1eac5e187cb076a136c52f8bb10a0a0d8c3dc82cf0271000e001800100321f44005802d0a3a21a443389db000a1eac25e801b0e96137c5a2818d05c9006e0168001001600643e8800310d200143d584bd08b210c456d80770e5e10f4516849703f21bec26d81190caa29843e540058002008c3dc84eb005a02046158647003604241b1801c8007000400c87d1001600b410a80230f7213ac01f87ab000a020461584cb05b6042408581bd03960d8c001403f8002002c00c87d1042a008c3dc82e306ce03c2011c00108b200b42eb86d3005e137451986830d0207e4397808101c22b6c3d587c900521d2a00cc02d0862002c000804f01022c7c33b879b00322e8c36940198c622a1c0168001010212fc01780050862037c3e4806d07e60fd454b87cb0f8e008c062817500a9002e3b580018002015c3b6800b0eee00fc016800102ad002e000800b0ed218dc3b2400b80ae00043b680c7001600b422c837d01620adc3b2827f02b22a2403c825102c21d02005cc39000300b41a9804700d60144025802d0862116c13f8001025a02240058bf50cee2c7c04e400180ea01440258047005e00b400080970daa037c3e980190a0e1bf200cc047012e00bc06f87d3076600b4218822500fe1eec14082d500321d3427285048033089400c84750a4e04a45e58bcf065e0182000c02f00021b0a03ac04f008d01ae04b879c80af0d4c0164051808e0014027c09701e1012e016804700ee00140258353012e1eb2025c3570059011e016804f008e01dc00280ce808f00b4023812d009612f4028404b809e00b40258431087a1bd41a9879d08160fc43a2866f13ea2f740ff8798809f00b4025826104fe0dd4027805680a300b425d84bf02260014028405780ae12542488a3b0699015e1f88c67014219ba027c02d0096013c218835704fe011c096802f00ee14a40028051076601b433883f307ea1bdc22287b104ba1ea2027c37504fe18843428c2f093a0d32025c02d009603cc0028288809700b4144802f005a0d4c3ed87a7008e10c4002800101be132c1a384bf084e1f8c33b83b300da19c41f983f50e0a1fa42748b150095011e017802d008e1e9c02786df08521f8c1ab87b7000a093439d834902420bf2023c02d008e082403b80050669011e0168357005a0d4c02380bd02221eb2023c02d04c2011c3cb80570d9e09fc1ba809f0e55011e0168353000a044c21386b90cde27d45ee80470da21b140958078808f00b45068426807f0214630402f81ae011c01780e7005a022c00a803f06b21b4a01fc005005a01d400a803f01ae04bc441866f13ea0d64035403f800a02fc04580d1183e00fa068c00500ea005401680d706b204bc3a5802109f902fe0458015005a0d64100408b80ea00bc0168431011602fc3d5872f0ed6042c57186fb024a03360168431163e19bc4fa86770c622b8c37d845917861f2c52f836300f2004a05fc02d01670d6400a409d825e1cc203ac0150fa20d64016406b8f72004c610402f802a0d84016c065005a0254017802b0c6e026a01bc18501c900be016809500ca) (ReplayFast.packedGroup 4 0x273c4ea8393139201644cf8115005e223c024802311f202642ba8926805f024c0804009800204f400485f8802700040088005001a00ac0448153005e035a006c001006600ac078801301ae00c400640138002006c00c8007002e02a400880f1099600140098c7500160362019c34901e100be000804c805703c400b8007016a00541a48063184d005e00381bb007603c401580170c5500ae00080f1002204cc01d8019000202e437d876b0b7a1f22012c001017200ba00cc019000e0d4c012400f8072001a002c001011e001c0028001011e001c285810d023614241f9802b006600f405d80a70192117c26d86850d022a1c0078035032e018c55c81b7037208d406580d508760f2a007c001021a046c05d80c30a1212d40c38191001e20ac0388ab9053a08ac00a805b087204642dd40338002023c00380b900ca1f243e586fb01c61d2c0c7865d00c60412015c001021a046c284808700fa0fcc01b8001011e00cc01e80c30176020c05380c9014a130c26d86850d061a040c5839f0c76197c0f982cf0c92181c038802b04a203ac544803f012202aa01fc0e30c7202b201ec001011e00ee1a980068067001c1a98032806f000405c80650f921cbc37d843715c61daa019c0bb016e020c29e80c8802f00c4000800c8017132c033804d00a6)) (q (ReplayFast.packedGroup 2 0x13ac07883410a8e15ec0058251002a043c04d401780260192007c01300ca004c0078011000a00240fb85468027004c00c8011000e005c01d8025005204240108104802f052400340138776001a006c001016e02bc0414009800200ac00c8007002e02a400880f105c60014019800d0036004c00e800901b6) (q (ReplayFast.packedGroup 1 0x140038215003e009c01680c9014e1a1431d80f109960b6c1a0854702aa04ec00640078002001c00c8017077a289400980c10012003c0378011000a) (ReplayFast.packedGroup 0 0x1802b0002002400c80110026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17525 : (runProg 6 (evenMask 217) (s17525,get4 s17525 0) p17525).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h77 h78 h79 h96 h100 h103 h110 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u67 := (R u100 (R u68 Z163 68) 100)
  have u66 := (R u100 (R u68 Z167 68) 100)
  have u72 := (R u100 (R u68 Z170 68) 100)
  have u76 := (R u100 (R u68 Z172 68) 100)
  have u84 := (R u100 (R u68 Z173 68) 100)
  have u13 := (R u77 Z599 77)
  have u73 := (R u79 (R u78 (R u77 Z626 77) 78) 79)
  have u69 := (R u79 (R u78 (R u77 Z627 77) 78) 79)
  have u93 := (R u79 (R u78 (R u77 Z628 77) 78) 79)
  have u109 := (R u79 (R u78 (R u77 Z629 77) 78) 79)
  have u14 := (R u78 Z652 78)
  have u15 := (R u79 Z705 79)
  have u36 := (R u100 Z1818 100)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s17525 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5691,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1473 u13 13),(R u124 Z2697 124),Z3682⟩,⟨⟨(R u4 Z563 4),Z6791,(R u4 Z563 4),(R u4 Z563 4)⟩,(R u117 Z1903 117),(R Z2883 u64 64),Z3882⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z7152,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R Z2187 u110 110),(R u124 Z3088 124),(R (R Z5243 u32 32) u96 96)⟩,⟨⟨(R (R Z1232 u72 72) u96 96),Z7525,(R (R Z1232 u72 72) u96 96),(R (R Z1232 u72 72) u96 96)⟩,(R u79 Z2446 79),Z3384,(R Z5566 u93 93)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z5792 u109 109),(R u4 Z152 4),(R u4 Z152 4)⟩,Z1597,(R u117 Z2741 117),Z3738⟩,⟨⟨(R u79 Z736 79),Z6899,(R u79 Z736 79),(R u79 Z736 79)⟩,(R Z1972 u110 110),(R u57 Z2927 57),(R (R (R Z4425 u32 32) u96 96) u103 103)⟩,⟨⟨(R u53 Z1041 53),Z7233,(R u53 Z1041 53),(R u53 Z1041 53)⟩,Z2232,(R u57 (R u53 Z3122 53) 57),Z5305⟩,⟨⟨Z1310,(R Z7651 u64 64),Z1310,Z1310⟩,Z2488,Z3471,(R (R (R Z5603 u32 32) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u4 Z339 4),Z6193,(R u4 Z339 4),(R u4 Z339 4)⟩,(R u100 Z1740 100),(R u53 Z2763 53),Z3799⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z7041,(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,(R Z2052 u36 36),(R u57 Z2954 57),Z5071⟩,⟨⟨Z1108,Z7417,Z1108,Z1108⟩,(R u124 Z2271 124),(R Z3235 u64 64),(R (R (R Z5418 u32 32) u93 93) u96 96)⟩,⟨⟨Z1346,Z7738,Z1346,Z1346⟩,(R u121 (R u117 Z2551 117) 121),Z3551,(R (R Z5621 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z466 u14 14),Z6561,(R Z466 u14 14),(R Z466 u14 14)⟩,(R (R Z1817 u67 67) u103 103),(R u53 Z2818 53),Z3837⟩,⟨⟨Z908,Z7101,Z908,Z908⟩,(R (R Z2131 u73 73) u109 109),(R u57 Z3013 57),Z5133⟩,⟨⟨Z1157,Z7459,Z1157,Z1157⟩,(R u46 Z2365 46),Z3304,Z5492⟩,⟨⟨Z1389,(R Z7822 u64 64),Z1389,Z1389⟩,Z2634,Z3594,(R (R Z5641 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5724 u103 103),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1509,(R u124 (R u100 Z2709 100) 124),Z3691⟩,⟨⟨(R u78 (R u77 Z680 77) 78),Z6824,(R u78 (R u77 Z680 77) 78),(R u78 (R u77 Z680 77) 78)⟩,(R u46 Z1933 46),Z2905,Z3886⟩,⟨⟨(R u4 Z978 4),(R Z7162 u64 64),(R u4 Z978 4),(R u4 Z978 4)⟩,Z2196,(R u124 Z3095 124),Z5251⟩,⟨⟨(R u57 Z1239 57),Z7567,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u46 Z2456 46),Z3413,(R (R (R Z5590 u32 32) u96 96) u109 109)⟩⟩,⟨⟨⟨Z228,Z5813,Z228,Z228⟩,(R u1 Z1663 1),(R u117 Z2751 117),Z3762⟩,⟨⟨(R u79 (R u77 Z743 77) 79),Z6944,(R u79 (R u77 Z743 77) 79),(R u79 (R u77 Z743 77) 79)⟩,(R Z1976 u110 110),(R u121 Z2933 121),(R (R (R Z4437 u32 32) u96 96) u109 109)⟩,⟨⟨(R u117 Z1062 117),Z7255,(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2237,(R u46 Z3177 46),(R (R (R Z5341 u32 32) u96 96) u103 103)⟩,⟨⟨Z1322,(R Z7666 u64 64),Z1322,Z1322⟩,Z2500,Z3489,(R (R Z5608 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z346 4),Z6453,(R u4 Z346 4),(R u4 Z346 4)⟩,(R u100 Z1750 100),(R u117 Z2783 117),Z3805⟩,⟨⟨(R u1 Z814 1),Z7051,(R u1 Z814 1),(R u1 Z814 1)⟩,Z2070,(R u124 (R u121 Z2974 121) 124),(R (R (R Z5102 u32 32) u93 93) u96 96)⟩,⟨⟨Z1121,Z7428,Z1121,Z1121⟩,(R u124 (R u100 Z2282 100) 124),Z3258,(R (R Z5434 u32 32) u96 96)⟩,⟨⟨Z1367,Z7756,Z1367,Z1367⟩,Z2582,Z3570,(R (R (R Z5626 u32 32) u96 96) u109 109)⟩⟩,⟨⟨⟨(R Z514 u15 15),(R Z6600 u64 64),(R Z514 u15 15),(R Z514 u15 15)⟩,(R u100 (R u68 Z1854 68) 100),(R u53 Z2822 53),Z3861⟩,⟨⟨(R (R Z916 u66 66) u84 84),Z7112,(R (R Z916 u66 66) u84 84),(R (R Z916 u66 66) u84 84)⟩,(R u46 Z2149 46),(R u124 (R u121 Z3027 121) 124),Z5202⟩,⟨⟨Z1165,Z7474,Z1165,Z1165⟩,Z2404,Z3331,(R (R (R Z5512 u32 32) u93 93) u96 96)⟩,⟨⟨Z1393,(R Z7836 u64 64),Z1393,Z1393⟩,Z2648,Z3620,(R (R Z5646 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5734 u103 103),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,(R u78 Z1546 78),(R u53 Z2726 53),Z3725⟩,⟨⟨(R u78 (R u77 Z686 77) 78),(R Z6847 u64 64),(R u78 (R u77 Z686 77) 78),(R u78 (R u77 Z686 77) 78)⟩,(R u46 Z1944 46),(R u57 Z2914 57),(R Z4157 u109 109)⟩,⟨⟨(R u4 Z986 4),Z7190,(R u4 Z986 4),(R u4 Z986 4)⟩,Z2212,(R u124 Z3099 124),(R Z5263 u103 103)⟩,⟨⟨(R u121 Z1270 121),(R Z7596 u64 64),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2463,Z3420,(R (R Z5594 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u78 Z274 78),Z5845,(R u78 Z274 78),(R u78 Z274 78)⟩,(R u65 Z1700 65),(R u53 Z2755 53),Z3778⟩,⟨⟨(R u79 (R u77 Z747 77) 79),Z6976,(R u79 (R u77 Z747 77) 79),(R u79 (R u77 Z747 77) 79)⟩,Z1995,(R u121 Z2938 121),(R (R Z4445 u32 32) u96 96)⟩,⟨⟨Z1087,Z7281,Z1087,Z1087⟩,Z2241,(R Z3207 u110 110),(R (R Z5345 u32 32) u96 96)⟩,⟨⟨Z1330,Z7675,Z1330,Z1330⟩,(R Z2506 u110 110),Z3505,(R (R Z5612 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z353 4),(R Z6492 u64 64),(R u4 Z353 4),(R u4 Z353 4)⟩,Z1765,(R u117 Z2787 117),Z3823⟩,⟨⟨(R u65 Z851 65),Z7072,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u57 Z2086 57),(R u121 Z2978 121),(R (R Z5118 u32 32) u96 96)⟩,⟨⟨Z1129,(R Z7433 u64 64),Z1129,Z1129⟩,(R u46 Z2350 46),(R u124 Z3291 124),(R (R Z5438 u32 32) u96 96)⟩,⟨⟨Z1373,Z7761,Z1373,Z1373⟩,Z2601,Z3582,(R (R (R Z5631 u32 32) u96 96) u109 109)⟩⟩,⟨⟨⟨(R (R (R Z543 u67 67) u73 73) u76 76),Z6736,(R (R (R Z543 u67 67) u73 73) u76 76),(R (R (R Z543 u67 67) u73 73) u76 76)⟩,(R u100 (R u68 Z1862 68) 100),(R u117 Z2843 117),Z3874⟩,⟨⟨Z941,(R Z7117 u64 64),Z941,Z941⟩,Z2166,(R u121 Z3037 121),(R (R (R Z5222 u32 32) u93 93) u96 96)⟩,⟨⟨Z1180,Z7480,Z1180,Z1180⟩,Z2412,Z3352,(R (R (R Z5516 u32 32) u93 93) u96 96)⟩,⟨(R (R Z1419 u32 32) u60 60),Z2665,Z3639,(R Z5656 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5749 u103 103),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,Z1566,(R u53 Z2735 53),Z3730⟩,⟨⟨(R u79 (R u77 Z732 77) 79),(R Z6882 u64 64),(R u79 (R u77 Z732 77) 79),(R u79 (R u77 Z732 77) 79)⟩,Z1963,(R u57 Z2919 57),(R (R Z4319 u32 32) u96 96)⟩,⟨⟨Z1023,Z7213,Z1023,Z1023⟩,Z2224,(R u124 Z3103 124),(R Z5285 u109 109)⟩,⟨⟨Z1299,Z7637,Z1299,Z1299⟩,Z2472,Z3427,(R (R (R Z5599 u32 32) u96 96) u103 103)⟩⟩,⟨⟨⟨Z304,Z5989,Z304,Z304⟩,(R Z1734 u36 36),(R u53 Z2759 53),Z3787⟩,⟨⟨Z758,(R Z7021 u64 64),Z758,Z758⟩,Z2032,(R u121 Z2945 121),(R (R Z4461 u32 32) u96 96)⟩,⟨⟨Z1098,Z7399,Z1098,Z1098⟩,(R (R Z2266 u36 36) u60 60),Z3229,(R (R Z5350 u32 32) u96 96)⟩,⟨⟨Z1338,(R Z7686 u64 64),Z1338,Z1338⟩,(R u57 (R u53 Z2525 53) 57),Z3531,(R (R (R Z5617 u32 32) u96 96) u109 109)⟩⟩,⟨⟨⟨Z440,Z6541,Z440,Z440⟩,(R Z1789 u36 36),(R u53 Z2808 53),Z3829⟩,⟨⟨Z887,(R Z7081 u64 64),Z887,Z887⟩,(R u57 Z2102 57),(R u121 Z2982 121),(R (R Z5122 u32 32) u96 96)⟩,⟨⟨Z1143,Z7447,Z1143,Z1143⟩,(R u46 Z2356 46),(R u124 Z3296 124),(R Z5443 u103 103)⟩,⟨⟨Z1377,(R Z7768 u64 64),Z1377,Z1377⟩,Z2610,Z3587,(R (R Z5636 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z555 4),Z6758,(R u4 Z555 4),(R u4 Z555 4)⟩,Z1871,Z2878,Z3878⟩,⟨⟨Z958,Z7134,Z958,Z958⟩,Z2182,(R u121 Z3041 121),(R (R Z5238 u32 32) u96 96)⟩,⟨⟨Z1195,Z7502,Z1195,Z1195⟩,(R Z2426 u15 15),Z3373,(R (R Z5521 u93 93) u103 103)⟩,⟨Z1469,Z2673,Z3645,Z5665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5713 u103 103),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1500,(R u124 Z2703 124),Z3683⟩,⟨⟨(R u4 Z564 4),(R Z6805 u64 64),(R u4 Z564 4),(R u4 Z564 4)⟩,(R (R (R Z1919 u69 69) u103 103) u109 109),Z2890,Z3883⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z7156,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,(R Z2188 u110 110),(R u124 Z3089 124),(R (R Z5245 u32 32) u96 96)⟩,⟨⟨(R (R (R Z1233 u72 72) u84 84) u96 96),Z7529,(R (R (R Z1233 u72 72) u84 84) u96 96),(R (R (R Z1233 u72 72) u84 84) u96 96)⟩,(R (R Z2448 u103 103) u109 109),Z3385,(R (R (R Z5587 u32 32) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z5794 u109 109),(R u4 Z155 4),(R u4 Z155 4)⟩,(R u79 Z1598 79),(R u117 Z2742 117),Z3739⟩,⟨⟨(R u79 Z738 79),Z6905,(R u79 Z738 79),(R u79 Z738 79)⟩,Z1973,(R u57 Z2929 57),(R (R Z4429 u32 32) u96 96)⟩,⟨⟨(R u53 Z1043 53),(R Z7237 u64 64),(R u53 Z1043 53),(R u53 Z1043 53)⟩,Z2233,(R u57 (R u53 Z3123 53) 57),(R (R Z5314 u32 32) u96 96)⟩,⟨⟨Z1313,Z7654,Z1313,Z1313⟩,Z2497,Z3472,(R (R (R Z5604 u32 32) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u4 Z340 4),Z6309,(R u4 Z340 4),(R u4 Z340 4)⟩,Z1743,(R u117 Z2780 117),Z3800⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z7042,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,(R Z2055 u36 36),(R u57 Z2955 57),(R (R Z5075 u32 32) u96 96)⟩,⟨⟨Z1113,Z7421,Z1113,Z1113⟩,(R u124 Z2274 124),Z3237,(R (R Z5431 u32 32) u96 96)⟩,⟨⟨Z1347,(R Z7747 u64 64),Z1347,Z1347⟩,Z2560,Z3563,(R (R Z5623 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u78 Z485 78),(R Z6567 u64 64),(R u78 Z485 78),(R u78 Z485 78)⟩,(R u100 (R u68 Z1848 68) 100),(R u53 Z2819 53),Z3839⟩,⟨⟨(R (R Z911 u66 66) u84 84),Z7105,(R (R Z911 u66 66) u84 84),(R (R Z911 u66 66) u84 84)⟩,Z2136,(R u57 Z3014 57),(R Z5141 u103 103)⟩,⟨⟨Z1158,Z7462,Z1158,Z1158⟩,Z2401,(R u124 Z3307 124),(R (R (R Z5509 u32 32) u93 93) u96 96)⟩,⟨⟨Z1390,(R Z7831 u64 64),Z1390,Z1390⟩,Z2635,Z3595,(R (R Z5642 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5728 u103 103) u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1518,(R u53 Z2721 53),Z3692⟩,⟨⟨(R u78 (R u77 Z681 77) 78),Z6827,(R u78 (R u77 Z681 77) 78),(R u78 (R u77 Z681 77) 78)⟩,(R u46 Z1935 46),Z2906,(R (R Z4137 u32 32) u96 96)⟩,⟨⟨(R u4 Z980 4),Z7165,(R u4 Z980 4),(R u4 Z980 4)⟩,Z2198,(R u124 Z3096 124),(R Z5259 u103 103)⟩,⟨⟨(R u57 Z1242 57),Z7576,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u46 Z2458 46),Z3415,(R (R Z5591 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z249 u14 14),(R Z5821 u109 109),(R Z249 u14 14),(R Z249 u14 14)⟩,(R u65 Z1692 65),(R u117 Z2752 117),Z3763⟩,⟨⟨(R u79 (R u77 Z744 77) 79),Z6964,(R u79 (R u77 Z744 77) 79),(R u79 (R u77 Z744 77) 79)⟩,Z1982,(R u121 Z2934 121),(R (R (R Z4439 u32 32) u96 96) u109 109)⟩,⟨⟨(R (R Z1070 u69 69) u93 93),(R Z7256 u64 64),(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,Z2238,(R Z3180 u64 64),(R (R Z5342 u32 32) u96 96)⟩,⟨⟨Z1325,Z7667,Z1325,Z1325⟩,(R Z2502 u110 110),Z3495,(R (R (R Z5609 u32 32) u96 96) u109 109)⟩⟩,⟨⟨⟨(R u4 Z347 4),Z6469,(R u4 Z347 4),(R u4 Z347 4)⟩,(R u100 Z1752 100),(R u117 Z2784 117),Z3806⟩,⟨⟨(R u65 Z840 65),Z7068,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u100 Z2073 100),(R u124 (R u121 Z2975 121) 124),(R (R Z5115 u32 32) u96 96)⟩,⟨⟨Z1125,Z7429,Z1125,Z1125⟩,(R u124 (R u100 Z2285 100) 124),Z3259,(R (R (R Z5435 u32 32) u96 96) u109 109)⟩,⟨⟨Z1368,Z7757,Z1368,Z1368⟩,Z2583,Z3574,(R (R (R Z5627 u32 32) u96 96) u109 109)⟩⟩,⟨⟨⟨(R Z515 u15 15),Z6716,(R Z515 u15 15),(R Z515 u15 15)⟩,(R u100 (R u68 Z1857 68) 100),(R u117 Z2833 117),Z3866⟩,⟨⟨Z917,Z7113,Z917,Z917⟩,Z2151,(R u124 (R u121 Z3028 121) 124),Z5203⟩,⟨⟨Z1176,Z7476,Z1176,Z1176⟩,Z2406,Z3337,(R (R (R (R Z5513 u32 32) u93 93) u96 96) u109 109)⟩,⟨⟨Z1394,(R Z7841 u64 64),Z1394,Z1394⟩,Z2660,Z3632,(R (R Z5648 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5736 u103 103),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,(R (R Z1548 u93 93) u96 96),(R u53 Z2728 53),Z3726⟩,⟨⟨(R u78 Z689 78),Z6872,(R u78 Z689 78),(R u78 Z689 78)⟩,Z1947,(R u57 Z2916 57),(R (R Z4201 u32 32) u96 96)⟩,⟨⟨(R u4 Z987 4),Z7191,(R u4 Z987 4),(R u4 Z987 4)⟩,Z2215,(R u124 Z3100 124),(R Z5266 u103 103)⟩,⟨⟨(R u121 Z1276 121),Z7616,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u46 Z2465 46),Z3422,(R (R Z5596 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z277 u66 66) u69 69) u72 72),Z5848,(R (R (R Z277 u66 66) u69 69) u72 72),(R (R (R Z277 u66 66) u69 69) u72 72)⟩,(R u65 Z1703 65),(R u53 Z2756 53),Z3780⟩,⟨⟨(R u79 Z749 79),Z6977,(R u79 Z749 79),(R u79 Z749 79)⟩,Z1997,(R u121 Z2940 121),(R (R Z4449 u32 32) u96 96)⟩,⟨⟨Z1088,(R Z7282 u64 64),Z1088,Z1088⟩,Z2242,(R Z3208 u110 110),(R (R Z5346 u32 32) u96 96)⟩,⟨⟨Z1335,Z7676,Z1335,Z1335⟩,(R u57 (R u53 Z2512 53) 57),Z3506,(R (R Z5613 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z389 1),Z6493,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1782,(R u117 Z2788 117),Z3826⟩,⟨⟨Z859,Z7076,Z859,Z859⟩,(R u57 Z2089 57),(R u121 Z2979 121),(R (R (R Z5119 u32 32) u96 96) u109 109)⟩,⟨⟨Z1134,Z7434,Z1134,Z1134⟩,(R u46 Z2351 46),Z3292,(R (R Z5439 u32 32) u96 96)⟩,⟨⟨Z1374,(R Z7762 u64 64),Z1374,Z1374⟩,Z2602,Z3583,(R (R Z5632 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z548 4),Z6742,(R u4 Z548 4),(R u4 Z548 4)⟩,(R u100 (R u68 Z1863 68) 100),(R u117 Z2845 117),Z3875⟩,⟨⟨Z943,Z7122,Z943,Z943⟩,Z2171,(R u121 Z3038 121),(R (R Z5235 u32 32) u96 96)⟩,⟨⟨Z1181,(R Z7482 u64 64),Z1181,Z1181⟩,Z2413,Z3353,(R (R (R Z5517 u32 32) u93 93) u96 96)⟩,⟨(R (R Z1420 u32 32) u60 60),Z2666,Z3641,(R Z5657 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5761 u109 109),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,Z1568,(R u53 Z2736 53),Z3732⟩,⟨⟨(R u79 (R u77 Z733 77) 79),(R Z6883 u64 64),(R u79 (R u77 Z733 77) 79),(R u79 (R u77 Z733 77) 79)⟩,Z1966,(R u57 Z2920 57),(R (R (R Z4369 u32 32) u93 93) u96 96)⟩,⟨⟨(R u53 Z1027 53),Z7220,(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2225,(R u124 Z3104 124),(R Z5290 u109 109)⟩,⟨⟨Z1300,Z7641,Z1300,Z1300⟩,(R Z2479 u64 64),Z3430,(R (R (R (R Z5600 u32 32) u96 96) u103 103) u109 109)⟩⟩,⟨⟨⟨(R Z306 u15 15),Z6061,(R Z306 u15 15),(R Z306 u15 15)⟩,(R Z1735 u36 36),(R u53 Z2760 53),Z3789⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z7026 u64 64),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,Z2033,(R u57 Z2951 57),(R (R Z4463 u32 32) u96 96)⟩,⟨⟨Z1101,Z7400,Z1101,Z1101⟩,(R (R Z2267 u36 36) u60 60),(R Z3232 u64 64),(R (R Z5351 u32 32) u96 96)⟩,⟨⟨Z1339,Z7691,Z1339,Z1339⟩,(R u121 (R u117 Z2538 117) 121),Z3534,(R (R Z5618 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z461 u14 14),Z6545,(R Z461 u14 14),(R Z461 u14 14)⟩,(R Z1790 u36 36),(R u53 Z2809 53),Z3830⟩,⟨⟨Z888,Z7083,Z888,Z888⟩,(R u121 Z2112 121),(R u57 Z3010 57),(R (R Z5123 u32 32) u96 96)⟩,⟨⟨Z1146,Z7448,Z1146,Z1146⟩,(R u46 Z2359 46),Z3298,Z5447⟩,⟨⟨Z1381,(R Z7790 u64 64),Z1381,Z1381⟩,Z2611,Z3589,(R (R Z5637 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z557 4),Z6762,(R u4 Z557 4),(R u4 Z557 4)⟩,(R u53 Z1874 53),(R Z2880 u64 64),Z3879⟩,⟨⟨Z961,Z7135,Z961,Z961⟩,(R Z2183 u110 110),(R u124 Z3083 124),(R (R (R Z5239 u32 32) u96 96) u109 109)⟩,⟨⟨(R Z1207 u32 32),(R Z7511 u64 64),(R Z1207 u32 32),(R Z1207 u32 32)⟩,Z2433,Z3375,(R Z5525 u93 93)⟩,⟨(R Z1470 u13 13),(R (R Z2690 u36 36) u60 60),Z3647,Z5670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5717 u103 103) u109 109),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1505,(R u100 Z2704 100),Z3684⟩,⟨⟨(R u4 Z566 4),Z6818,(R u4 Z566 4),(R u4 Z566 4)⟩,Z1924,Z2896,Z3884⟩,⟨⟨(R u4 Z973 4),Z7158,(R u4 Z973 4),(R u4 Z973 4)⟩,Z2189,(R u124 Z3090 124),(R (R Z5246 u32 32) u96 96)⟩,⟨⟨(R (R (R Z1234 u72 72) u84 84) u96 96),(R Z7530 u64 64),(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R (R Z1234 u72 72) u84 84) u96 96)⟩,Z2454,Z3386,(R (R Z5588 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R u4 Z158 4) u36 36),(R Z5795 u109 109),(R (R u4 Z158 4) u36 36),(R (R u4 Z158 4) u36 36)⟩,(R u79 Z1599 79),(R u117 Z2744 117),Z3750⟩,⟨⟨(R u79 Z741 79),Z6934,(R u79 Z741 79),(R u79 Z741 79)⟩,(R Z1974 u110 110),(R u121 Z2930 121),(R (R Z4431 u32 32) u96 96)⟩,⟨⟨(R u117 Z1053 117),Z7251,(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2235,(R u121 (R u117 Z3136 117) 121),(R (R (R Z5327 u32 32) u93 93) u96 96)⟩,⟨⟨Z1317,(R Z7659 u64 64),Z1317,Z1317⟩,Z2498,Z3473,(R (R (R Z5606 u32 32) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u4 Z341 4),Z6361,(R u4 Z341 4),(R u4 Z341 4)⟩,Z1744,(R u117 Z2781 117),Z3801⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z7047,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,(R u100 Z2067 100),(R u57 Z2956 57),(R (R Z5089 u32 32) u96 96)⟩,⟨⟨Z1114,Z7423,Z1114,Z1114⟩,(R u124 (R u100 Z2276 100) 124),Z3245,(R (R (R Z5432 u32 32) u96 96) u103 103)⟩,⟨⟨Z1349,(R Z7753 u64 64),Z1349,Z1349⟩,Z2576,Z3566,(R (R Z5624 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z490 u66 66) u73 73) u76 76),(R Z6568 u64 64),(R (R (R Z490 u66 66) u73 73) u76 76),(R (R (R Z490 u66 66) u73 73) u76 76)⟩,(R u100 (R u68 Z1851 68) 100),(R u53 Z2820 53),Z3841⟩,⟨⟨(R (R Z913 u66 66) u84 84),Z7108,(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,(R u46 Z2137 46),(R u57 Z3015 57),(R (R Z5195 u32 32) u96 96)⟩,⟨⟨Z1161,Z7466,Z1161,Z1161⟩,Z2402,(R Z3314 u96 96),(R (R (R (R Z5510 u32 32) u93 93) u96 96) u103 103)⟩,⟨⟨Z1391,Z7834,Z1391,Z1391⟩,Z2639,Z3596,(R (R Z5643 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5730 u103 103) u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u78 Z1543 78),(R u53 Z2722 53),Z3719⟩,⟨⟨(R u78 (R u77 Z683 77) 78),(R Z6828 u64 64),(R u78 (R u77 Z683 77) 78),(R u78 (R u77 Z683 77) 78)⟩,(R u46 Z1939 46),Z2907,(R (R Z4139 u32 32) u96 96)⟩,⟨⟨(R u4 Z982 4),(R Z7166 u64 64),(R u4 Z982 4),(R u4 Z982 4)⟩,Z2207,(R u124 Z3097 124),(R (R Z5260 u103 103) u109 109)⟩,⟨⟨(R u57 Z1248 57),(R Z7577 u64 64),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2459,Z3417,(R (R Z5592 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z250 u14 14),(R Z5822 u109 109),(R Z250 u14 14),(R Z250 u14 14)⟩,(R u65 Z1694 65),Z2753,Z3775⟩,⟨⟨(R u79 (R u77 Z745 77) 79),Z6971,(R u79 (R u77 Z745 77) 79),(R u79 (R u77 Z745 77) 79)⟩,Z1984,(R u121 Z2935 121),(R (R Z4441 u32 32) u96 96)⟩,⟨⟨Z1076,Z7272,Z1076,Z1076⟩,Z2239,(R Z3205 u110 110),(R (R Z5343 u32 32) u96 96)⟩,⟨⟨Z1326,(R Z7672 u64 64),Z1326,Z1326⟩,(R Z2503 u110 110),Z3498,(R (R Z5610 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z351 4),Z6471,(R u4 Z351 4),(R u4 Z351 4)⟩,Z1755,(R u117 Z2785 117),Z3808⟩,⟨⟨(R u65 Z843 65),Z7070,(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R Z2080 u72 72) u103 103),(R u124 (R u121 Z2976 121) 124),(R (R (R Z5116 u32 32) u96 96) u103 103)⟩,⟨⟨Z1126,Z7431,Z1126,Z1126⟩,(R Z2321 u13 13),Z3260,(R (R Z5436 u32 32) u96 96)⟩,⟨⟨Z1369,(R Z7758 u64 64),Z1369,Z1369⟩,Z2585,Z3575,(R (R (R Z5628 u32 32) u96 96) u109 109)⟩⟩,⟨⟨⟨(R Z518 u15 15),Z6719,(R Z518 u15 15),(R Z518 u15 15)⟩,(R u100 (R u68 Z1859 68) 100),(R u117 Z2834 117),Z3868⟩,⟨⟨Z935,Z7115,Z935,Z935⟩,(R u46 Z2154 46),(R u124 (R u121 Z3029 121) 124),Z5206⟩,⟨⟨Z1177,Z7477,Z1177,Z1177⟩,Z2407,Z3341,(R (R (R Z5514 u32 32) u93 93) u96 96)⟩,⟨⟨(R Z1415 u32 32),(R Z7842 u64 64),(R Z1415 u32 32),(R Z1415 u32 32)⟩,Z2661,Z3633,(R (R Z5649 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5737 u103 103),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,Z1553,(R u53 Z2729 53),Z3727⟩,⟨⟨(R u78 Z690 78),(R Z6873 u64 64),(R u78 Z690 78),(R u78 Z690 78)⟩,Z1954,(R u57 Z2917 57),(R (R Z4203 u32 32) u96 96)⟩,⟨⟨(R u4 Z989 4),Z7196,(R u4 Z989 4),(R u4 Z989 4)⟩,Z2219,(R u124 Z3101 124),(R Z5277 u109 109)⟩,⟨⟨(R (R Z1282 u73 73) u93 93),Z7621,(R (R Z1282 u73 73) u93 93),(R (R Z1282 u73 73) u93 93)⟩,(R u46 Z2467 46),Z3424,(R (R Z5597 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z302 u15 15),Z5855,(R Z302 u15 15),(R Z302 u15 15)⟩,Z1712,(R u53 Z2757 53),Z3782⟩,⟨⟨(R u79 Z751 79),(R Z6981 u64 64),(R u79 Z751 79),(R u79 Z751 79)⟩,Z1998,(R u121 Z2941 121),(R (R Z4451 u32 32) u96 96)⟩,⟨⟨Z1090,Z7285,Z1090,Z1090⟩,Z2243,(R Z3209 u110 110),(R (R Z5347 u32 32) u96 96)⟩,⟨⟨Z1336,(R Z7677 u64 64),Z1336,Z1336⟩,(R u57 (R u53 Z2518 53) 57),Z3527,(R (R Z5615 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z395 1),Z6533,(R u1 Z395 1),(R u1 Z395 1)⟩,(R Z1787 u36 36),(R u117 Z2789 117),Z3827⟩,⟨⟨Z864,Z7077,Z864,Z864⟩,(R u57 Z2095 57),(R u121 Z2980 121),(R (R Z5120 u32 32) u96 96)⟩,⟨⟨Z1135,Z7438,Z1135,Z1135⟩,(R u46 Z2353 46),Z3293,(R (R Z5441 u32 32) u96 96)⟩,⟨⟨Z1375,Z7766,Z1375,Z1375⟩,Z2607,Z3585,(R (R Z5633 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z551 4),Z6746,(R u4 Z551 4),(R u4 Z551 4)⟩,(R u100 (R u68 Z1864 68) 100),(R u117 Z2847 117),Z3876⟩,⟨⟨Z954,Z7126,Z954,Z954⟩,Z2177,(R u121 Z3039 121),(R (R (R Z5236 u32 32) u96 96) u103 103)⟩,⟨⟨Z1182,(R Z7487 u64 64),Z1182,Z1182⟩,Z2415,Z3355,(R (R (R Z5519 u32 32) u93 93) u96 96)⟩,⟨(R u124 Z1424 124),Z2667,Z3642,(R Z5659 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5766 u109 109),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,Z1571,(R u117 Z2737 117),Z3733⟩,⟨⟨(R u79 (R u77 Z734 77) 79),Z6889,(R u79 (R u77 Z734 77) 79),(R u79 (R u77 Z734 77) 79)⟩,Z1969,(R u57 Z2921 57),(R (R Z4421 u32 32) u96 96)⟩,⟨⟨(R u53 Z1032 53),Z7227,(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2226,(R u57 (R u53 Z3110 53) 57),Z5294⟩,⟨⟨Z1302,(R Z7642 u64 64),Z1302,Z1302⟩,Z2485,Z3469,(R (R (R Z5601 u32 32) u96 96) u103 103)⟩⟩,⟨⟨⟨(R (R (R (R Z330 u67 67) u69 69) u72 72) u103 103),Z6129,(R (R (R (R Z330 u67 67) u69 69) u72 72) u103 103),(R (R (R (R Z330 u67 67) u69 69) u72 72) u103 103)⟩,(R Z1736 u36 36),(R u53 Z2761 53),Z3793⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z7035 u64 64),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,Z2038,(R u57 Z2952 57),(R (R Z4465 u32 32) u96 96)⟩,⟨⟨Z1103,Z7401,Z1103,Z1103⟩,(R (R Z2268 u36 36) u60 60),(R Z3233 u64 64),Z5359⟩,⟨⟨Z1340,Z7695,Z1340,Z1340⟩,(R u121 (R u117 Z2544 117) 121),Z3539,(R (R Z5619 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z462 u14 14),Z6549,(R Z462 u14 14),(R Z462 u14 14)⟩,(R u100 Z1799 100),(R u53 Z2810 53),Z3833⟩,⟨⟨Z895,Z7089,Z895,Z895⟩,(R u121 Z2117 121),(R u57 Z3011 57),(R (R Z5125 u32 32) u96 96)⟩,⟨⟨Z1151,Z7450,Z1151,Z1151⟩,(R u46 Z2360 46),(R u124 Z3301 124),(R Z5462 u103 103)⟩,⟨⟨Z1387,Z7806,Z1387,Z1387⟩,Z2613,Z3591,(R (R Z5638 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z560 4),Z6781,(R u4 Z560 4),(R u4 Z560 4)⟩,(R u53 Z1879 53),(R Z2881 u64 64),Z3880⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z7136 u64 64),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,(R Z2184 u110 110),(R u124 Z3084 124),(R (R Z5240 u32 32) u96 96)⟩,⟨⟨Z1212,Z7516,Z1212,Z1212⟩,(R u79 Z2434 79),Z3376,(R (R Z5535 u93 93) u103 103)⟩,⟨(R Z1471 u13 13),(R (R Z2691 u36 36) u60 60),Z3651,(R Z5680 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5721 u103 103),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1507,(R u124 (R u100 Z2706 100) 124),Z3686⟩,⟨⟨(R u78 (R u77 Z679 77) 78),Z6823,(R u78 (R u77 Z679 77) 78),(R u78 (R u77 Z679 77) 78)⟩,(R u46 Z1929 46),Z2903,Z3885⟩,⟨⟨(R u4 Z976 4),Z7161,(R u4 Z976 4),(R u4 Z976 4)⟩,Z2194,(R u124 Z3091 124),(R Z5247 u103 103)⟩,⟨⟨Z1235,Z7546,Z1235,Z1235⟩,(R u46 Z2455 46),Z3412,(R (R Z5589 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5801,(R u1 Z176 1),(R u1 Z176 1)⟩,(R (R Z1601 u93 93) u96 96),(R u117 Z2745 117),Z3756⟩,⟨⟨(R u79 (R u77 Z742 77) 79),Z6940,(R u79 (R u77 Z742 77) 79),(R u79 (R u77 Z742 77) 79)⟩,(R Z1975 u110 110),(R u121 Z2931 121),(R (R Z4433 u32 32) u96 96)⟩,⟨⟨(R u117 Z1056 117),Z7254,(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2236,(R u121 (R u117 Z3142 117) 121),(R (R Z5340 u32 32) u96 96)⟩,⟨⟨Z1319,Z7661,Z1319,Z1319⟩,Z2499,Z3488,(R (R (R Z5607 u32 32) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u4 Z345 4),Z6409,(R u4 Z345 4),(R u4 Z345 4)⟩,(R u100 Z1749 100),(R u117 Z2782 117),Z3803⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z7048,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,(R u100 Z2068 100),(R u124 (R u121 Z2973 121) 124),Z5090⟩,⟨⟨Z1115,Z7426,Z1115,Z1115⟩,(R u124 Z2280 124),Z3246,(R (R Z5433 u32 32) u96 96)⟩,⟨⟨Z1363,Z7754,Z1363,Z1363⟩,Z2581,Z3568,(R (R (R Z5625 u32 32) u96 96) u109 109)⟩⟩,⟨⟨⟨Z493,(R Z6597 u64 64),Z493,Z493⟩,(R u100 (R u68 Z1853 68) 100),(R u53 Z2821 53),Z3854⟩,⟨⟨(R (R Z914 u66 66) u84 84),Z7111,(R (R Z914 u66 66) u84 84),(R (R Z914 u66 66) u84 84)⟩,(R u46 Z2147 46),(R u124 (R u121 Z3026 121) 124),(R Z5197 u103 103)⟩,⟨⟨Z1162,Z7468,Z1162,Z1162⟩,Z2403,Z3319,(R (R (R Z5511 u32 32) u93 93) u96 96)⟩,⟨⟨Z1392,Z7835,Z1392,Z1392⟩,Z2646,Z3613,(R (R Z5645 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),(R (R Z5731 u103 103) u109 109),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73)⟩,(R u78 Z1545 78),(R u53 Z2725 53),Z3722⟩,⟨⟨(R u78 (R u77 Z684 77) 78),Z6845,(R u78 (R u77 Z684 77) 78),(R u78 (R u77 Z684 77) 78)⟩,(R u46 Z1942 46),Z2908,Z4141⟩,⟨⟨(R u4 Z984 4),(R Z7172 u64 64),(R u4 Z984 4),(R u4 Z984 4)⟩,Z2210,(R u124 Z3098 124),(R Z5261 u103 103)⟩,⟨⟨(R u121 Z1265 121),Z7586,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2461,Z3418,(R (R Z5593 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z254 u14 14),(R Z5837 u109 109),(R Z254 u14 14),(R Z254 u14 14)⟩,(R u65 Z1698 65),(R u53 Z2754 53),Z3776⟩,⟨⟨(R u79 (R u77 Z746 77) 79),Z6973,(R u79 (R u77 Z746 77) 79),(R u79 (R u77 Z746 77) 79)⟩,Z1986,(R u121 Z2937 121),(R (R Z4443 u32 32) u96 96)⟩,⟨⟨Z1081,Z7278,Z1081,Z1081⟩,Z2240,Z3206,(R (R (R Z5344 u32 32) u96 96) u109 109)⟩,⟨⟨Z1328,Z7673,Z1328,Z1328⟩,(R Z2504 u110 110),Z3500,(R (R Z5611 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z352 4),(R Z6489 u64 64),(R u4 Z352 4),(R u4 Z352 4)⟩,(R Z1763 u66 66),(R u117 Z2786 117),Z3809⟩,⟨⟨(R u65 Z845 65),Z7071,(R u65 Z845 65),(R u65 Z845 65)⟩,Z2083,(R u121 Z2977 121),(R (R Z5117 u32 32) u96 96)⟩,⟨⟨Z1127,Z7432,Z1127,Z1127⟩,(R u46 Z2349 46),Z3263,(R (R Z5437 u32 32) u96 96)⟩,⟨⟨Z1370,Z7760,Z1370,Z1370⟩,Z2599,Z3581,(R (R (R Z5630 u32 32) u96 96) u109 109)⟩⟩,⟨⟨⟨(R u79 Z538 79),Z6725,(R u79 Z538 79),(R u79 Z538 79)⟩,(R u100 (R u68 Z1860 68) 100),(R u117 Z2836 117),Z3873⟩,⟨⟨Z940,Z7116,Z940,Z940⟩,Z2164,(R u121 Z3036 121),(R (R Z5209 u32 32) u96 96)⟩,⟨⟨Z1178,(R Z7478 u64 64),Z1178,Z1178⟩,Z2409,Z3351,(R (R (R Z5515 u32 32) u93 93) u96 96)⟩,⟨(R Z1418 u60 60),Z2663,Z3637,(R (R Z5652 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5748 u103 103),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,Z1564,(R u53 Z2732 53),Z3729⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z6876,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,Z1957,(R u57 Z2918 57),(R (R Z4317 u32 32) u96 96)⟩,⟨⟨(R u4 Z990 4),Z7200,(R u4 Z990 4),(R u4 Z990 4)⟩,Z2220,(R u124 Z3102 124),Z5283⟩,⟨⟨Z1288,Z7633,Z1288,Z1288⟩,(R u46 Z2469 46),Z3425,(R (R (R Z5598 u32 32) u96 96) u103 103)⟩⟩,⟨⟨⟨(R Z303 u15 15),Z5914,(R Z303 u15 15),(R Z303 u15 15)⟩,Z1729,(R u53 Z2758 53),Z3783⟩,⟨⟨(R u79 Z756 79),(R Z7000 u64 64),(R u79 Z756 79),(R u79 Z756 79)⟩,Z2030,(R u121 Z2944 121),(R (R Z4453 u32 32) u96 96)⟩,⟨⟨Z1093,(R Z7292 u64 64),Z1093,Z1093⟩,(R Z2264 u36 36),Z3211,(R (R Z5348 u32 32) u96 96)⟩,⟨⟨Z1337,(R Z7681 u64 64),Z1337,Z1337⟩,(R u57 (R u53 Z2524 53) 57),Z3530,(R (R Z5616 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z396 1),Z6537,(R u1 Z396 1),(R u1 Z396 1)⟩,(R Z1788 u36 36),(R u53 Z2807 53),Z3828⟩,⟨⟨Z882,Z7080,Z882,Z882⟩,(R u57 Z2100 57),(R u121 Z2981 121),(R (R Z5121 u32 32) u96 96)⟩,⟨⟨Z1137,Z7442,Z1137,Z1137⟩,(R u46 Z2354 46),(R u124 Z3295 124),(R (R Z5442 u32 32) u96 96)⟩,⟨⟨Z1376,(R Z7767 u64 64),Z1376,Z1376⟩,Z2608,Z3586,(R (R Z5634 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z554 4),Z6752,(R u4 Z554 4),(R u4 Z554 4)⟩,(R u100 Z1865 100),Z2859,Z3877⟩,⟨⟨Z956,Z7131,Z956,Z956⟩,Z2178,(R u121 Z3040 121),(R (R Z5237 u32 32) u96 96)⟩,⟨⟨Z1186,(R Z7488 u64 64),Z1186,Z1186⟩,Z2418,Z3359,(R (R (R Z5520 u32 32) u93 93) u96 96)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z2670,Z3644,(R Z5664 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z5772,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R u79 Z1596 79),(R u117 Z2740 117),Z3735⟩,⟨⟨(R u79 (R u77 Z735 77) 79),Z6895,(R u79 (R u77 Z735 77) 79),(R u79 (R u77 Z735 77) 79)⟩,(R Z1971 u110 110),(R u57 Z2922 57),(R (R Z4423 u32 32) u96 96)⟩,⟨⟨(R u53 Z1038 53),Z7232,(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2230,(R u57 (R u53 Z3116 53) 57),Z5296⟩,⟨⟨Z1305,Z7649,Z1305,Z1305⟩,Z2486,Z3470,(R (R (R Z5602 u32 32) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u4 Z335 4),Z6137,(R u4 Z335 4),(R u4 Z335 4)⟩,Z1737,(R u53 Z2762 53),Z3794⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z7038,(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,Z2044,(R u57 Z2953 57),(R (R Z5060 u32 32) u96 96)⟩,⟨⟨Z1107,Z7409,Z1107,Z1107⟩,Z2269,(R Z3234 u64 64),Z5404⟩,⟨⟨Z1341,(R Z7696 u64 64),Z1341,Z1341⟩,(R u121 (R u117 Z2550 117) 121),Z3547,(R (R Z5620 u32 32) u96 96)⟩⟩,⟨⟨⟨Z464,Z6557,Z464,Z464⟩,Z1805,(R u53 Z2817 53),Z3835⟩,⟨⟨Z897,Z7093,Z897,Z897⟩,(R u121 Z2123 121),(R u57 Z3012 57),(R (R Z5126 u32 32) u96 96)⟩,⟨⟨Z1156,(R Z7452 u64 64),Z1156,Z1156⟩,(R u46 Z2362 46),(R u124 Z3302 124),Z5488⟩,⟨⟨Z1388,Z7818,Z1388,Z1388⟩,Z2623,Z3593,(R (R Z5639 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z561 4),Z6787,(R u4 Z561 4),(R u4 Z561 4)⟩,(R u53 Z1885 53),Z2882,Z3881⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z7143,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R Z2185 u110 110),(R u124 Z3085 124),(R (R Z5241 u32 32) u96 96)⟩,⟨⟨(R (R Z1231 u72 72) u84 84),Z7520,(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,(R u79 Z2437 79),Z3382,(R (R Z5538 u93 93) u103 103)⟩,⟨(R Z1472 u13 13),(R u124 Z2694 124),Z3677,(R Z5685 u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17525 ok17525)
