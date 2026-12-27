import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s35420 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3293455) (lf 6936714450018637217824) (lf 155653)) (node (lf 88859811120685952419553286) (lf 119852807471132) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 56630151012419) (lf 12482871354) (lf 56630151012419) (lf 56630151012419)) (node (lf 66528037642341) (lf 936853182742134846) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13624369291) (lf 3227975) (lf 6936804525309719674918) (lf 13624369291)) (node (lf 103915460059301) (lf 1035941170838618140) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912858300559) (lf 131956697071716) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584211047) (lf 738667310877016076) (lf 7584211047) (lf 7584211047))) (node (node (lf 1482905) (lf 3449251) (lf 1482905) (lf 1482905)) (node (lf 1466419) (lf 16912449566) (lf 1466419) (lf 1466419)) (node (lf 119311441748167) (lf 1022407284762116108) (lf 119311441748167) (lf 119311441748167)) (node (lf 1728691) (lf 6789149494732342476814) (lf 1728691) (lf 1728691))) (node (node (lf 34636831121435) (lf 113258757996598) (lf 34636831121435) (lf 34636831121435)) (node (lf 9224227824150620029098) (lf 1008901980485681198) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139653010866382) (lf 1022435873004388378) (lf 139653010866382) (lf 139653010866382)) (node (lf 2056379) (lf 7010591492808599076886) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1335443) (lf 3277089) (lf 7674638256163890004000) (lf 1335443)) (node (lf 7046766629) (lf 11677319196) (lf 7046766629) (lf 7046766629)) (node (lf 5436416071) (lf 8855364999165921312826) (lf 5436416071) (lf 5436416071)) (node (lf 136905372803241) (lf 124809066020952) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 43433863667727) (lf 3424599) (lf 7010609521500759752752) (lf 43433863667727)) (node (lf 8707709974640019669132) (lf 1117015860944044060) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843434573) (lf 1080977167783411788) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040911023) (lf 7674692288364302270476) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214797335) (lf 3506559) (lf 2214797335) (lf 2214797335)) (node (lf 12416622771) (lf 1135026961187029022) (lf 12416622771) (lf 12416622771)) (node (lf 66526963769417) (lf 1022401787338113038) (lf 66526963769417) (lf 66526963769417)) (node (lf 2007269) (lf 7674701296663068655630) (lf 2007269) (lf 2007269))) (node (node (lf 53328528777241) (lf 14630469639) (lf 53328528777241) (lf 53328528777241)) (node (lf 11658617006051033448476) (lf 125356405981236) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 15101206689) (lf 1022431475360464928) (lf 15101206689) (lf 15101206689)) (node (lf 1720444884832075838) (lf 8560145016600784257046) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 139271) (lf 3244337) (lf 7231979448788838760480) (lf 139271)) (node (lf 3020251171) (lf 136347495350300) (lf 3020251171) (lf 3020251171)) (node (lf 14564335817) (lf 16107044940) (lf 14564335817) (lf 14564335817)) (node (lf 614443) (lf 7010438364923710062604) (lf 614443) (lf 614443))) (node (node (lf 3288473615) (lf 3490145) (lf 7969930289725995352120) (lf 3288473615)) (node (lf 131403519221927) (lf 1008900880973791262) (lf 131403519221927) (lf 131403519221927)) (node (lf 1080987069898670280) (lf 1144046255204073548) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16175177905) (lf 6789077437138304417806) (lf 16175177905) (lf 16175177905))) (node (node (lf 1269787) (lf 138547525812252) (lf 1269787) (lf 1269787)) (node (lf 1515577) (lf 102266124582956) (lf 1515577) (lf 1515577)) (node (lf 12765696388745191374922) (lf 137998239498254) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 16712130775) (lf 7010456384819777716246) (lf 16712130775) (lf 16712130775))) (node (node (lf 11208532131) (lf 17046683653) (lf 11208532131) (lf 11208532131)) (node (lf 34638307647519) (lf 1135009369000722486) (lf 34638307647519) (lf 34638307647519)) (node (lf 107598382910851810972958756) (lf 1022418281623388198) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 16980517089) (lf 6936696432321592819738) (lf 16980517089) (lf 16980517089)))) (node (node (node (lf 1384601) (lf 3391803) (lf 8560226086891635212320) (lf 1384601)) (node (lf 1417261) (lf 15435874332) (lf 1417261) (lf 1417261)) (node (lf 51132727140365) (lf 138552827412566) (lf 51132727140365) (lf 51132727140365)) (node (lf 8389533805) (lf 6051252709085342334988) (lf 8389533805) (lf 8389533805))) (node (node (lf 14027071633) (lf 3539307) (lf 882809986743828542) (lf 14027071633)) (node (lf 62125695688749) (lf 927843783054671902) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134419) (lf 9372026973210245202010) (lf 14430134419) (lf 14430134419)) (node (lf 679987) (lf 7674539167076483022862) (lf 679987) (lf 679987))) (node (node (lf 33537319477275) (lf 11543085061) (lf 33537319477275) (lf 33537319477275)) (node (lf 1531963) (lf 98967723868206) (lf 1531963) (lf 1531963)) (node (lf 53332555702301) (lf 1022435872735952918) (lf 53332555702301) (lf 53332555702301)) (node (lf 136905775325369) (lf 7969714098252183502870) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 99517413499043) (lf 1135024762902249558) (lf 99517413499043) (lf 99517413499043)) (node (lf 13624713411) (lf 1135020364117164086) (lf 13624713411) (lf 13624713411)) (node (lf 135805324288199) (lf 1022420481854636088) (lf 135805324288199) (lf 135805324288199)) (node (lf 3383707) (lf 828747000005984282) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 286731) (lf 3293463) (lf 6494001599448057430048) (lf 286731)) (node (lf 783718705347707014) (lf 131948911771676) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 98531217821732469624815622) (lf 123157785346106) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642313) (lf 1022425980218163268) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 80999653353768227677749252) (lf 3391821) (lf 8560118003799113007142) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 1026938369496236060) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730831) (lf 131956831289446) (lf 16040730831) (lf 16040730831)) (node (lf 8523735143) (lf 6936768482219049484300) (lf 8523735143) (lf 8523735143))) (node (node (lf 47830836371475) (lf 3375485) (lf 47830836371475) (lf 47830836371475)) (node (lf 12550840499) (lf 123151745384478) (lf 12550840499) (lf 12550840499)) (node (lf 135804250415303) (lf 1022420478901846028) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121131109) (lf 6936768483318561112078) (lf 8121131109) (lf 8121131109))) (node (node (lf 17044242358287) (lf 12482723847) (lf 17044242358287) (lf 17044242358287)) (node (lf 9224227823600260169882) (lf 9372080992216517935150) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555800609) (lf 1022407286104293408) (lf 53332555800609) (lf 53332555800609)) (node (lf 14020088513050675347548) (lf 8560117995003019984918) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 106501) (lf 3309861) (lf 6936804522011184791584) (lf 106501)) (node (lf 11342766245) (lf 98961147199516) (lf 11342766245) (lf 11342766245)) (node (lf 5973286981) (lf 8855446063959214129210) (lf 5973286981) (lf 5973286981)) (node (lf 9150634525732254580904) (lf 5903597691702104670220) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 81605370723245044590043142) (lf 3277145) (lf 7674728336952530599984) (lf 81605370723245044590043142)) (node (lf 26941189349391) (lf 1080989262411497500) (lf 26941189349391) (lf 26941189349391)) (node (lf 62127843418185) (lf 1080983764853276748) (lf 62127843418185) (lf 62127843418185)) (node (lf 1974385) (lf 855760901188861964) (lf 1974385) (lf 1974385))) (node (node (lf 5972959257) (lf 102263641554972) (lf 5972959257) (lf 5972959257)) (node (lf 103916265447589) (lf 1135030259721961502) (lf 103916265447589) (lf 103916265447589)) (node (lf 12691900407449987383320) (lf 1022407284896333838) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 8523817079) (lf 7674728318260832927758) (lf 8523817079) (lf 8523817079))) (node (node (lf 10625756950164884652056) (lf 15033491552) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139100905971885) (lf 139650057355316) (lf 139100905971885) (lf 139100905971885)) (node (lf 15101206689) (lf 137999447457824) (lf 15101206689) (lf 15101206689)) (node (lf 2089199) (lf 7969885235038023893014) (lf 2089199) (lf 2089199)))) (node (node (node (lf 335889) (lf 3424565) (lf 855771896305139744) (lf 335889)) (node (lf 3959775267) (lf 963872580610506780) (lf 3959775267) (lf 3959775267)) (node (lf 5302231115) (lf 119860592590926) (lf 5302231115) (lf 5302231115)) (node (lf 1941707) (lf 675616916093714444) (lf 1941707) (lf 1941707))) (node (node (lf 5435957261) (lf 3424613) (lf 7231979464182001549372) (lf 5435957261)) (node (lf 96218744414351) (lf 1080959575597105182) (lf 96218744414351) (lf 96218744414351)) (node (lf 8855446076609906933904) (lf 9371927887421373104206) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16174948529) (lf 7305586271203111387150) (lf 16174948529) (lf 16174948529))) (node (node (lf 50029725442067) (lf 98965106622494) (lf 50029725442067) (lf 50029725442067)) (node (lf 66524279136297) (lf 119858310889516) (lf 66524279136297) (lf 66524279136297)) (node (lf 12765696388194831515674) (lf 1022405086409916438) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1144050661371723990) (lf 7969687076654419230742) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 12013854883) (lf 119855827861580) (lf 12013854883) (lf 12013854883)) (node (lf 140200551866543) (lf 14630469686) (lf 140200551866543) (lf 140200551866543)) (node (lf 128108474179749) (lf 1022425978204897318) (lf 128108474179749) (lf 128108474179749)) (node (lf 139654890193120) (lf 7674566195271317061658) (lf 139654890193120) (lf 139654890193120)))) (node (node (node (lf 1138699) (lf 3522875) (lf 7010510435711887654948) (lf 1138699)) (node (lf 33538393350181) (lf 17046683676) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344237589254090412032012) (lf 126458467762266) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315693645) (lf 6936696424625011425292) (lf 7315693645) (lf 7315693645))) (node (node (lf 1812127763) (lf 3441009) (lf 972881979291402302) (lf 1812127763)) (node (lf 11216124826914660876304) (lf 1116994970222805022) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1728709) (lf 8855473106447699329120) (lf 1728709) (lf 1728709)) (node (lf 2007267) (lf 6493974567954688507918) (lf 2007267) (lf 2007267))) (node (node (lf 51131384569883) (lf 11678048302) (lf 51131384569883) (lf 51131384569883)) (node (lf 94905178124558541550600218) (lf 102266258800686) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101288655) (lf 1022405086678351898) (lf 15101288655) (lf 15101288655)) (node (lf 136905641238745) (lf 738672808435154966) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 125905692598437) (lf 1144037459715145824) (lf 125905692598437) (lf 125905692598437)) (node (lf 8338874188302428700867) (lf 1080983764853276726) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394310) (lf 1022431476971077688) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260681) (lf 7969849208440028119066) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 548899) (lf 3490077) (lf 7674593220167616217120) (lf 548899)) (node (lf 1035923583015338118) (lf 94561624227868) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127008023109831) (lf 136351925076026) (lf 127008023109831) (lf 127008023109831)) (node (lf 108807751488355205353373736) (lf 1044959921273897028) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 94567664820362) (lf 3359055) (lf 855775194840023078) (lf 94567664820362)) (node (lf 130304007577741) (lf 1035947767908483100) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893197967) (lf 136355548954736) (lf 13893197967) (lf 13893197967)) (node (lf 8523735087) (lf 792710506405560332) (lf 8523735087) (lf 8523735087))) (node (node (lf 84023517546404981246148614) (lf 3473789) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12550824083) (lf 1008919572671741982) (lf 12550824083) (lf 12550824083)) (node (lf 14430036119) (lf 936825694951440396) (lf 14430036119) (lf 14430036119)) (node (lf 7852564533) (lf 6936804512115580141582) (lf 7852564533) (lf 7852564533))) (node (node (lf 10551816850933027127318) (lf 1144016568994218042) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 68723570860085) (lf 102266661453876) (lf 68723570860085) (lf 68723570860085)) (node (lf 12986944727638820388896) (lf 1022418281220735008) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 114852565098911132447113276) (lf 7674692293861860409366) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 122887) (lf 3260711) (lf 7969822190140798730272) (lf 122887)) (node (lf 11879653541) (lf 5100716060) (lf 11879653541) (lf 11879653541)) (node (lf 7047159881) (lf 9372026955618059157562) (lf 7047159881) (lf 7047159881)) (node (lf 893003) (lf 7010402336126691033100) (lf 893003) (lf 893003))) (node (node (lf 783705509597364358) (lf 3440987) (lf 972874282710007856) (lf 783705509597364358)) (node (lf 34637770743823) (lf 1117019159478976540) (lf 34637770743823) (lf 34637770743823)) (node (lf 101553901283135817486237712) (lf 1080987063388209228) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13577312605488510992464) (lf 936825694481678348) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12416393367) (lf 9060319260) (lf 12416393367) (lf 12416393367)) (node (lf 9002857885867424759972) (lf 1135032458745249822) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564384921) (lf 1022420479036063758) (lf 14564384921) (lf 14564384921)) (node (lf 8523800679) (lf 936826793993306126) (lf 8523800679) (lf 8523800679))) (node (node (lf 123156108083344) (lf 15436144742) (lf 123156108083344) (lf 123156108083344)) (node (lf 138551150149804) (lf 9371954894725486215220) (lf 138551150149804) (lf 138551150149804)) (node (lf 1876195) (lf 1022418281489170468) (lf 1876195) (lf 1876195)) (node (lf 17114833145) (lf 8560226081394077073430) (lf 17114833145) (lf 17114833145)))) (node (node (node (lf 79791760605869320014184452) (lf 3473719) (lf 882793494069411872) (lf 79791760605869320014184452)) (node (lf 12550774955) (lf 1135009369000722460) (lf 12550774955) (lf 12550774955)) (node (lf 13893198019) (lf 138552290541646) (lf 13893198019) (lf 13893198019)) (node (lf 1958059) (lf 6493947545257412608012) (lf 1958059) (lf 1958059))) (node (node (lf 9731956877) (lf 3424615) (lf 7674728343549600366652) (lf 9731956877)) (node (lf 131404458745999) (lf 5100716062) (lf 131404458745999) (lf 131404458745999)) (node (lf 6107586627) (lf 9371981930616901648462) (lf 6107586627) (lf 6107586627)) (node (lf 958547) (lf 8559964868217642598414) (lf 958547) (lf 958547))) (node (node (lf 85232590831888008332066826) (lf 245767) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11511308765289750265880) (lf 136350985551916) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1126020317460381850) (lf 1022413882503069718) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 13872496543863466164280) (lf 6125039690877872898070) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 55528357404707) (lf 126452897726540) (lf 55528357404707) (lf 55528357404707)) (node (lf 139650796044462) (lf 16643981366) (lf 139650796044462) (lf 139650796044462)) (node (lf 9003074083391570215076) (lf 1044959919260631078) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162371) (lf 6936714446720102334490) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9597722763) (lf 3547567) (lf 846766896073637924) (lf 9597722763)) (node (lf 90671650296583557193433100) (lf 125351037075484) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100344827939109294114897932) (lf 139652607492186) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315497005) (lf 7674566187574735667212) (lf 7315497005) (lf 7315497005))) (node (node (lf 1728659) (lf 3391859) (lf 936857580318883910) (lf 1728659)) (node (lf 132503030849705) (lf 13825064990) (lf 132503030849705) (lf 132503030849705)) (node (lf 134154915823812) (lf 9298194966416557129828) (lf 134154915823812) (lf 134154915823812)) (node (lf 2023651) (lf 7231844330904412749838) (lf 2023651) (lf 2023651))) (node (node (lf 51131384569869) (lf 12080021509) (lf 51131384569869) (lf 51131384569869)) (node (lf 105016045559979) (lf 117659421818926) (lf 105016045559979) (lf 105016045559979)) (node (lf 17114603727) (lf 1022413882771505178) (lf 17114603727) (lf 17114603727)) (node (lf 9187586568371679461560) (lf 7674593214670058078230) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1026919682362613922) (lf 1144040758250029158) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 55530505183301) (lf 1135030259721961526) (lf 55530505183301) (lf 55530505183301)) (node (lf 1908841) (lf 1022421581634715708) (lf 1908841) (lf 1908841)) (node (lf 3195149) (lf 891797394789285914) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1597575) (lf 3522847) (lf 6789194540624220913696) (lf 1597575)) (node (lf 3825541159) (lf 1035922479140667420) (lf 3825541159) (lf 3825541159)) (node (lf 8486466157489772093574) (lf 1008908577555447866) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 132506789404841) (lf 1044959921408114758) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11543904397) (lf 3490127) (lf 6936804530807277813808) (lf 11543904397)) (node (lf 6936768500368374268044) (lf 1144034160575987740) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781587041621250719886) (lf 139654620758136) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16175194319) (lf 828739303424589836) (lf 16175194319) (lf 16175194319))) (node (node (lf 963853893275631750) (lf 3383707) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 33538930286629) (lf 981902372551442462) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332287348809) (lf 137998105280524) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712114357) (lf 7010609502809062080526) (lf 16712114357) (lf 16712114357))) (node (node (lf 1318945) (lf 13825531982) (lf 1318945) (lf 1318945)) (node (lf 33538661785629) (lf 113261777895476) (lf 33538661785629) (lf 33538661785629)) (node (lf 15101272273) (lf 1130507970812559392) (lf 15101272273) (lf 15101272273)) (node (lf 2089087) (lf 7231979443291280621590) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1171591) (lf 3457325) (lf 7674692299359418548256) (lf 1171591)) (node (lf 15637815465) (lf 123151745204252) (lf 15637815465) (lf 15637815465)) (node (lf 15638012103) (lf 14630469708) (lf 15638012103) (lf 15638012103)) (node (lf 909387) (lf 5903633720499123699724) (lf 909387) (lf 909387))) (node (node (lf 927837190347636870) (lf 3318163) (lf 855785090444673080) (lf 927837190347636870)) (node (lf 105015240155307) (lf 1144046255204073500) (lf 105015240155307) (lf 105015240155307)) (node (lf 132506252353743) (lf 1080989262411497548) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194321) (lf 5903633721598635327502) (lf 16175194321) (lf 16175194321))) (node (node (lf 1777817) (lf 126452897726492) (lf 1777817) (lf 1777817)) (node (lf 34638307581975) (lf 95669054717996) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711884953) (lf 936826794463068174) (lf 16711884953) (lf 16711884953)) (node (lf 7986798647) (lf 6125012669280108625942) (lf 7986798647) (lf 7986798647))) (node (node (lf 123156108083344) (lf 16643981317) (lf 123156108083344) (lf 123156108083344)) (node (lf 69823216705591) (lf 12482723894) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876069) (lf 1022431475628900388) (lf 1876069) (lf 1876069)) (node (lf 17114800353) (lf 6051252716781923729434) (lf 17114800353) (lf 17114800353)))) (node (node (node (lf 1646727) (lf 3227961) (lf 891800693324169248) (lf 1646727)) (node (lf 11745452171) (lf 14362001436) (lf 11745452171) (lf 11745452171)) (node (lf 14698504331) (lf 125358687682646) (lf 14698504331) (lf 14698504331)) (node (lf 1663147) (lf 7674539165976971395084) (lf 1663147) (lf 1663147))) (node (node (lf 10805715085) (lf 3309929) (lf 936852082760745020) (lf 10805715085)) (node (lf 8781505959783715651726) (lf 126450682740766) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1728707) (lf 8486529212276024311894) (lf 1728707) (lf 1728707)) (node (lf 974931) (lf 6936669404126758780942) (lf 974931) (lf 974931))) (node (node (lf 119857170497674) (lf 125353386082334) (lf 119857170497674) (lf 119857170497674)) (node (lf 136351858458792) (lf 1116987273641558060) (lf 136351858458792) (lf 136351858458792)) (node (lf 68725718605901) (lf 1022421579084578838) (lf 68725718605901) (lf 68725718605901)) (node (lf 16712130793) (lf 7010483406417541988374) (lf 16712130793) (lf 16712130793))) (node (node (lf 88253503491431971867082756) (lf 139647037456460) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5570601027) (lf 123151745384502) (lf 5570601027) (lf 5570601027)) (node (lf 108203214782563847118798886) (lf 1022424879364341808) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326211) (lf 7010555466210603302938) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10403045515) (lf 3293509) (lf 6789194543922755797030) (lf 10403045515)) (node (lf 90673421238059478307602444) (lf 139646433067036) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12322920481182758551566) (lf 136354475212896) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16980484325) (lf 6936714439023520940044) (lf 16980484325) (lf 16980484325))) (node (node (lf 12013756563) (lf 3252619) (lf 8560262142076933308496) (lf 12013756563)) (node (lf 1080961229026328744) (lf 15301640222) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 12618104419557713788998) (lf 1022401787203895308) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2056403) (lf 720654011879129102) (lf 2056403) (lf 2056403))) (node (node (lf 10478164998020038606860) (lf 442373) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 103916399583387) (lf 136351119769646) (lf 103916399583387) (lf 103916399583387)) (node (lf 17114521807) (lf 1022421579353014298) (lf 17114521807) (lf 17114521807)) (node (lf 1007675) (lf 7010555464011580047382) (lf 1007675) (lf 1007675))) (node (node (lf 56628540203047) (lf 102258473943068) (lf 56628540203047) (lf 56628540203047)) (node (lf 15369543875) (lf 1135033558256894006) (lf 15369543875) (lf 15369543875)) (node (lf 57731273498665) (lf 124807186972732) (lf 57731273498665) (lf 57731273498665)) (node (lf 3326221) (lf 972862188082102298) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 286725) (lf 3162391) (lf 7010501426313609642016) (lf 286725)) (node (lf 88859811120685952352403462) (lf 123151745007644) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56630687948871) (lf 113262180548666) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454227529) (lf 1022431477373730878) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 7453250302387237781643) (lf 3260743) (lf 7010591501604692099110) (lf 7453250302387237781643)) (node (lf 95119232770189) (lf 1080977167783411740) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448519) (lf 136354743648356) (lf 14027448519) (lf 14027448519)) (node (lf 8523751535) (lf 7010510422517748121612) (lf 8523751535) (lf 8523751535))) (node (node (lf 12080840850) (lf 3473785) (lf 12080840850) (lf 12080840850)) (node (lf 3691421747) (lf 17046683678) (lf 3691421747) (lf 3691421747)) (node (lf 14564384967) (lf 1022408384273760268) (lf 14564384967) (lf 14564384967)) (node (lf 9224480056518695862450) (lf 6936723447322287325198) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 18144022421519) (lf 123154362794038) (lf 18144022421519) (lf 18144022421519)) (node (lf 9224227824150620029082) (lf 8265069182209072152622) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139652608213198) (lf 124804905271322) (lf 139652608213198) (lf 139652608213198)) (node (lf 2072701) (lf 7674674279463350894614) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597587) (lf 3178789) (lf 7969786161343779700768) (lf 1597587)) (node (lf 3825606697) (lf 98959670804508) (lf 3825606697) (lf 3825606697)) (node (lf 5973286983) (lf 8265123232001670463546) (lf 5973286983) (lf 5973286983)) (node (lf 9150666052579048063176) (lf 1044959922616074328) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 81604190059559036492267526) (lf 3178841) (lf 7969840213335401267248) (lf 81604190059559036492267526)) (node (lf 8707709976289488437388) (lf 1135030259721961500) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535523155985) (lf 1117005965339246668) (lf 44535523155985) (lf 44535523155985)) (node (lf 17114718415) (lf 7969840193544191967244) (lf 17114718415) (lf 17114718415))) (node (node (lf 3825410071) (lf 3539327) (lf 3825410071) (lf 3825410071)) (node (lf 103915996995749) (lf 1144034160575987742) (lf 103915996995749) (lf 103915996995749)) (node (lf 12691792317210438467608) (lf 1130488178395004942) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16443547829) (lf 7969849201842958352398) (lf 16443547829) (lf 16443547829))) (node (node (lf 53328528777233) (lf 14630838362) (lf 53328528777233) (lf 53328528777233)) (node (lf 103916399665325) (lf 131953475846196) (lf 103916399665325) (lf 103916399665325)) (node (lf 1843361) (lf 1130517866417356832) (lf 1843361) (lf 1843361)) (node (lf 14093884496544902529086) (lf 7674728322658879438870) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 598023) (lf 3260721) (lf 7305766425083811184672) (lf 598023)) (node (lf 3959791659) (lf 138546787041308) (lf 3959791659) (lf 3959791659)) (node (lf 15638077641) (lf 16643981388) (lf 15638077641) (lf 15638077641)) (node (lf 109412288176133264657432618) (lf 7231799293808627335180) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5435957263) (lf 3514795) (lf 936849883737489464) (lf 5435957263)) (node (lf 105015240155279) (lf 11677319198) (lf 105015240155279) (lf 105015240155279)) (node (lf 1008921229322158224) (lf 1144050653250650188) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16175145169) (lf 6936651389728249266190) (lf 16175145169) (lf 16175145169))) (node (node (lf 32437673631771) (lf 139647037456412) (lf 32437673631771) (lf 32437673631771)) (node (lf 31339772813353) (lf 11543347244) (lf 31339772813353) (lf 31339772813353)) (node (lf 12765696388745191374874) (lf 1044959917650018318) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 17114783975) (lf 7231817313704694988822) (lf 17114783975) (lf 17114783975))) (node (node (lf 11476967587) (lf 17046683655) (lf 11476967587) (lf 11476967587)) (node (lf 69823216672815) (lf 622646) (lf 69823216672815) (lf 69823216672815)) (node (lf 107598678076771388835266596) (lf 1022420480646676518) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 16712081633) (lf 7010483408616565243930) (lf 16712081633) (lf 16712081633)))) (node (node (node (lf 1646745) (lf 3440955) (lf 972865486616985632) (lf 1646745)) (node (lf 33538393350187) (lf 16107044892) (lf 33538393350187) (lf 33538393350187)) (node (lf 59929625468997) (lf 139652339056726) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584194637) (lf 6125039685380314759180) (lf 7584194637) (lf 7584194637))) (node (node (lf 14027202705) (lf 3285391) (lf 7969930293024530235454) (lf 14027202705)) (node (lf 11215841098488869093392) (lf 1008908577555300382) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698569923) (lf 8486529217773582450784) (lf 14698569923) (lf 14698569923)) (node (lf 111830139851395718072385586) (lf 693632414114856974) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 51129505521691) (lf 94567060308012) (lf 51129505521691) (lf 51129505521691)) (node (lf 34638710399003) (lf 11677384750) (lf 34638710399003) (lf 34638710399003)) (node (lf 68725987057693) (lf 124804636835862) (lf 68725987057693) (lf 68725987057693)) (node (lf 16712114409) (lf 720658409925640214) (lf 16712114409) (lf 16712114409))) (node (node (lf 125905692565667) (lf 1026943869403299936) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624729795) (lf 1035945568885194806) (lf 13624729795) (lf 13624729795)) (node (lf 135805324288167) (lf 1022421581366280248) (lf 135805324288167) (lf 135805324288167)) (node (lf 3178761) (lf 7010609509406131847194) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 548875) (lf 3326231) (lf 6789149504627947126816) (lf 548875)) (node (lf 8486285992611741450374) (lf 136347495153692) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821735768226848774) (lf 125356808634426) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66528037642281) (lf 1022431477776384068) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 81000833945388945089052676) (lf 3457357) (lf 7010609516003201613862) (lf 81000833945388945089052676)) (node (lf 130304007577765) (lf 1035945568885194780) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448463) (lf 136354877866086) (lf 14027448463) (lf 14027448463)) (node (lf 7449927759) (lf 7010555458514021908492) (lf 7449927759) (lf 7449927759))) (node (node (lf 47832447049751) (lf 3391869) (lf 47832447049751) (lf 47832447049751)) (node (lf 12148170915) (lf 125351037075486) (lf 12148170915) (lf 12148170915)) (node (lf 14430134471) (lf 1022421578413490188) (lf 14430134471) (lf 14430134471)) (node (lf 8121131061) (lf 7010555459613533536270) (lf 8121131061) (lf 8121131061))) (node (node (lf 34636696870935) (lf 102263641702458) (lf 34636696870935) (lf 34636696870935)) (node (lf 1548349) (lf 837768490630168628) (lf 1548349) (lf 1548349)) (node (lf 53332555735073) (lf 1022408385615937568) (lf 53332555735073) (lf 53332555735073)) (node (lf 14020088513050675347516) (lf 7010609507207108591638) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 303109) (lf 3162407) (lf 7010591498306157215776) (lf 303109)) (node (lf 11879653543) (lf 1026919677798285340) (lf 11879653543) (lf 11879653543)) (node (lf 7047028805) (lf 9298167921729048674362) (lf 7047028805) (lf 7047028805)) (node (lf 9150666052579047833768) (lf 6124958620587021942796) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 96216999387275) (lf 3293529) (lf 882802290162434096) (lf 96216999387275)) (node (lf 34637904994343) (lf 1117018059967332380) (lf 34637904994343) (lf 34637904994343)) (node (lf 62128917192781) (lf 1135026961187029068) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913457) (lf 882782498953134092) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5973155865) (lf 229381) (lf 5973155865) (lf 5973155865)) (node (lf 12685090997) (lf 1144037459110920222) (lf 12685090997) (lf 12685090997)) (node (lf 15101272279) (lf 1022408384407977998) (lf 15101272279) (lf 15101272279)) (node (lf 8121147495) (lf 7674737325460087685134) (lf 8121147495) (lf 8121147495))) (node (node (lf 10625756950164884619280) (lf 15301640197) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 103916332548268) (lf 8043708256622689763380) (lf 103916332548268) (lf 103916332548268)) (node (lf 1859683) (lf 1044959918857977888) (lf 1859683) (lf 1859683)) (node (lf 17114718399) (lf 891795195766030358) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 598033) (lf 3473717) (lf 8560145022098342395936) (lf 598033)) (node (lf 3959775243) (lf 1008908577555300380) (lf 3959775243) (lf 3959775243)) (node (lf 5167996995) (lf 123159127523406) (lf 5167996995) (lf 5167996995)) (node (lf 1941675) (lf 8559964867118130970636) (lf 1941675) (lf 1941675))) (node (node (lf 3288604689) (lf 3457381) (lf 7674701321951836094524) (lf 3288604689)) (node (lf 105015105904783) (lf 12080021534) (lf 105015105904783) (lf 105015105904783)) (node (lf 1080987069898621072) (lf 8412724217184495861838) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 8892402629997261095088) (lf 7674521152677973508110) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 32437539397643) (lf 9060139038) (lf 32437539397643) (lf 32437539397643)) (node (lf 66524279136281) (lf 123156845821996) (lf 66524279136281) (lf 66524279136281)) (node (lf 14698569931) (lf 1130491477466808342) (lf 14698569931) (lf 14698569931)) (node (lf 2039929) (lf 693636812161368086) (lf 2039929) (lf 2039929))) (node (node (lf 12013887651) (lf 123151745384455) (lf 12013887651) (lf 12013887651)) (node (lf 12819316910) (lf 15033172022) (lf 12819316910) (lf 12819316910)) (node (lf 9003074085041039229124) (lf 1022431475763118118) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 139654890127584) (lf 7969714100451206758426) (lf 139654890127584) (lf 139654890127584)))) (node (node (node (lf 1006739467) (lf 3244349) (lf 8560081973902582349860) (lf 1006739467)) (node (lf 26941055082509) (lf 113254932774940) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827885064449117683724) (lf 131956025983066) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7315693613) (lf 7010483400919983849484) (lf 7315693613) (lf 7315693613))) (node (node (lf 1237139) (lf 3457393) (lf 8560262132181328658494) (lf 1237139)) (node (lf 97318524526761) (lf 1135009369000722462) (lf 97318524526761) (lf 97318524526761)) (node (lf 1777861) (lf 9298194964217533874272) (lf 1777861) (lf 1777861)) (node (lf 2007251) (lf 6789122473134578204686) (lf 2007251) (lf 2007251))) (node (node (lf 33537319477261) (lf 1008901980485435397) (lf 33537319477261) (lf 33537319477261)) (node (lf 94905178115550791936065562) (lf 8855274920576303972398) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 17114603739) (lf 1130491477735243802) (lf 17114603739) (lf 17114603739)) (node (lf 16712016089) (lf 6789149499130388987926) (lf 16712016089) (lf 16712016089))) (node (node (lf 125906229502117) (lf 1035953267681312868) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 1135026961187029046) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394278) (lf 1022435875017654328) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3293449) (lf 855768597770256410) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522845) (lf 7969741125347505913888) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 837764092583575580) (lf 1384489) (lf 1384489)) (node (lf 7896134315035445444742) (lf 138550948364346) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132506789404901) (lf 1022431477910601798) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 9664831626) (lf 3408207) (lf 7969930279830390702118) (lf 9664831626)) (node (lf 103915460010125) (lf 1080983764853276700) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714439) (lf 138554572243056) (lf 16040714439) (lf 16040714439)) (node (lf 7449731119) (lf 7010591487311040937996) (lf 7449731119) (lf 7449731119))) (node (node (lf 84023517546408279848181766) (lf 3506557) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 837768498751226002) (lf 1026933971449659422) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 16577650839) (lf 1022431474018287628) (lf 16577650839) (lf 16577650839)) (node (lf 16980582645) (lf 7010591488410552565774) (lf 16980582645) (lf 16980582645))) (node (node (lf 10551816850933027127310) (lf 622597) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 33539064438813) (lf 8264979113515059462196) (lf 33539064438813) (lf 33539064438813)) (node (lf 1585320401323098144) (lf 1022420480244023328) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 16980549821) (lf 7969840199041750106134) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 188423) (lf 3309863) (lf 828750298540867616) (lf 188423)) (node (lf 12416524453) (lf 113254932594716) (lf 12416524453) (lf 12416524453)) (node (lf 13490512069) (lf 9372080998813587701818) (lf 13490512069) (lf 13490512069)) (node (lf 892971) (lf 7674485122781442850828) (lf 892971) (lf 892971))) (node (node (lf 927820697673220230) (lf 3473755) (lf 1044931877553274928) (lf 927820697673220230)) (node (lf 34637770711055) (lf 1135033558256893980) (lf 34637770711055) (lf 34637770711055)) (node (lf 101553901350691461298454544) (lf 1135030259721961548) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13577312605488510992432) (lf 972854491500707852) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14563877015) (lf 113258757996572) (lf 14563877015) (lf 14563877015)) (node (lf 34638441930791) (lf 1117019159478976542) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101272265) (lf 1022421578547707918) (lf 15101272265) (lf 15101272265)) (node (lf 8523800663) (lf 972855591012335630) (lf 8523800663) (lf 8523800663))) (node (node (lf 15033704600) (lf 16107044869) (lf 15033704600) (lf 15033704600)) (node (lf 1564735) (lf 9371972909123995729972) (lf 1564735) (lf 1564735)) (node (lf 1892579) (lf 1022420480512458788) (lf 1892579) (lf 1892579)) (node (lf 17114833137) (lf 972859989058846742) (lf 17114833137) (lf 17114833137)))) (node (node (node (lf 1187975) (lf 3522871) (lf 8560172043696106668064) (lf 1187975)) (node (lf 11611234443) (lf 1144016568389681180) (lf 11611234443) (lf 11611234443)) (node (lf 14698537163) (lf 139651802185806) (lf 14698537163) (lf 14698537163)) (node (lf 1859787) (lf 6789095450437302304780) (lf 1859787) (lf 1859787))) (node (node (lf 10805715087) (lf 3457383) (lf 882808887232200764) (lf 10805715087)) (node (lf 7010555477762724118670) (lf 117653515976734) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6107586579) (lf 9372062995410194464846) (lf 6107586579) (lf 6107586579)) (node (lf 958515) (lf 5903651735997144842254) (lf 958515) (lf 958515))) (node (node (lf 120409073868947) (lf 1105950) (lf 120409073868947) (lf 120409073868947)) (node (lf 11511308765289616048152) (lf 138550008840236) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332555817037) (lf 1022418280549646358) (lf 53332555817037) (lf 53332555817037)) (node (lf 13872496543863466033208) (lf 6493974572352735019030) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 55528894275619) (lf 131950455947340) (lf 55528894275619) (lf 55528894275619)) (node (lf 17047216302) (lf 16912449590) (lf 17047216302) (lf 17047216302)) (node (lf 1892455) (lf 1022418282294476848) (lf 1892455) (lf 1892455)) (node (lf 3195139) (lf 738675007458410522) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10403029131) (lf 3195205) (lf 7674701308757696561188) (lf 10403029131)) (node (lf 90673421238059478307651620) (lf 126450682920988) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1695823) (lf 125359358771296) (lf 1695823) (lf 1695823)) (node (lf 16175177957) (lf 7969714092754625363980) (lf 16175177957) (lf 16175177957))) (node (node (lf 10403111059) (lf 3424627) (lf 8560226107782356140102) (lf 10403111059)) (node (lf 132503030849681) (lf 14362001438) (lf 132503030849681) (lf 132503030849681)) (node (lf 1761367) (lf 9372026979807314968678) (lf 1761367) (lf 1761367)) (node (lf 2023635) (lf 7305631307199385174030) (lf 2023635) (lf 2023635))) (node (node (lf 10478020867438799962124) (lf 98965106819124) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 105016045559963) (lf 119858445107246) (lf 105016045559963) (lf 105016045559963)) (node (lf 14698602703) (lf 1022418280818081818) (lf 14698602703) (lf 14698602703)) (node (lf 1024123) (lf 747680007689912342) (lf 1024123) (lf 1024123))) (node (node (lf 1026919682631049378) (lf 1144050653854679160) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 11953832472922519257092) (lf 1144037459110920246) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 62129454243941) (lf 1022424880169648188) (lf 62129454243941) (lf 62129454243941)) (node (lf 3244301) (lf 8560181047596826542106) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204363) (lf 3178785) (lf 6936768493214165762080) (lf 1204363)) (node (lf 7046766631) (lf 1116987273641295900) (lf 7046766631) (lf 7046766631)) (node (lf 8486466157489704943750) (lf 1080966172667117626) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835915945) (lf 1022435876628267088) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1171471) (lf 3211601) (lf 7010591507102250238000) (lf 1171471)) (node (lf 8707709976289488486564) (lf 1026943867054456860) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1712209) (lf 139654889193596) (lf 1712209) (lf 1712209)) (node (lf 16175194287) (lf 7010609501709550452748) (lf 16175194287) (lf 16175194287))) (node (node (lf 117657945956486) (lf 3408255) (lf 117657945956486) (lf 117657945956486)) (node (lf 93091568025198314593337380) (lf 1117010363385823262) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 66526963769431) (lf 1044959917515800588) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980549861) (lf 7674692289463813898254) (lf 16980549861) (lf 16980549861))) (node (node (lf 18144022470681) (lf 14362001413) (lf 18144022470681) (lf 18144022470681)) (node (lf 68723570810925) (lf 117659824472116) (lf 68723570810925) (lf 68723570810925)) (node (lf 1843417) (lf 1022424878290599968) (lf 1843417) (lf 1843417)) (node (lf 1720444884832141422) (lf 7674701301061115166742) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1237127) (lf 3522863) (lf 7969840204539308245024) (lf 1237127)) (node (lf 15637881001) (lf 125351036895260) (lf 15637881001) (lf 15637881001)) (node (lf 14027399365) (lf 15033172044) (lf 14027399365) (lf 14027399365)) (node (lf 909355) (lf 6051207673089068548108) (lf 909355) (lf 909355))) (node (node (lf 1187857) (lf 3375457) (lf 8560145035292481929272) (lf 1187857)) (node (lf 97318524510351) (lf 1135043453861691420) (lf 97318524510351) (lf 97318524510351)) (node (lf 132505178595473) (lf 1117018059967332428) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175194289) (lf 6051207674188580175886) (lf 16175194289) (lf 16175194289))) (node (node (lf 12416458905) (lf 136347495137285) (lf 12416458905) (lf 12416458905)) (node (lf 93696104730989123407855654) (lf 98967589650476) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9150593986187843141784) (lf 1022431474152505358) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 7986667575) (lf 6493947550754970746902) (lf 7986667575) (lf 7986667575))) (node (node (lf 1335331) (lf 16644104312) (lf 1335331) (lf 1335331)) (node (lf 34638576082975) (lf 1008908577555300406) (lf 34638576082975) (lf 34638576082975)) (node (lf 57731139018789) (lf 1022435873675477028) (lf 57731139018789) (lf 57731139018789)) (node (lf 17114734817) (lf 6125039693076896153626) (lf 17114734817) (lf 17114734817)))) (node (node (node (lf 1253521) (lf 3277113) (lf 8560181050895361425440) (lf 1253521)) (node (lf 12550758563) (lf 14630469660) (lf 12550758563) (lf 12550758563)) (node (lf 981897982089117834) (lf 126458199326806) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 9224444023323630321834) (lf 7969687071156861091852) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11879456909) (lf 3359083) (lf 972880879779774524) (lf 11879456909)) (node (lf 8781505959783715618958) (lf 136347495350302) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728659) (lf 8855446081551400173658) (lf 1728659) (lf 1728659)) (node (lf 974899) (lf 7010456380421731205134) (lf 974899) (lf 974899))) (node (node (lf 119859250946194) (lf 126452897726494) (lf 119859250946194) (lf 119859250946194)) (node (lf 136351858458776) (lf 1135001672419475500) (lf 136351858458776) (lf 136351858458776)) (node (lf 51133398229021) (lf 1022424877619511318) (lf 51133398229021) (lf 51133398229021)) (node (lf 16712130777) (lf 7231844335302459260950) (lf 16712130777) (lf 16712130777))) (node (node (lf 88255274378863047984037892) (lf 963883579015348302) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5033746499) (lf 125351037075510) (lf 5033746499) (lf 5033746499)) (node (lf 108203214782563297027211302) (lf 1022431476434206768) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3416479) (lf 792718202986954778) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11476787339) (lf 3342661) (lf 6936768496512700645414) (lf 11476787339)) (node (lf 97318390292645) (lf 981897974504865820) (lf 97318390292645) (lf 97318390292645)) (node (lf 12322920480632667160590) (lf 138553498501216) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 15906676909) (lf 7231862344203410636812) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161240211) (lf 3375481) (lf 1044949469739319376) (lf 14161240211)) (node (lf 1080961229026328720) (lf 15435874334) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12618104419557713788950) (lf 1130488178260787212) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2056371) (lf 8560009904213916385294) (lf 2056371) (lf 2056371))) (node (node (lf 10478164998020239958028) (lf 442375) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 105015911276699) (lf 138550143057966) (lf 105015911276699) (lf 105015911276699)) (node (lf 123159933796558) (lf 1022424877887946778) (lf 123159933796558) (lf 123159933796558)) (node (lf 2072827) (lf 7969786155846221561878) (lf 2072827) (lf 2072827))) (node (node (lf 88858040197222780681601030) (lf 245788) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15369576645) (lf 1144040757645852726) (lf 15369576645) (lf 15369576645)) (node (lf 66528037642343) (lf 138001326506044) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162383) (lf 8560262112390119358490) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 548869) (lf 3227927) (lf 738678305993293856) (lf 548869)) (node (lf 127005338443943) (lf 125351036698652) (lf 127005338443943) (lf 127005338443943)) (node (lf 98530627489893313900199942) (lf 117660227125306) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500738633) (lf 124807321190462) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1155085) (lf 3342663) (lf 7674674288259443916838) (lf 1155085)) (node (lf 103915460059277) (lf 1117005965339246620) (lf 103915460059277) (lf 103915460059277)) (node (lf 131405666967751) (lf 138553766936676) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584211023) (lf 747674510131773452) (lf 7584211023) (lf 7584211023))) (node (node (lf 1237015) (lf 3187075) (lf 1237015) (lf 1237015)) (node (lf 3959857203) (lf 113254932774942) (lf 3959857203) (lf 3959857203)) (node (lf 16577667287) (lf 1022413881831981068) (lf 16577667287) (lf 16577667287)) (node (lf 2007157) (lf 7674593210272011567118) (lf 2007157) (lf 2007157))) (node (node (lf 34636831121431) (lf 139647037456438) (lf 34636831121431) (lf 34636831121431)) (node (lf 9224227824150619963546) (lf 8855446057362144362542) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843297) (lf 137999044804634) (lf 1843297) (lf 1843297)) (node (lf 68727329366109) (lf 7969822184643240591382) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1597603) (lf 3195173) (lf 792721501521838112) (lf 1597603)) (node (lf 7046832169) (lf 837768490630152220) (lf 7046832169) (lf 7046832169)) (node (lf 7047028807) (lf 8855419042361449857082) (lf 7047028807) (lf 7047028807)) (node (lf 9150666052579048063144) (lf 127558583386204) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 81605370651179753903570950) (lf 3211609) (lf 846773493143404592) (lf 81605370651179753903570950)) (node (lf 1433647) (lf 1144037459110920220) (lf 1433647) (lf 1433647)) (node (lf 62127843434569) (lf 1135020364117164108) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114718383) (lf 846753701934104588) (lf 17114718383) (lf 17114718383))) (node (node (lf 5972893719) (lf 9059942428) (lf 5972893719) (lf 5972893719)) (node (lf 12685058227) (lf 1026943867054456862) (lf 12685058227) (lf 12685058227)) (node (lf 12691900403601495359512) (lf 1022405085873045518) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2007221) (lf 855762000700489742) (lf 2007221) (lf 2007221))) (node (node (lf 10625473221738958618640) (lf 15033171973) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 139100906021045) (lf 136351522422836) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101272273) (lf 1022435873407041568) (lf 15101272273) (lf 15101272273)) (node (lf 2089207) (lf 882787996511272982) (lf 2089207) (lf 2089207)))) (node (node (node (lf 598021) (lf 3309873) (lf 7674701306558673305632) (lf 598021)) (node (lf 3020251147) (lf 139646432886812) (lf 3020251147) (lf 3020251147)) (node (lf 15638143177) (lf 16912449612) (lf 15638143177) (lf 15638143177)) (node (lf 1958125) (lf 7305586270103599759372) (lf 1958125) (lf 1958125))) (node (node (lf 2214731789) (lf 3375461) (lf 8560226100085774745656) (lf 2214731789)) (node (lf 131404458762415) (lf 95662612267038) (lf 131404458762415) (lf 131404458762415)) (node (lf 1080978823360086160) (lf 1144052852273938508) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16175145137) (lf 7010438366023221690382) (lf 16175145137) (lf 16175145137))) (node (node (lf 50029859676187) (lf 94567060045854) (lf 50029859676187) (lf 50029859676187)) (node (lf 31339772813337) (lf 113261241024556) (lf 31339772813337) (lf 31339772813337)) (node (lf 12765696388745191309338) (lf 1022401787874983958) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 17114783959) (lf 7305604289999667413014) (lf 17114783959) (lf 17114783959))) (node (node (lf 12013838499) (lf 17046757502) (lf 12013838499) (lf 12013838499)) (node (lf 69823216672799) (lf 13825065014) (lf 69823216672799) (lf 69823216672799)) (node (lf 130307766132933) (lf 1022421580158320678) (lf 130307766132933) (lf 130307766132933)) (node (lf 1144052860462170336) (lf 7231844337501482516506) (lf 1144052860462170336) (lf 1144052860462170336)))) (node (node (node (lf 1646761) (lf 3473723) (lf 8560262115688654241824) (lf 1646761)) (node (lf 33538124898341) (lf 16643981340) (lf 33538124898341) (lf 33538124898341)) (node (lf 51132458639373) (lf 123159932829786) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584194605) (lf 6493974566855176880140) (lf 7584194605) (lf 7584194605))) (node (node (lf 7674638256168252850316) (lf 3375473) (lf 936853182272372798) (lf 7674638256168252850316)) (node (lf 91882494582086001678942224) (lf 1026922976333217822) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14698569875) (lf 8855464099248444571744) (lf 14698569875) (lf 14698569875)) (node (lf 2023669) (lf 8559982882616152113166) (lf 2023669) (lf 2023669))) (node (node (lf 33537051025421) (lf 1008900883591462956) (lf 33537051025421) (lf 33537051025421)) (node (lf 94905178124558541550665770) (lf 95662612332590) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718491165) (lf 137998776369174) (lf 68725718491165) (lf 68725718491165)) (node (lf 16712114393) (lf 8560009908611962896406) (lf 16712114393) (lf 16712114393))) (node (node (lf 125906229436579) (lf 1035951068658057312) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161600707) (lf 1117010363385823286) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 1022424879901212728) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211529) (lf 846761398515499034) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 286739) (lf 3244315) (lf 6936723457217891975200) (lf 286739)) (node (lf 1035920284480454790) (lf 138546786844700) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 118211393151171) (lf 126456320278586) (lf 118211393151171) (lf 118211393151171)) (node (lf 108807751456828358694338600) (lf 1022435875822960708) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 81000834017446539126980612) (lf 3490125) (lf 846767995585265702) (lf 81000834017446539126980612)) (node (lf 103915728511117) (lf 1117010363385823260) (lf 103915728511117) (lf 103915728511117)) (node (lf 131405666967695) (lf 138553901154406) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449927727) (lf 7231916387398939181068) (lf 7449927727) (lf 7449927727))) (node (node (lf 84022336846697872777953286) (lf 3416479) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12148170899) (lf 131948912148510) (lf 12148170899) (lf 12148170899)) (node (lf 14430134423) (lf 1022424876948422668) (lf 14430134423) (lf 14430134423)) (node (lf 8389566565) (lf 7674638246268285353998) (lf 8389566565) (lf 8389566565))) (node (node (lf 34636696870927) (lf 927843783054671877) (lf 34636696870927) (lf 34636696870927)) (node (lf 33539064504365) (lf 12080037940) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332287299617) (lf 1022413883174158368) (lf 53332287299617) (lf 53332287299617)) (node (lf 14020088513050675216444) (lf 7231970436092025864214) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 565253) (lf 3211559) (lf 7305739403486046912544) (lf 565253)) (node (lf 12416524455) (lf 1080962874132037660) (lf 12416524455) (lf 12416524455)) (node (lf 5973352521) (lf 9371954898024021098554) (lf 5973352521) (lf 5973352521)) (node (lf 9150666052578913616040) (lf 6493893502061884063756) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 113811198713999) (lf 3359067) (lf 7969930285327948841008) (lf 113811198713999)) (node (lf 26941189316623) (lf 1135032458745249820) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843418129) (lf 1026943867054456908) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856716849) (lf 891789698207891468) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1253527) (lf 1105948) (lf 1253527) (lf 1253527)) (node (lf 12416622757) (lf 1035953265466703902) (lf 12416622757) (lf 12416622757)) (node (lf 14564384969) (lf 1022413881966198798) (lf 14564384969) (lf 14564384969)) (node (lf 8121147479) (lf 891790797719519246) (lf 8121147479) (lf 8121147479))) (node (node (lf 10625756950164750401552) (lf 15301640199) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 138551150198964) (lf 8855364995867386429492) (lf 138551150198964) (lf 138551150198964)) (node (lf 827491) (lf 1022408385884373028) (lf 827491) (lf 827491)) (node (lf 2089151) (lf 7969930271034297679894) (lf 2089151) (lf 2089151)))) (node (node (node (lf 598041) (lf 3408183) (lf 7674728328156437577760) (lf 598041)) (node (lf 11745468587) (lf 1026922976333217820) (lf 11745468587) (lf 11745468587)) (node (lf 6107537483) (lf 131955220676686) (lf 6107537483) (lf 6107537483)) (node (lf 1958115) (lf 5903651734897633214476) (lf 1958115) (lf 1958115))) (node (node (lf 5436088337) (lf 3506533) (lf 855787289467928636) (lf 5436088337)) (node (lf 105015105872015) (lf 1080962874132037662) (lf 105015105872015) (lf 105015105872015)) (node (lf 1728595) (lf 8855464089352839921742) (lf 1728595) (lf 1728595)) (node (lf 974965) (lf 7969669057857863204878) (lf 974965) (lf 974965))) (node (node (lf 50031738724379) (lf 102263641554974) (lf 50031738724379) (lf 50031738724379)) (node (lf 11511025036863824265240) (lf 125355869110316) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14698569883) (lf 1022407285433204758) (lf 14698569883) (lf 14698569883)) (node (lf 66527500640313) (lf 8559982887014198624278) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 8338730055520019054755) (lf 123154362794060) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 139650796044462) (lf 15301640246) (lf 139650796044462) (lf 139650796044462)) (node (lf 9003074085041039229092) (lf 1022435873809694758) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 139654621692128) (lf 720660608948895770) (lf 139654621692128) (lf 139654621692128)))) (node (node (node (lf 1812045835) (lf 3277117) (lf 828752497564123172) (lf 1812045835)) (node (lf 33538393350157) (lf 119852807847964) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344827939109294114947084) (lf 136354072559706) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389501005) (lf 7231844329804901122060) (lf 8389501005) (lf 8389501005))) (node (node (lf 1269907) (lf 3482023) (lf 1044939574134669374) (lf 1269907)) (node (lf 97318524526737) (lf 1144016568389681182) (lf 97318524526737) (lf 97318524526737)) (node (lf 2007257) (lf 9372081019704308629600) (lf 2007257) (lf 2007257)) (node (lf 2007219) (lf 6936696425724523053070) (lf 2007219) (lf 2007219))) (node (node (lf 51129505521677) (lf 1008901983103090734) (lf 51129505521677) (lf 51129505521677)) (node (lf 94905178124557991190806554) (lf 11677564974) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101255887) (lf 1022407285701640218) (lf 15101255887) (lf 15101255887)) (node (lf 16712016057) (lf 6936723451720333836310) (lf 16712016057) (lf 16712016057))) (node (node (lf 810742502202319010) (lf 1144039658738401380) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 55530236715075) (lf 1026943867054456886) (lf 55530236715075) (lf 55530236715075)) (node (lf 8781695141208057757862) (lf 124806918537272) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3326217) (lf 8560145018799807512602) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138823) (lf 3359007) (lf 747685505248051232) (lf 1138823)) (node (lf 2751782949) (lf 11543085084) (lf 2751782949) (lf 2751782949)) (node (lf 8486430125394151096454) (lf 139650460008506) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835916005) (lf 1022435875957178438) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 94567664820362) (lf 3440975) (lf 936839988132839462) (lf 94567664820362)) (node (lf 130304812884133) (lf 1117012562409111580) (lf 130304812884133) (lf 130304812884133)) (node (lf 13893165199) (lf 139654083887216) (lf 13893165199) (lf 13893165199)) (node (lf 16175194343) (lf 7674674273965792755724) (lf 16175194343) (lf 16175194343))) (node (node (lf 83573018345606) (lf 3539325) (lf 83573018345606) (lf 83573018345606)) (node (lf 1482805) (lf 1080977167783411742) (lf 1482805) (lf 1482805)) (node (lf 9076770979996205891734) (lf 1022435872064864268) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712114405) (lf 828740402936217614) (lf 16712114405) (lf 16712114405))) (node (node (lf 10551816850933027094542) (lf 1105996) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 68723570860077) (lf 9371783757939645825076) (lf 68723570860077) (lf 68723570860077)) (node (lf 1585320401323032608) (lf 1130506871300915232) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 16980484285) (lf 846759199492243478) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 319495) (lf 3326247) (lf 8560118000500578123808) (lf 319495)) (node (lf 15637749925) (lf 117653515976732) (lf 15637749925) (lf 15637749925)) (node (lf 14027399367) (lf 13825065036) (lf 14027399367) (lf 14027399367)) (node (lf 909411) (lf 639588119074684940) (lf 909411) (lf 909411))) (node (node (lf 7600842263877932630150) (lf 3490139) (lf 7010609525898806263864) (lf 7600842263877932630150)) (node (lf 91277957943850287122169894) (lf 1117024657037197340) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 101553901350691461164236816) (lf 1144037459110920268) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13577312605488510795824) (lf 1044912086343974924) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1319065) (lf 119855827861532) (lf 1319065) (lf 1319065)) (node (lf 34638441930775) (lf 1144046255204073502) (lf 34638441930775) (lf 34638441930775)) (node (lf 16711950553) (lf 1022424877082640398) (lf 16711950553) (lf 16711950553)) (node (lf 8523800631) (lf 5903651740395191353366) (lf 8523800631) (lf 8523800631))) (node (node (lf 15033704592) (lf 16107044871) (lf 15033704592) (lf 15033704592)) (node (lf 34638576148527) (lf 9371981916323250487348) (lf 34638576148527) (lf 34638576148527)) (node (lf 1859779) (lf 1022424878559035428) (lf 1859779) (lf 1859779)) (node (lf 17114833121) (lf 8560262110191096102934) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 1253511) (lf 3178809) (lf 7674737335355692335136) (lf 1253511)) (node (lf 11745452195) (lf 622620) (lf 11745452195) (lf 11745452195)) (node (lf 13893197963) (lf 119861129461846) (lf 13893197963) (lf 13893197963)) (node (lf 1859755) (lf 6936669403027247153164) (lf 1859755) (lf 1859755))) (node (node (lf 11879456911) (lf 3211625) (lf 891816086486958140) (lf 11879456911)) (node (lf 8781505959783715651750) (lf 123151745204254) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1761491) (lf 9298140915524447191126) (lf 1761491) (lf 1761491)) (node (lf 1007735) (lf 6493947546356924235790) (lf 1007735) (lf 1007735))) (node (node (lf 120409073868939) (lf 9060319262) (lf 120409073868939) (lf 120409073868939)) (node (lf 136901614280873) (lf 139649520484396) (lf 136901614280873) (lf 136901614280873)) (node (lf 68725987057755) (lf 1022420479572934678) (lf 68725987057755) (lf 68725987057755)) (node (lf 113643491687329514818043960) (lf 6789122477532624715798) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 55528357437477) (lf 136348502523980) (lf 55528357437477) (lf 55528357437477)) (node (lf 139650796044462) (lf 17046683702) (lf 139650796044462) (lf 139650796044462)) (node (lf 57731273252903) (lf 1022420481317765168) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227907) (lf 7010510430214329516058) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11476770955) (lf 3227973) (lf 855774095328395300) (lf 11476770955)) (node (lf 90673421238059478307651596) (lf 131948912148508) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535523106831) (lf 126458870415456) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980517101) (lf 720652912367501324) (lf 16980517101) (lf 16980517101))) (node (node (lf 12013723795) (lf 3506547) (lf 8560262136579375169606) (lf 12013723795)) (node (lf 132503030833297) (lf 14630469662) (lf 132503030833297) (lf 132503030833297)) (node (lf 48934106587159) (lf 1022395190134030348) (lf 48934106587159) (lf 48934106587159)) (node (lf 2023603) (lf 7674566188674247294990) (lf 2023603) (lf 2023603))) (node (node (lf 10478164998020239958042) (lf 927840488345157684) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 103916399648939) (lf 123156980039726) (lf 103916399648939) (lf 103916399648939)) (node (lf 17114554583) (lf 1022420479841370138) (lf 17114554583) (lf 17114554583)) (node (lf 1040507) (lf 6789194535126662774806) (lf 1040507) (lf 1040507))) (node (node (lf 1026919682631073957) (lf 95660598870044) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 11953940559313576148996) (lf 1035953265466703926) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66527500755045) (lf 1022425979681292348) (lf 66527500755045) (lf 66527500755045)) (node (lf 3260685) (lf 7969930273233320935450) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1335435) (lf 3211553) (lf 7010555469509138186272) (lf 1335435)) (node (lf 3288670245) (lf 1135001672419213340) (lf 3288670245) (lf 3288670245)) (node (lf 1646665) (lf 8043708259921224646714) (lf 1646665) (lf 1646665)) (node (lf 136905372803301) (lf 124808529150032) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 43432789811215) (lf 3244369) (lf 828759094633889840) (lf 43432789811215)) (node (lf 8707655931444491223180) (lf 1035951066443415580) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535523156041) (lf 981897974504865868) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114718439) (lf 7231970430594467725324) (lf 17114718439) (lf 17114718439))) (node (node (lf 117657878806662) (lf 3441023) (lf 117657878806662) (lf 117657878806662)) (node (lf 11363716799950966136882) (lf 1144031961552699422) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 53332287348761) (lf 1022399588314824718) (lf 53332287348761) (lf 53332287348761)) (node (lf 2072821) (lf 7969840194643703595022) (lf 2072821) (lf 2072821))) (node (node (lf 18144022470673) (lf 14362402902) (lf 18144022470673) (lf 18144022470673)) (node (lf 68723570810909) (lf 119858847760436) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101272225) (lf 1022425977802244128) (lf 15101272225) (lf 15101272225)) (node (lf 14093884496544902529086) (lf 7969849206241004863510) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1368199) (lf 3178801) (lf 846764697050382368) (lf 1368199)) (node (lf 1400875) (lf 126450682740764) (lf 1400875) (lf 1400875)) (node (lf 14564270277) (lf 15301640268) (lf 14564270277) (lf 14564270277)) (node (lf 811083) (lf 6124994649384040972300) (lf 811083) (lf 811083))) (node (node (lf 1140973581) (lf 3408225) (lf 882806688208945208) (lf 1140973581)) (node (lf 105015240155303) (lf 1144052852273938460) (lf 105015240155303) (lf 105015240155303)) (node (lf 132506252353737) (lf 1080990361923141708) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175177961) (lf 6124994650483552600078) (lf 16175177961) (lf 16175177961))) (node (node (lf 14563942553) (lf 136347495137287) (lf 14563942553) (lf 14563942553)) (node (lf 93696104730989123407855638) (lf 7600869300864496861228) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1794139) (lf 1022435872199081998) (lf 1794139) (lf 1794139)) (node (lf 17114800375) (lf 6789095455934860443670) (lf 17114800375) (lf 17114800375))) (node (node (lf 2617548835) (lf 16912449541) (lf 2617548835) (lf 2617548835)) (node (lf 69823216705583) (lf 1026922976333217846) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678076773038304280644) (lf 124805576359972) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 16980582641) (lf 6493974574551758274586) (lf 16980582641) (lf 16980582641)))) (node (node (node (lf 1384593) (lf 3309881) (lf 7969930276531855818784) (lf 1384593)) (node (lf 12550758539) (lf 15033171996) (lf 12550758539) (lf 12550758539)) (node (lf 51132727140421) (lf 131955757547606) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941613) (lf 693631314603229196) (lf 1941613) (lf 1941613))) (node (node (lf 14026940557) (lf 3391851) (lf 1044938474623041596) (lf 14026940557)) (node (lf 8781505959233624260750) (lf 12482723870) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14698602707) (lf 9298167939321234718810) (lf 14698602707) (lf 14698602707)) (node (lf 811091) (lf 7231817309306648477710) (lf 811091) (lf 811091))) (node (node (lf 119859250946186) (lf 136348502523934) (lf 119859250946186) (lf 119859250946186)) (node (lf 136351858360472) (lf 9298086849239174463532) (lf 136351858360472) (lf 136351858360472)) (node (lf 68725718605853) (lf 1022425977131155478) (lf 68725718605853) (lf 68725718605853)) (node (lf 16712130745) (lf 7305631311597431685142) (lf 16712130745) (lf 16712130745))) (node (node (lf 88255274414891845003001860) (lf 1144027564110495822) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5570617411) (lf 138546787221558) (lf 5570617411) (lf 5570617411)) (node (lf 131407277777095) (lf 124806381666352) (lf 131407277777095) (lf 131407277777095)) (node (lf 3514795) (lf 7010591495007622332442) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13624270987) (lf 3162439) (lf 792724800056721446) (lf 13624270987)) (node (lf 103915728511147) (lf 1008919572671741980) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912858300615) (lf 139653010145376) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980484269) (lf 7305649320498383061004) (lf 16980484269) (lf 16980484269))) (node (node (lf 1253523) (lf 3408249) (lf 1044953867785830488) (lf 1253523)) (node (lf 1080961229026295952) (lf 16107044894) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 12618104419007622332438) (lf 1022405085738827788) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1859795) (lf 6936714440123032567822) (lf 1859795) (lf 1859795))) (node (node (lf 18144022454295) (lf 1105974) (lf 18144022454295) (lf 18144022454295)) (node (lf 105015911211163) (lf 139649654702126) (lf 105015911211163) (lf 105015911211163)) (node (lf 139653010899158) (lf 1022425977399590938) (lf 139653010899158) (lf 139653010899158)) (node (lf 2089211) (lf 792716003963699222) (lf 2089211) (lf 2089211))) (node (node (lf 88859811084653856798556166) (lf 5100519452) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125357748953282) (lf 1135043453861691446) (lf 125357748953282) (lf 125357748953282)) (node (lf 62129454243913) (lf 1044959920737026108) (lf 62129454243913) (lf 62129454243913)) (node (lf 3211535) (lf 1044919782925369370) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 155659) (lf 3277079) (lf 8560027928508030550048) (lf 155659)) (node (lf 127005338427555) (lf 126450682544156) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217785703672605851654) (lf 119859250413626) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500738601) (lf 1044959920871243838) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 42334217805837) (lf 3375437) (lf 828753597075750950) (lf 42334217805837)) (node (lf 103915728511141) (lf 1135020364117164060) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912858267791) (lf 139653278580836) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584210991) (lf 6789194529629104635916) (lf 7584210991) (lf 7584210991))) (node (node (lf 47830836387863) (lf 3219847) (lf 47830836387863) (lf 47830836387863)) (node (lf 3959873587) (lf 119852807847966) (lf 3959873587) (lf 3959873587)) (node (lf 14564384919) (lf 1022418279878557708) (lf 14564384919) (lf 14564384919)) (node (lf 8389599349) (lf 747675609643401230) (lf 8389599349) (lf 8389599349))) (node (node (lf 34636831121423) (lf 12482723845) (lf 34636831121423) (lf 34636831121423)) (node (lf 9224218816401005428890) (lf 9298167915131978907694) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332555800657) (lf 1044959918455324698) (lf 53332555800657) (lf 53332555800657)) (node (lf 68727329366077) (lf 828744800982728726) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 873787397950750854) (lf 3227941) (lf 8560081971703559094304) (lf 873787397950750854)) (node (lf 7046897705) (lf 12080021532) (lf 7046897705) (lf 7046897705)) (node (lf 5436416069) (lf 9298140900131284402234) (lf 5436416069) (lf 5436416069)) (node (lf 8855486620552901755048) (lf 5682236762817187397644) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 81605370723237347941498886) (lf 3227993) (lf 855780692398161968) (lf 81605370723237347941498886)) (node (lf 26941189349415) (lf 1035953265466703900) (lf 26941189349415) (lf 26941189349415)) (node (lf 62128917192783) (lf 1008926169741606988) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040714415) (lf 8560136003903971360780) (lf 16040714415) (lf 16040714415))) (node (node (lf 3825475609) (lf 9060139036) (lf 3825475609) (lf 3825475609)) (node (lf 12148170917) (lf 1080987063388209182) (lf 12148170917) (lf 12148170917)) (node (lf 103972048137830297584074776) (lf 1130491476929937422) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2023543) (lf 8560145012202737745934) (lf 2023543) (lf 2023543))) (node (node (lf 87046200935750735069642768) (lf 15033171975) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 139100906021037) (lf 138550545711156) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101272225) (lf 124805307924512) (lf 15101272225) (lf 15101272225)) (node (lf 17114783935) (lf 7674737329858134196246) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 204817) (lf 3375413) (lf 7969849211738563002400) (lf 204817)) (node (lf 3959808043) (lf 12482723868) (lf 3959808043) (lf 3959808043)) (node (lf 1663051) (lf 17046683724) (lf 1663051) (lf 1663051)) (node (lf 1941731) (lf 7674521151578461880332) (lf 1941731) (lf 1941731))) (node (node (lf 3288473613) (lf 3391845) (lf 972878680756518968) (lf 3288473613)) (node (lf 131403519221903) (lf 1008901980485435422) (lf 131403519221903) (lf 131403519221903)) (node (lf 1080987069898670224) (lf 9298140911126400680014) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132506789224625) (lf 7231799294908138962958) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 32437539397651) (lf 95666571690014) (lf 32437539397651) (lf 32437539397651)) (node (lf 66524279136309) (lf 117659287601196) (lf 66524279136309) (lf 66524279136309)) (node (lf 104576584816600607743361050) (lf 1130488178931875862) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 16577781975) (lf 7674539171474529533974) (lf 16577781975) (lf 16577781975))) (node (node (lf 11476983971) (lf 113258757996620) (lf 11476983971) (lf 11476983971)) (node (lf 69823216607263) (lf 14362001462) (lf 69823216607263) (lf 69823216607263)) (node (lf 130307766132901) (lf 1022424878693253158) (lf 130307766132901) (lf 130307766132901)) (node (lf 139654890193136) (lf 7305631313796454940698) (lf 139654890193136) (lf 139654890193136)))) (node (node (node (lf 900812294652559494) (lf 3506491) (lf 1044923081460252704) (lf 900812294652559494)) (node (lf 33538124898317) (lf 16912449564) (lf 33538124898317) (lf 33538124898317)) (node (lf 100344827939109294114947140) (lf 125358956118106) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389501029) (lf 6789122472035066576908) (lf 8389501029) (lf 8389501029))) (node (node (lf 1204243) (lf 3408241) (lf 8560226103384309628990) (lf 1204243)) (node (lf 11216124826914795094032) (lf 1080966172666970142) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1777875) (lf 9298185957018279116896) (lf 1777875) (lf 1777875)) (node (lf 2056437) (lf 6125039686479826386958) (lf 2056437) (lf 2056437))) (node (node (lf 51129237069837) (lf 1144008872412823596) (lf 51129237069837) (lf 51129237069837)) (node (lf 94905178124558541550665754) (lf 1135002771930923054) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101288663) (lf 1044959918186889238) (lf 15101288663) (lf 15101288663)) (node (lf 16712114361) (lf 6936714444521079078934) (lf 16712114361) (lf 16712114361))) (node (node (lf 99517413531813) (lf 1144037459110920197) (lf 99517413531813) (lf 99517413531813)) (node (lf 14161633475) (lf 1135024762163740726) (lf 14161633475) (lf 14161633475)) (node (lf 131407143297191) (lf 936849884207251512) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227913) (lf 7674701303260138422298) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548883) (lf 3391773) (lf 7010510433512864399392) (lf 548883)) (node (lf 1035923583082487942) (lf 139646432690204) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 127007486173379) (lf 131953878499386) (lf 127007486173379) (lf 127007486173379)) (node (lf 108807751488355205487591464) (lf 124807723843652) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 81000834017453136398098436) (lf 3539277) (lf 7674701309857208188966) (lf 81000834017453136398098436)) (node (lf 130304812916909) (lf 1008926169741606940) (lf 130304812916909) (lf 130304812916909)) (node (lf 13893198023) (lf 139653412798566) (lf 13893198023) (lf 13893198023)) (node (lf 8523735119) (lf 7674638245168773726220) (lf 8523735119) (lf 8523735119))) (node (node (lf 84023517438318590189256710) (lf 3441021) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550824099) (lf 138546787221534) (lf 12550824099) (lf 12550824099)) (node (lf 16577650887) (lf 1022425976460066828) (lf 16577650887) (lf 16577650887)) (node (lf 8389566517) (lf 792711605917188110) (lf 8389566517) (lf 8389566517))) (node (node (lf 34636696838159) (lf 927843786880041018) (lf 34636696838159) (lf 34636696838159)) (node (lf 33539064504349) (lf 1144013269854765108) (lf 33539064504349) (lf 33539064504349)) (node (lf 1585320401323098192) (lf 828750299010629664) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 14020088513050138345532) (lf 7305757412386998288406) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1105927) (lf 3227943) (lf 7674674284960909033504) (lf 1105927)) (node (lf 15637749927) (lf 442396) (lf 15637749927) (lf 15637749927)) (node (lf 7047094345) (lf 8855464078357723643962) (lf 7047094345) (lf 7047094345)) (node (lf 909421) (lf 6936615359831718608908) (lf 909421) (lf 909421))) (node (node (lf 113811198697611) (lf 3391835) (lf 936845485690978352) (lf 113811198697611)) (node (lf 34637904994319) (lf 1080990361923141660) (lf 34637904994319) (lf 34637904994319)) (node (lf 101553310987325458780586000) (lf 1035951066443415628) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 62129454063665) (lf 7969930265536739541004) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10805780631) (lf 5100503047) (lf 10805780631) (lf 10805780631)) (node (lf 12685058213) (lf 1117018059967332382) (lf 12685058213) (lf 12685058213)) (node (lf 16711885015) (lf 1022418280012775438) (lf 16711885015) (lf 16711885015)) (node (lf 8121147447) (lf 7969930266636251168782) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805772432) (lf 15435874309) (lf 10805772432) (lf 10805772432)) (node (lf 138551150198956) (lf 9298086853637220974644) (lf 138551150198956) (lf 138551150198956)) (node (lf 843875) (lf 1022413883442593828) (lf 843875) (lf 843875)) (node (lf 17114783935) (lf 936831192039817238) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 598057) (lf 3424567) (lf 7969876233336327274528) (lf 598057)) (node (lf 11611234467) (lf 1080966172666970140) (lf 11611234467) (lf 11611234467)) (node (lf 6107553867) (lf 136353267253326) (lf 6107553867) (lf 6107553867)) (node (lf 1958091) (lf 6125012663782550487052) (lf 1958091) (lf 1958091))) (node (node (lf 5436219409) (lf 3359079) (lf 8560145037491505184828) (lf 5436219409)) (node (lf 131403384938639) (lf 442398) (lf 131403384938639) (lf 131403384938639)) (node (lf 6107619411) (lf 8855473096552094679118) (lf 6107619411) (lf 6107619411)) (node (lf 958563) (lf 675618015605342222) (lf 958563) (lf 958563))) (node (node (lf 50031738740763) (lf 245765) (lf 50031738740763) (lf 50031738740763)) (node (lf 94300641405253634983526424) (lf 131952938975276) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14698504347) (lf 1022408384944848918) (lf 14698504347) (lf 14698504347)) (node (lf 13872496543863466164312) (lf 6051252714582900473878) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1351717) (lf 125353386082380) (lf 1351717) (lf 1351717)) (node (lf 17047216314) (lf 16107044918) (lf 17047216314) (lf 17047216314)) (node (lf 9003056068993060733092) (lf 124805710577702) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 138555110064352) (lf 8560009910810986151962) (lf 138555110064352) (lf 138555110064352)))) (node (node (node (lf 1812062219) (lf 3350935) (lf 7010609514903689986084) (lf 1812062219)) (node (lf 33538124849165) (lf 123151745384476) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827939107644646129676) (lf 138553095848026) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8389500973) (lf 7305631306099873546252) (lf 8389500973) (lf 8389500973))) (node (node (lf 1466515) (lf 3359091) (lf 7969930297422576746566) (lf 1466515)) (node (lf 132503030849709) (lf 622622) (lf 132503030849709) (lf 132503030849709)) (node (lf 2007237) (lf 9150621013826612281444) (lf 2007237) (lf 2007237)) (node (lf 2056439) (lf 7010483402019495477262) (lf 2056439) (lf 2056439))) (node (node (lf 51131384602653) (lf 1144009971924451374) (lf 51131384602653) (lf 51131384602653)) (node (lf 105016045559987) (lf 113261375242286) (lf 105016045559987) (lf 105016045559987)) (node (lf 17114603735) (lf 1022408385213284378) (lf 17114603735) (lf 17114603735)) (node (lf 16711884985) (lf 7305658333195195957270) (lf 16711884985) (lf 16711884985))) (node (node (lf 1026915284316102818) (lf 1135033558995271782) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 55530505150531) (lf 1080987063388209206) (lf 55530505150531) (lf 55530505150531)) (node (lf 9076870067985174806694) (lf 1044959920468590648) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178765) (lf 882790195534528538) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204359) (lf 3490079) (lf 8560036935707285307424) (lf 1204359)) (node (lf 3288670247) (lf 94563100622876) (lf 3288670247) (lf 3288670247)) (node (lf 8486466154191170060422) (lf 927843783054819386) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803303) (lf 124807858061382) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11543879818) (lf 3457359) (lf 972868785151868966) (lf 11543879818)) (node (lf 130304812884109) (lf 1135026961187029020) (lf 130304812884109) (lf 130304812884109)) (node (lf 16040714383) (lf 138555109113976) (lf 16040714383) (lf 16040714383)) (node (lf 17114734831) (lf 7969822179145682452492) (lf 17114734831) (lf 17114734831))) (node (node (lf 963853893275631750) (lf 3359103) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 31339638579237) (lf 1117005965339246622) (lf 31339638579237) (lf 31339638579237)) (node (lf 1777753) (lf 124803965747212) (lf 1777753) (lf 1777753)) (node (lf 2040053) (lf 8560117990604973473806) (lf 2040053) (lf 2040053))) (node (node (lf 10551816850382935736334) (lf 13825064965) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 68723570860061) (lf 12080218164) (lf 68723570860061) (lf 68723570860061)) (node (lf 1585320401054597152) (lf 1022421579755667488) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 1139548161054703804) (lf 8560136009401529499670) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 581639) (lf 3375405) (lf 7010609512704666730528) (lf 581639)) (node (lf 12416589993) (lf 119852807667740) (lf 12416589993) (lf 12416589993)) (node (lf 14564270279) (lf 14362001484) (lf 14564270279) (lf 14564270279)) (node (lf 1007727) (lf 5682272791614206427148) (lf 1007727) (lf 1007727))) (node (node (lf 927837190414786694) (lf 3539291) (lf 7674701319752812838968) (lf 927837190414786694)) (node (lf 91277957943849737030778894) (lf 1135039055815114780) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 132505178595529) (lf 1035953265466703948) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194345) (lf 5682272792713718054926) (lf 16175194345) (lf 16175194345))) (node (node (lf 1515673) (lf 125351036682247) (lf 1515673) (lf 1515673)) (node (lf 31339772698647) (lf 1144050653250650142) (lf 31339772698647) (lf 31339772698647)) (node (lf 16711885001) (lf 1022425976594284558) (lf 16711885001) (lf 16711885001)) (node (lf 7986798679) (lf 6051225692985136201750) (lf 7986798679) (lf 7986798679))) (node (node (lf 123156108083344) (lf 16107233392) (lf 123156108083344) (lf 123156108083344)) (node (lf 34638576148511) (lf 9372080995515052818484) (lf 34638576148511) (lf 34638576148511)) (node (lf 1859747) (lf 1022425978070679588) (lf 1859747) (lf 1859747)) (node (lf 17114800369) (lf 1044917583902113814) (lf 17114800369) (lf 17114800369)))) (node (node (node (lf 1384583) (lf 3211577) (lf 7969885240535582031904) (lf 1384583)) (node (lf 12550791339) (lf 13825064988) (lf 12550791339) (lf 12550791339)) (node (lf 14698504387) (lf 123159664394326) (lf 14698504387) (lf 14698504387)) (node (lf 2056363) (lf 7010456379322219577356) (lf 2056363) (lf 2056363))) (node (node (lf 14026940559) (lf 3228009) (lf 7969930291925018607676) (lf 14026940559)) (node (lf 8781442908838841073806) (lf 125351036895262) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1794259) (lf 8412724221582542372950) (lf 1794259) (lf 1794259)) (node (lf 974947) (lf 6789095451536813932558) (lf 974947) (lf 974947))) (node (node (lf 102264984453258) (lf 113258757996574) (lf 102264984453258) (lf 102264984453258)) (node (lf 101716906541208) (lf 1008900880974053420) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332555816989) (lf 1130506870629826582) (lf 53332555816989) (lf 53332555816989)) (node (lf 13872496543862660726840) (lf 6936696430122569564182) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 55528894341157) (lf 138547525812300) (lf 55528894341157) (lf 55528894341157)) (node (lf 4765294659) (lf 119852807847990) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798918) (lf 1022421580829409328) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293443) (lf 747682206713167898) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13624254603) (lf 3260741) (lf 936838888621211684) (lf 13624254603)) (node (lf 90673421238057828838834188) (lf 136347495530524) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12322920481182758551622) (lf 131956428636256) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16175177901) (lf 8560009903114404757516) (lf 16175177901) (lf 16175177901))) (node (node (lf 14161207443) (lf 3539315) (lf 972891874896052304) (lf 14161207443)) (node (lf 797232803100295312) (lf 15033171998) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 48934106488855) (lf 1022399588180606988) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056419) (lf 7969714093854136991758) (lf 2056419) (lf 2056419))) (node (node (lf 85837127663781805736280076) (lf 1144013269854748677) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 103916399648923) (lf 125356003328046) (lf 103916399648923) (lf 103916399648923)) (node (lf 17114554575) (lf 1130506870898262042) (lf 17114554575) (lf 17114554575)) (node (lf 1007707) (lf 6936768487716607623190) (lf 1007707) (lf 1007707))) (node (node (lf 1368103) (lf 3624124444) (lf 1368103) (lf 1368103)) (node (lf 11953940561512800755716) (lf 1117019159478976566) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 57731273498697) (lf 1022431477239513148) (lf 57731273498697) (lf 57731273498697)) (node (lf 3293453) (lf 936833391063072794) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1597579) (lf 3244321) (lf 7305703374689027883040) (lf 1597579)) (node (lf 3825541157) (lf 810743593928343580) (lf 3825541157) (lf 3825541157)) (node (lf 4899528773) (lf 8265069188806141919290) (lf 4899528773) (lf 4899528773)) (node (lf 136904835899593) (lf 1044959922079203408) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 43433863553039) (lf 3342673) (lf 8560118009296671146032) (lf 43433863553039)) (node (lf 8707709976289488486540) (lf 1080987063388209180) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750412365) (lf 1026933971449659468) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040911055) (lf 7305757406889440149516) (lf 16040911055) (lf 16040911055))) (node (node (lf 1253401) (lf 3473791) (lf 1253401) (lf 1253401)) (node (lf 11363716799950764785700) (lf 1008926169741606942) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 66526426882073) (lf 1130485979371716622) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980549813) (lf 846754801445732366) (lf 16980549813) (lf 16980549813))) (node (node (lf 53328528793629) (lf 14630469637) (lf 53328528793629) (lf 53328528793629)) (node (lf 68723570745373) (lf 123157382692916) (lf 68723570745373) (lf 68723570745373)) (node (lf 1843409) (lf 1130512368859136032) (lf 1843409) (lf 1843409)) (node (lf 1720444884832141374) (lf 855766398747000854) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 1630343) (lf 3211569) (lf 8560136014899087638560) (lf 1630343)) (node (lf 3154485291) (lf 131948911968284) (lf 3154485291) (lf 3154485291)) (node (lf 15638012101) (lf 15435874380) (lf 15638012101) (lf 15638012101)) (node (lf 811051) (lf 6936651388628737638412) (lf 811051) (lf 811051))) (node (node (lf 2214731791) (lf 3473761) (lf 891813887463702584) (lf 2214731791)) (node (lf 97318524477583) (lf 11543085086) (lf 97318524477583) (lf 97318524477583)) (node (lf 132506252353681) (lf 1117019159478976588) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175177937) (lf 6493929531958414721038) (lf 16175177937) (lf 16175177937))) (node (node (lf 14564139161) (lf 136348502523932) (lf 14564139161) (lf 14564139161)) (node (lf 93696104730988573316399126) (lf 11543167020) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 50033349713947) (lf 124804099964942) (lf 50033349713947) (lf 50033349713947)) (node (lf 16712130791) (lf 6936669408524805292054) (lf 16712130791) (lf 16712130791))) (node (node (lf 2886000675) (lf 16912539772) (lf 2886000675) (lf 2886000675)) (node (lf 69823216705567) (lf 1116994970222805046) (lf 69823216705567) (lf 69823216705567)) (node (lf 107598678076773038304280612) (lf 1044959919126413348) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 16980582625) (lf 6789122479731647971354) (lf 16980582625) (lf 16980582625)))) (node (node (node (lf 1646737) (lf 3359035) (lf 936836689597956128) (lf 1646737)) (node (lf 6862972516324592599178) (lf 15301640220) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388872717) (lf 136353804124246) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194661) (lf 8559982881516640485388) (lf 7584194661) (lf 7584194661))) (node (node (lf 11879587985) (lf 3457387) (lf 7674728344649111994430) (lf 11879587985)) (node (lf 1450033) (lf 102259682131998) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 8486529214475047567450) (lf 14430134467) (lf 14430134467)) (node (lf 811059) (lf 7305604285601620901902) (lf 811059) (lf 811059))) (node (node (lf 18143888236557) (lf 139647037456414) (lf 18143888236557) (lf 18143888236557)) (node (lf 1116994424494424216) (lf 9372026947921477763116) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 68725987057741) (lf 1022431474689376278) (lf 68725987057741) (lf 68725987057741)) (node (lf 136905775456473) (lf 7674566193072293806102) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 88255274414894044227608580) (lf 1008923973335646294) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 13356277955) (lf 139646433067062) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777063) (lf 1044959919931719728) (lf 131407277777063) (lf 131407277777063)) (node (lf 3547567) (lf 7674674281662374150170) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11476885643) (lf 3211591) (lf 8560081975002093977638) (lf 11476885643)) (node (lf 97318390292621) (lf 1026933971449659420) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448523) (lf 126459138850916) (lf 14027448523) (lf 14027448523)) (node (lf 1135039063399366828) (lf 7969732107153134878732) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 1482899) (lf 3424633) (lf 1482899) (lf 1482899)) (node (lf 1080961228892078224) (lf 16643981342) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14564384979) (lf 1130491476795719692) (lf 14564384979) (lf 14564384979)) (node (lf 1859763) (lf 7010501416418004992014) (lf 1859763) (lf 1859763))) (node (node (lf 18144022454287) (lf 9060319286) (lf 18144022454287) (lf 18144022454287)) (node (lf 102816351084699) (lf 927837185985052718) (lf 102816351084699) (lf 102816351084699)) (node (lf 139653010899150) (lf 1022431474957811738) (lf 139653010899150) (lf 139653010899150)) (node (lf 2056411) (lf 6936804516513626652694) (lf 2056411) (lf 2056411))) (node (node (lf 88859811120682653817520134) (lf 113254932398108) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630279) (lf 1144052852273938486) (lf 1630279) (lf 1630279)) (node (lf 62129454243881) (lf 1022424880303865918) (lf 62129454243881) (lf 62129454243881)) (node (lf 3244303) (lf 6125057710773940551712) (lf 3244303) (lf 3244303)))))))
set_option maxRecDepth 524288 in
private def p35420 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x484e4348871116d44ee3bc83b923d922b62ca913b115946d639d92129143240445048db8c861ac48da88da91bb1a14250864311ba11da8a7c779029a156c8a7523790e221a291ac85111a723b446951a38ef20ee48d152338ef20c1c1db8364a46310442f44917922e217c3cec7750f3a1b6c1b2522f8892130423c818721c948b68a18908a4570b7c16a5229899e1502913c779029e1512912c0e30996488e03282fea44346f432d521f921a22f28e1c78107921a9432d854f08b2115c8e18388a43b2424448c9191121176e2d785daa4371cc4344879aa433035405952179cea061472451c3861e470a90ac6530dfa1542909c10b067d484620185d6a3ef23048fb520f887e019a881c781036a0e1c881830f0622472a906c6750f99482e41092098fd201420dac7810cb2096c12e81b490b323e442c48dd91ba243444948ab9156217645c885ca40f133c27d5205838e196a901c6830f35237e46f8642a40319dc8ffc45323c91f6e3ed890aa34b128435a47e18aba1ddc48b891b0fc21f6c48488af234a18c43c751b38eee113433691b2a3fb1f84484878aa3f7095c32d51f9923222b28fbc7770a8a150c31c91be8f431dd43d051f58f0209740aa8386a3e7017c03181b0a3e31a3c3d051338f0244ca8f7c699200d47b639a879e91831dcc48b891b0fc21f6c48488af23d91f763ee88c0a32b01448ca8352a3db15142a186310da21e228f5c0f3023947a634187350f35476e33791db0f350bee26c84db004d0be617d805d05f1479e34887750e6a0f0c3ce51e58d32196a8f1c45508a2009a8f0c7750f12477e41d91dd8eea1cc4344879ca3b720ec3c751d9845e08a42e651d78b6616dc10551d58fc2236c32148b58fba22d28e9c66d0ab21dd48e88789226324243f088ad122e44c28e8c44f0d1e1dd436686d10f36131c2a051cf921a22ba8e5c4592395473604081532397115c01344c7898e22ba8e4c02302b1471e38183e781020f9c07d8026a38b0e9c33e829aa3870c4401351c18be617628dfc6d90f3546f62da85b7004d46ee399879a911723b444551b99216243447351b7a21223928dac91911c946ce48d87db115e245c3f089090ab21e243688540a3631a0c8d7c7750f3946b62d8871b0cf217328d5c25705b146a62d8867b200d20ee8cd89168fbf1f7c41d51a79202234215ac24705690d6e1ad86428bb7100c2ed5135a26a1e8a8d2c7770aba1504368878ca3470c1c1b242a98c66190435a82a908f11e6e3ba879aa34322b448c8886a33f02e405b807901a6035480e8f7902fa3f628cec8ad233724644844117817202dc00d805b022d466610486a10419465e1a88051232b216c3f4c8e30fd1464e1ef84148bbf00f42ef82c10415464611481c103e1463e06f81b8a31b1d741ae518b851a02428c4c0f101de1c0a8c3c309070113fe27f85050e05415682a905708424172813d1872032089c81351878446089481a5185a30a4194217905ca30b10c42169060a0ab108c2169054a30704dc033516b8bca10e48b545e78b66179c32d5181838207ba8bfc5b10b6a0ff28bed043084a412a880c22b04520a6a829d10120a6109c830517b9b3a10846d05179891e0f8c209425f838e097a880c42f0856413280bc48f2201401e3c082510cb53ffe7ff9017042a401a7ffc21b04423ffa8b5c03d22d545de0768102a2eb088c1a6517382ae05641be854f0cb545c6076916f826e040a8b6c05f00ba014c8b5c20d004a105a8b4c50f0a161c0a8b3c435090613228b2c59b0d86132a8b1c03f0872019a8b0c28d05fd457e07d84d702b145762d9877d0e861c0a8adc0ed065a040a412c9071049455e1149156a2b304ec0db5157807a07041065155857a00f4115820e90fb241443e51538ee645442a28367115a1b4c3f089090f2145463b9885f10ce1f843ee8909116a150c2a286d10c621e428a7c36b0dc2151a8a6c0db0125452e3ba8735078a1e8a8a4c44300cd451e479890110c544fe3ba83bf227e44ba8a2c2770c8211ba8a1c91910bd45063ba83070e6a0db489fd1230f3944f6895858ea277246445d44c78fb6246a260c4c100be131a89cc49f089211b2430c77510c2219c3ed87dd123622d43cd86390a8909de3388276a26f1dd41de8691048e1e8489ad12306d1446e2d687110cd6446a2e5c5b10b9544ce1c183850dda192c3cb4273839e0b7c13951318eea1a3c227879b0db21502897c775077e050c1c9824306d144b60a7836ca257442445d512982160642893c70f0cde0e6c3c5511f8eea449a88bc775223e1f84484911710c21f6c48d91278f3e1e84366862f0f15445e1b386d3222d44963ba81430ac6447c3f089090f1a1b34369879f06ce448e48d9121921a218288fc77510be245c1b386db0f3d09de0438276a23b0c141b2511b83ae170a88cc49f0b1d445e1b486330f15445621f862aa2271dd445688af0fc21f6c484891b0f1218bc3cd5111829e091c2a186e106d9443e3ba879f12361f6c457844d0ce2443c36e8540a21f1dd4348823f0f3a190c48d835b921a23721acc35b00c20d62886c7070cda1e2a885c30706d5442648c8916a20f1c743cb51058fba2482881c5510e020e1a272c08702ed06d62a884e309ca009a0d9c1b300b606d2880c3e3083543fe224840308ed189602d806105fd188e31180650c49) (ReplayFast.packedGroup 6 0xe4956512d85da4a926a5c5b12539347e68f8d4aa24b11348a7511d876e48e2885c0cd249d43fe39b9210923311048b2490d872e4492483c779225924161dc914092031a2c87f468d8eea1a3247fc77f252923e63c0927e91ef1de488e48f58b5e492a09dc237027523be3bb922891db00ac91f41178076045a475c77523d9238e09b915a91c301cc8af48d781b645821b4c77906d116f62d685bc8baf16bc2eb41db8056076a0eec02b03b9076601581d887e700b41f943f5805a0fd2046c029011902260148088811700a4045408f8052023a088c0330221043e019810e822700cc089410d80660432051c0310145029e01880a6814b00c405240a9806202a20fec03503f907fe01a81fe83f700d40fd4203806a080a1fbc02d07ed077e01581de840300d410048cf8ef2442a203c037080d102601b8408880b00dc202440b806e102a3cfc7750f3d17662d785d8901f24344074889921a2222463c90d118d1fae48c87ea9187246446748159232205243bc8e310ed20c647188308feb238c3fa484391c6210a441c8e311051f5647c87d4910323e446b487591f221d2417c8f9105d201647c880490e323e4440485390e2214a40cc8711031204e4388812911b230c44648179186205a408c8c31021237e47688de91b323b447548c9920223fa424c901109121ee48088c890df21bc43d489f90de227a442c86f110922e645c88d8908b22e44224833917220ca414c8b910511f4e48387d290e7241c43947d1920a1f42415c90510551b8e47b86e28fdb23d437147eb91de1b8a321c8e10c8501463f680508fcb1fac02847e38fca01423ecc7e300a1004e3ec80128faf1f5c00947d58faa004a3e9c7d3002544d61de86910eea0534123913490d321a44388923235d470634085af238122be1df814f06ce1b843ba83690c821b6c31d91af123624344578548a3e31dd48f843658ef20d921b6c77906d90d9e3bc836686d71de41b547898ee61e223c8c7730f211e3e3b9878ea21b1dcc88645458eee15122a4c7770a9115063bb85408a871ddc2a145478eee151a2dfc5ad0b7d17062d685c08b8716b42e152a3807e4a8a950c039254149b601d926ca43300e490c527d8b6649f2921c24d2485177e11585dea33300f48cc518b81b6462a883c77b220d47662d891d8a32700fc8c951c584a247128f5c03b23d54ac634791baa30f1e048c35017807e405a8bcc03f22f146061149180a2d708bc8b54209807a0822105c03d0415083601e820c842300f41084417807e105a20dc03f0835105601f8414882700fc2094419807e1062107c03d041d0e263c083888aa31dfc2a841cd8b6e07321f4c5b507d102d601c80b4817300e405c45ef8b6617ba08cc03b0231047601d811c823700ec08d40b7807202da058c039016102ce01c80b2822b00ec08a45cd8b6217322e7c5b10b9d17b62d985ec8bd716cc2f545e98b6617a21c0c78107010e0e3c08382870b1e041c243878f020e1a893c773224d17462d885d08f2f1dec3cb52a780724a9a90ac77f2429475e01e91d68d1b0f1c34647d18fa2004a957c4211a8d4ab6058807b255701f432d52a999262dec1708b52a20b195412e825b0e06226626f84e1004d1e8e3ba868f08f21e8c8828898a54f035c24092a0a54b093406b80dd05ae455c14e52a388fa0f8c20a52a180fa02ca94fc039007a0b5a918c7410d3216cc30b92308d1b1a3439887a2a53b16dc32a81f105394a6e224849f08f14a6682885bb20094a5e09e81b8a52b1c5c7e2c4d70e053bc67788f5b03123f12949cfcd1ec6062477c5291802a005c0ac528f960231ec0cf8a66a50b21a4438928490bf1dcc42f528da436487e88488c4a0d316bc346873920d1242e90f890aa0d307e42ec49178ee6245a77fd069055a3bfa945c70d0cce1e2e3b9878aa33716cc8cd5289810e39d241cc8ed107147f62ce81b68f1b1dcc3c6511d848e44728cdc6170e7e49f2867c27d0cb5245e3c5919b122d432686490ce912f23b444b50c98b76432242fd1fd10bd477e3b991df0f1514062808702a50f1de412383b506c94a1649191dc91970c6c425c8cb11da212a479c901099a23ca8a3d1470dc54a0e0eb8db2a50308546e8527f85760b0c1c4527180a249c4047527d8d2a17aa468c8d11202225293dc8ed119549e63be878105860f4293bcadd24eb0f145dc524b8d12175a3f3c8f90fce01426a3c4b31a47492c0284d1f9a8e348c288817d1a3d351e0c1817f0a22351a6a5cd6b1a4e14440c48d4aa4b3228c401c905100504ee09d925891e3243447886e293b711d427b89daa4e701443f388f910820b9a931c1a724c62012938c7f10fc949be40f81aca4db04cc08a526b90b2210225fc4bf00cd213e480884ea4d31c44933c90111e723cc37148a791f2229a932c81b0ff724143fd526391f2207a930c3cf05a9497e44d87f1920e1fc292ec52f0af9496e19b9196a4b3037c033525780a2076c41287e4a4ab448442652538846494629487e980a21fa4454524ba4961f9a927c42d0252163429484b5249b229c925c8f911390bd617a8066a4931e041d752478ffe209e47c8826a48b04fc033415d8efe1e040adc15d0036056a921c2ef24831a6c16c521386d2484c2a4523f843a076291ec5632477067c2ca43e587ca0f7c27852398eee0c1c0a7912d0a86)) (q (ReplayFast.packedGroup 6 0x10742dc83ed0fa206ec0de900f0bca082c31382a50d520b92a13c06b284b107c8219419208e504c025804f083a365c6cc84e709da41240b8846502ce40dc0468fc30fe645dc4138315064a077c38185b90ebe1784314541fa83213ac8235419885a108c8229043283e035c77784832831507e21490410846410c21690450862412c20e83df283e0ff2a0cc431209610a4820842320860f7c20e83fd0b92400c2dc842d208a013c20a941b0ba6179406e80e3201e39ac80e81bd055a09ac0fe941903b55086025804f055a01ac0fe808d0fe220b2a09c41d0272411c2119043085a411402d8431209650842419412a84701cc04954218272411c216859f2089507e241941aa83b01fc0ac541b882a184c26254199056208aa0bc04500861f440de820d201d505603580a501161ff63f887fc850719ec32d82830b99504e36184c8a82301ac053480d8ed614ea0a8c0e902a2043c402880ca81f140c209540d80e20344059479d8ef2502c46f8865123e1e72a05c6d70dbe50268d79407a2460d92a02c23103e14d7e2aa935ea80715642ae8a6ea803060c09093f701d24ffe3ff8805021d003e9048051100e2214088800f08091e9e3d383cca7fb23243a846db8db60d929fdc0c1017e40829fcc13706560d7a9fbc06f01494fd606680c31dd14fce2168e1e9b9b38546e685d51c4549e606a82c324f245029f8c77f0af918463f288b90c214fb602e93eca7df4094858858d215d4fb602d835ca7d7018c1ae4109886604229f4c8c912394f9e0de81d8a7cb0a240f753e38726289a9f0d3e1071a0e3c50a53e196820e6452353df8586035417b53dd8e1a47829edc39d14294f663d0912b0b294f5e620849f18994c9e1c3932707054f561cf93d38cde1e3a9e8c78106121c641c386550e054f3e1288384a79b1bb41c353cb90761e3a9e4c421247d4f1e0398158a78b073c13b53c380f205629e0c0d101314efe34891aea77b062477753bb9122221a9dcc22124114ede383878ca76b123c28a53b380b60bf29d8c25707114ebe226846ea75748249d553ad8e521e7a9d5c8a90a494ea606484b524be02329d3c66d0f1d4e960798118a7470c0c19e53a182b63f0a610c7a10f3e18bc36687889837308424f8c1aa73f1ca49bc539d8e4a1c0a9cdc735179d4e660eb87110b7d4e5e1e288eaa72b0c0c93353938c820db29c7c3c7271d4e461c888f6a71f1a443d0538d8ec617a29c5c24d053d4e2612682d8a70f093432d5385829e0daa882c309220a461a9c1c3770e054e060cf8a62a6ff131c2a2537d83f246d29bdd1e30cb52166420885906a54b2e39192caa6f31e2441d879ea68f0e5c0a69346a6ef1d1c38153758e46172a9b9c63d0a814dc60388026a6df0e5c8a888aea6db1a3c8a5536b8cda4b229b4d11323ed4d9e0968114a6cb07ac2e652358e7207e4834923506754d8e184838298630edc6185361828a4d7e460879ea3db1a4c8f6535d84ba0e12650c44f089a32829adc39d0e1e1e329acc243072a48ca9abc17d03023e729aac6330f11482e06681a5a41606929a9c7e70ffd4d4618391b4a69f0284349929aa69b1c1c95c534b8cb20a7a903c10b0e76481a9a4c30706cd4d1e8a88366a68b04cc08d4b6b87820edc5b55343845a083a910c05d00c206c28e3c15502a60df491047ab8f561e9c8e39006a683017c0db533f80b6132a99ec14306cd4cee1b9815aa6730a5432d412f825e0452995c68f23e2127c995929aa66f07ac33d85d0a66b090c1c6836aa6670c141b553318d4e196a997c373079d453e1cf914e921b0efc486532d84a20e02995c1870b294ca61848702a64f095c1e95325916a24843cf53238e521c1c988532192361f6c3c4531f8cce1c343c4531d80f602e298dc251230d4c6612d931784ba0bea98ac1e105354c4e2ad8544a623444c2a086310c721e2441d879aa61f448c3cf530d8a36164a438c87111394c2e45e88bb0fb64424984c7890c5e1e6a983d1090a8218e43cd53058be20ffc2f4530389ae13c2980c83b0f154bfe35085e8a5fb07140f652fb87be104a94ac55f2572127c94a8912a5f31e2c9168366a5ef1a743a18437088a17a297ac69d0e8617bc2f4822f0c594bce1f592f189aa13c2055c25901560b62977c3fd09e14bb61178208a5d7244c3c452e9826e0d5a973c32102054b968e78540a5c70fcc4378050a5c3450424c52df86820cc23f6c8b50fd94b0e33c92c2a5bb01e405852db8262045296cc7090bea1d4296bc625046e0d5a96ac8450fc94b4e12b8380a1d74b242a24fb5a0ca3ed40c290eaa5a30c4c00e8156a59f01e405c52cda312040a965c1eb06614b268ce8790a58f0444962c8030fb14b0e38d85caa5831c8427852bf80f2486295ec07901654aee2a9844d11dd49c62a9927089cb067c27252b98abe4ade3368788a56b46743c64901893e2402959c707255f19b42ac927f233a1e22956c0d7016d4a9607081b0a53b140c29d52958fba163a93fc4cf0ab249c62268540a49f08e4313524b889e150291fc7e5108a0ba291cc51b0e9d48be123836ca45308e43155213912a228427c521181aa02da8f6c23f11bd04261ef8416820f041c08487d10fb1476e239922ea38700dc9575165805249c28b0c2572385456e3bc921291bb112446e42a98d260aa28a7c77323b544461dd9110a283) (q (ReplayFast.packedGroup 6 0x2f241dc8146a50b1bf437494d898d316c42d9805900ae189a2fec6f10dd20f642fe94cd0ee217fc2ab8c690be645c441f4c698b62319c8b892148bff369c68b815f22e2360a2fec38b0b6216cc130828d18d226ac4d68ba118fe17f42ff94bb1b4e37740d081a30fce210417188f7877a4a1447b54bb8b62158461e4c698b6617cc4d894c3107f194c37e85b30aa231a40a685571b050f667128dab02c653146c3805522ed052e1d383a9071616c42d9867d04c231e4a5d87bd14ba26a46398c75181231dc2f9844b299e0a340a581d3a98a36aa0a5cc77173e297437e85b10b661ba43b5814b29b2189a0a5c5b318ea16c463989a7134a193432a85ab042608bc0a383b3077a0b545ba41478be6197c34487310e220c143ba91dd123e247448d927b11b2499c89085bd0b7e1ac435983d911ee0d9c0e980cf05c6052c0a387d3107d533e32a94d7298a1db4a6d829d046a352a225c44b299d536e37886fd0b6216cc37494cd0ee2493ca6cc43f09e1533e37886e9297a533aa6bcda71b5633f4a5f816722ee35a2a6ac655053a352c02e8061046a06e46d554cfa99e06e4a5f8770a9a736c42dd8de4a9a345dc6b854cfa97a4a5aa66d4cd1b4e345c0af94931b055336a668cfd02c6524c67c54cd82da059ca498d68a98b38940b194c4a5ab4b5417154cba3220b52a64c0dd0985531e11981f0889752f48ac43ef8cd20fbc225846ea98b361c712816d1a36530e07694c180e646f2a5fc5b10b66018c0308626a97b017406f80d91a9552ee63e87b118f152e62278544a96f038c26454b58e361e5aa59c6830e5246ba9b2c72326c952c63f48522a95f0d44455852490e321c425754ad8fca21748ba54ab8c8a192c16c54a983920c4aa53c67b0b955296075810290ef21dc45454a3845a0832a50c0eb0239527e0e081eca93b036c048549b856641eaa4cc30f04b60e02a4bc5ef25da17a2a4ac5d1046a172a5bfc4ab094e2dfaa49c13922ed51263849448a71b1cfc9c68702a9231d743b38702a91f037c94b548d899e1522a1fc735235d23eea1f88faa91716cc3a3939d89aa4e72988c733099e4c429b5d27f0ab24daaa44d3010f354c462aa9310a90f16bc87f5485831e3bb2a41c7010a9a06d41c454818f12467492547eb86061cec3f5547f916a198497546038442180aa3ec8c3121151ee48888d90d6151e62a69102a4df1f9c93754778cf60a7aa3ac44908ed1d3e300874ea8e701cc1c25471923a23243a7546f87a60e02a36c0c705c602243f8883ea8d746bc31d8364a8d3232447454678e8e17a2466c88d1199519618187eaa8c710fc1fe54618c2a1dc2a2fc4032562247c44b8476a8bb22d4489878ea8b715dc26054598be20b7c359545784760d72a2ac6830e5218043b491aea62f1c04a1b9317070d514e22b83fca2530f148945451923e247496fd27b119216fc3a881cf25bd513e0a09116a89b1bd41985443a886247a0c8c8170321512e0f5867b0535231e46388e6a7fb4ff448e54498c0216f247ec8c711f9511e151829f03c2094c01354458ac60e5c3c7544391b21acaa20c6f30ee150fe884879aa87b1c3c1c8878aa87746dc3cd53658cf64d92882c78122091da68db86b08ebf1da43af8702a82b059c0c4941481ef03dc07a8702a87301c40688092a85f50bc3ec5437861e096c1c35435905221e2a19c1e3286319ec2e64835910a20d2a17c82b03f60a94058542d805203243ec45c58b8a0ff2a15c7230ba1202e442880aa4af016c04942e58fca21141724603806a00ac0de925703fa20ac41187d90c06076aa14c62b283f018429d541981c6132aa0bc05b0a754ece03093b2a82704349a0c00d03f504f609e9341027a14ea92bc02b0bfa17cc92b517d81e649b26ccc4250fcd246632486590535203633e871f0f2d0a0e10f802b0066048c9044011a832411c008901d0506038c8228427282d0a0e008901d283e4104215841f084e412c82190450d8e36648b34011901a410c2109045002239ac06e828328322464823480d901a3666a0c859b208d2036a0c9047002239ac1419413083a140c4064283a832411c20e8d971b32412c8be842f0856411482080dd07be0ff43909427090a11f41418098a84f4bec29584c2a84b03e438147f78e061fbe0e281f08fa30c9c08143ed84520822008c01120060fb4a0c904709d64104824846514a90fb63e8832f206e05c48244011a832411c025841d1b2e366413587f7283e410420f8427208641141f680110fa2139c276904908ca05c4046903700d60c947778703090e178428484188fa3504c8bb8fc30087059c8244011a83e41043fb826b00225094117900f037a013c02143eda83e41043fb826b00225094117900f037a012c027904908ca023c021c7f30fde209c47681db062a0fb4a0980450086040c8bb80e70fa201b47e15425a832411ca0991632086107ca0bc4eb2081004600887f7a09610aca0f90408023507c8208427208a035c777806b00ba09ac0258011104e1fcca12808880230174a0f9041084e411406b8eef0022003420f904304d65064823804f083a076c2dc83f10fee174c2f29421201d1fde02e86270c5212ec2978418802301ac20f904304d6012c027942701121fcc3fb87ef104e2114a1481db037600440de900f0bca505aa14c41f2086012c0228043009e) (ReplayFast.packedGroup 6 0xd72a68c035006234aa880d101041944d621b94da86bf017402d835e828f0ab46a14113828e044c1d49134a98f3874a52c6af1bb9515632f9454a4b304840968d60a26b1efc1ac4147828e168c0894c8b9022219a554c5f31921052e08792590a45051e08987c1028e364408983a9029517e62f98c8a829716c42d987bf1bda188c6f7814b0bf22aa4672c5fb0c022a9a0a5c16d02c6341ca008d72828f051c08983a919ca1efc3e0814b0e9a36942d294e899cb0ea40a382270226161409387bf0f8206a489a8ce502955056454852899cb33943a694010b363602a00d17700aa530a89ac12d02c6057c6b18d17006605f4149828d1b7a377401580cb029606ac671881f09d61f9c2158e0e835344d42fc4147828e044c2c283a90b6616dc3df87c107b2289c0d4812d041a352a096c12d2949269e3fd80a283530f646d5806122ee040c6c380e701d6359c0be8127029606a41a3881b10060432437c347145d051e08985b10b661efc3e0862282270ea437e85b10b661ba433e81470e96269c089886f1b565004314844529b150064d381130cfa0ea44378dab00ba018411c94ed29a9044e08981470b6216cc63a85f518e54a162d885b7298d35462d885b319d32a742fa8a9a99cb0664a668ce302da34543a68d0699c737b43a68e20955f2abc671860119d12abe2fa85fb19c9269e4d38113028e16c42d98a5d135231cc63a85f52989269e0a3874b0b6216cc55789a7250a18a24d3c2390476084c55781470e9616cc2d886230d52044c1d482610d8626944d38b9f1aa245961a38bca9aa337ac6f48dd3025210b4a7c4aaf875253840a3874b0b6616c432a867d088a18a402e8061047253b414e483f8036024a089c1470e9616c42d9811329de044ca798aaf028e1d2c1d4867d107e36ac1ac8da70ca61bf42d881391aa20a4c6c491650aae13ac8bb8d9b0aa216ec63351659b1216c42758a5f226f16ec6cd51358b6644d26a8c5b3299a354489acaa90bf629826a8ccfd299a36441138da7088219542d885b504c21b246c6829d018e46446c5803507fa366c215846522ca0d2c518483fa9e613ac41f4d4b9ace37446f78337145d20fe33e811329e6110455783a91a96051c3a583a7071604e408191770a76006c07591350d921ecc41f49f58242043a41fc4410e9614ec2798d4b0c9a19542d884c3012611cc24594cd053a53dc8c882d7107e37646a88d0529a234b40628465282920fe065913713ea20fc6b35137907e350a4fac183280227e4507913713e944d63a584c90af21f3241fc6fd0ca615442d991350bea303441f8a60a26b16c42d98c6718fe297c6058c8716ee1cac89a54fb806e00cc6ae54f9819648faa7bcddd1b06358c69f80cb280153ce08994f3087653d637e86e909e153ce37e86e922fe13c2a78c5b10b6653be3618622a9db024ca75c01b020545eea619214955f19f41d481131a961da24dac6f10dfa16cc2da851509061052089c3a90cfa21bc4da81470e960ea432685b10b6619f4130917b022653aca7686cb051a53345578a60a9db53b42d885b3191217d46404aaf8bea297a554c5b10b662abc2fa8aa8a9db16c42d985fb0c0231faa75ce2529cb162c70f5381a7022bf29e4c5b30b6e0832089c5b10b66188c36294e1088a18a43548061042608ec117853b022637b42c58de8822713cc09393c91bb6372c06582e90a0e21046af8805066e044c0cf8a2ea79303342c58dbd1bba373ca6d802b006a4f2470b517b8e9616c42d982611b425394a6d917b1b3a00dca7586230d8a538431486a91b1a362403082130476033c015853b1b22141c6a48123247d53ae6d594e989d636846d385b10b66366c22e8c3d0bea30faa73c7ad0f9953966d08da70b6216dc0328445087a07c46d58d9b1b1216ec22e8c3c936b538c6d389b51b49538ea71858d0b163882a71ce1d0b12386aa70c5b10b6e08d40f854df8916503292bc07324ad537626785429a97017406e80e31a95536e2d985b50a06105aa5ec43b07f9051e1d381470f7a1ecca5e8a64a99f0cdc6a454bd87162f4432986fd0b66322c64c8c110772477448d9121269205040a694bb8aa231b24dac5871b41051e33e83a9028e052c437d4bd0ed304d40dc45f98b6216cc2d5caab156a17cc558414b8b6616c43118c8b14ca320c64885f307b1051e33e87b102960e9c1d481468897014443783f6834310eca6b4147889616c42d98147138a321c5348c8f192a17cc1ec94cf0ed652fc2d58557134231c20a3c44b0b6216cc0a38a6114c6297c2f9865f034238943b5876883431a240d08dab0ed636942c385fc83431a242c585fc828f112c1c585b10b66051c6078c89136a26cc5d18c81060a52ec1ec85f70bf206842ab8c6b242a050457e921b077e17fe48d81a3a2420d9a0d0c2611b4e06840d1923f1bba0a342ff94daa97726cc4da89b7089609842f8876b297e533c149828d2976369c7108dbd1bba06840d1858d043a48fc70e841d29af037426554bb8aae26846354147889616c42d981471816303432f85f307b21daca5f87690aae301c4d0d17724291da63418da71c4216342fec7692435051e225838b04c217f42f8876b18d2533c0a385ab9b4e38842c68e1d01ba110c2654147a97e194c37e85ab0b6216cc2ab92850c4e084c8bb8551107e2e744d08c67133e)))) (q (q (ReplayFast.packedGroup 6 0x4f6a96cc72b25b143fe34590fe90ef036c43b55a789164ab27c6c2351f19171622185c4aaf30e94ad35487845e55e29f3c21527cd512632f9448a8231a2ca4353fb817a50429f2c23127c94fd606193fa934f033c9fa48f58e6223d246bc23711ad20f606082e7134e20f299bc723266d4bee21992faa32710cc8c94869877221a48d155c184860ee41b254978e86525aadfc6150c261f32990d321287d503e186940eab7b0bbc9c555bba2860d92abdc545098e46baaafc62f0c665022922c237248954c635085ec90ef08c414482fe8a4b04941eb84f707ea21dc292552b8b0e55eaa10c0dd0131506e39085ce89d310d42418418801f13a42778702800b13dc0748110800300dc27b800f000a00044038110a6eb00cc09287e6a54707b49ba81ee83b7086c2dd81bd03b5481638a85cc816b035405a95312555452606b848b25793e5e35384989f1b17240f84d578cee1b2a421c12b0e9a14a2242c0db2b2d01160228f8d08523e4c2138f910b4a12140228f8d083e3e3c2148f93083a4a740228f8d00b6107c7c784271f22107424184c2890b01147c6842b1f2e10a43b58f92808b12140228f8f08463e4c2128f9708423e4420e86c30ed61f343e794b5103b4bd431145e182fe54aa242c0451f1e10847c884230b4a3e4a052c8431041011605283df103a10741ef80a50b8a12146ab8d55008a38fc23ec0dd009f55440494045809e3cfc05284830089013611c9148808b0f7c20e83fd014a01347b391932836174c2f2861301c6038406b8f6d09823ddc7ab8ec3037a1614135817f008a5082027c0a507be00fc20e8d571aaa56ec71f80ed09d63e4c2188f97090a1714274804f004e072e040807f0cb5013e1ef841d07fa16e439080a51f2610c47cb85c5090a01347b38d571aaa007402787030396196c23e854f08b5013e0dd841d090a355c6aa85e1009e4a8c9028f6ca84b1c84a12404f8096013c20e85e12abe1054ade8473090e3ddc761826b055a076c9239410890b17742428414ab7b1b1c91455bb814a56e6039954f81ba024aa13d1d90419503e1858026809b0134052c0a51f2120767cb8431281e3e4a052c42d09d63e4a026c41d07be503caa78f9308623e5a022d5b900d6013402581a71036207440f87fb0fe202940448473093a3e4402280a32b763dda022c04d00960114027841d01c613143638f971b3210c42158f8f1f26509c7c655bb854a0ab47b6826b1ece0fb60e083ecab7305b47ca55b7891656d606b84c2ab67054c013557b884e1174abd83f2a6531e0499455b1857656be06a9140ab5b112423355ab886a1052ad4c135035d505e278872522ed0b6e02f941685a70b6c32882d2a96b19e4a5a55a7a30e1c7cad2c64b0f2d568e49187a0ab43246c8909348a253154426e8580903344a440c89232295567e1878026ab3b244493d85c2ab371cd45215599a72e44a440b892089c7007c01184e302ae1542acbc07301215656330943cab271c1ca444905848e2412ac8d48b0205149e90488a90a4d509633985cc81f703eca12408b80d602f4045558f837a07eaac6c02d084e4822ac5c43700cd5536037954cab1316840d85587886a121c2095099a1420cd484c55858916035c05955838eca1d6c07b55818b3a06caabfc48701650a8e3a5835885330a6432582a2aafb122c059557b90ee148aabcc5e5041955de21a84830825529e0f694a703e155d6036808aaae710842025263824205f4931810eaae3135c2a8556f8246089c08683512adb21744045163846a458aab5c95f00cd366601b8d988e331c6418484feaad307141895567802a019aab2c4650115558e1f083fca81f1104241940eaac3040c38b9188aabf1d0439f8416aabb00dc1eb92e2aab708ec31455598d3e17aaaabc21f0056049c06691c2aaab0cac8b75553865645c2aa8c07500ee196a455c52911560d4aaa7c5c907f9527e114949eaa9b11d4052554b949a28ac1c88aacaa930f5c2ea8406891b01ac22f808c89031204246865aaa8f11042d284ca90ff21cc43f480d8752203215dc2bb058e196a13cc06100c61794315427184e218cc13c5545806a550e3f2885d06994ee60158125006610c49dc554189224a82a9fc21f066a0d32a9ec495082554ee2be95398b02114c2a85537842a06f40ee5535847608cc2e65533892a4af2002c88324120014202553180f60aec05a552f8866125497d514981c64522a96c02d08524822a95c06f01455446a88816b02c233e2a94c29b229a0a82a93c4f71acd549663985f318e9548e09c8770aa4301e48de551fa9d25302a8ec4751895496e7038d0b1bc637146ac822700520314093925aaa3700e402982dd05f949de93b8c1517aa54661db8b02a4ef49dc1dc83bf159d545e05f8d3aaa2b1abc6d055018bf631fa65fc5f3197d53f6a7e8e11084e387a940d501250236fa006c00d03b1034606880710161544e33e9106aa2335d40af8d08aa1f37840b58d06aa1b01b404454058b6216dca02550b819e030469d550981be1da2a83c3371ab5541606c81b8a7d716cc2d8823b27d618a2089c67d02261ba43cb5503826e0d72a80c221043636b2a7fc02d005636d2a7ec42f0856382aa7bc0c5019a344a550cd51154153ce53985f514e153be06a82c305f953a600a80530125536e0d48d86a9b30cb494254d5846e) (ReplayFast.packedGroup 6 0x1a3c24f8561235e247c48d8921111644843ee846d2692057c2ca56e7adc62e7cb72c3a916955b8e1c596ddadba57022ffc14d0bfe52cab70c86106cd2eb643496a50d061a3c2298bacadbf1b742a356118ab65842b6ed237124644eab16c14d2c595b6e18388692d36090c55f56d9a96646bc3478bacad8f0c1c1dc955f0f165b1cb6456d7849a0b5ab6ad43905ad5b4e3a386a10bd55b4613d828b0cb55b3e34a85ec920b1a44482547784a251da9d1c34727450bde12882f6ad9b1eb43e456cb872e2972b64d55f097d5b1e484863b2286468ab62c54f238d5b0e3539386ad83050c97c53778b664ddaa33c6a128cd5afe0a68b1ead7b1a543a386130bd15aee183836cad7303d408e5359872a4d649168790ad6f193c16b562f8c0258bab5ac6610f115ace20683e8a6ef13749bb56b187265702b52c3b9060e15440a096a50f3d5abe1218868ad5b00840ab530588921ac49828476ad5703dc08e56a9a56e20ec95856a7849a512ab52d12306d91cae0fc872aa28f190431e9147120d58a61db8307029e58a2b51c72924055a8634191baa6e71ddc3cd891d26e6246a425c1d72732212c18f569f8d1e5a6aa04c3bd0d22091ca04530f877e4c3c897569d8396055ab4dc143077e17fc8d743178b7e0c5c3a851d5a4ce22c42a046938d2611248ea56998ca20a7ab4bc6730b955a5633b829cad271a3c3cd56918cee0a7aa56c22329595a3e2bc8c4aabe7197c46f55f183da57c4af9568d8dd216c48c08330ad1747bc128877f23f61a6c17784592bb60a7ca06809305ae03748ab91912b7e355ab44ce992d0f025caf580770aa15a163a2870286470c8c3814f0ba03a3de40c18f0aad07244c95b520da41a1e5aafec24d0cee0bbcafe5373a4ce473c9b946e38eea1b8ab40c22904152a8e551931f153559fe431967e8dc7502c3719267246e59fe48e946aa81718fca0551fb8d3647ea046c06b017a0232aeac69b2ba959f60aa81532379456e0a6915aaccf599c1c4567b86f2196ab3ccf251f3e060c82450ad8b1642b2b37c3a52cdd59de1d3932ca5a70f2496954658e5e5192b3ac69d0bd14e1e33e8113270d59ce46c88beace319e42e8566f8792579aafcc24d271257e4a0681c1053959b6445846684e71c8c33986cb04e61732b35c69b07a559a6aa88096a33b467498f566784a20ec2b32d40f0e05598e0a78143153159861c4838506120ec2b2fc7150ee151063759440acbb042c7ca565b8be20fac2e556598e7e17a2b2bc6ed0dea1dc2b2ac44911bd594e01e803f0bdd594632c829cac9f07ec418c831100d593618493b0a4bf497c257472b8d0217ec39585d8895b12b406286b52c9718e42365265a4ca069ab24c6850d65591e25095acac8b116422b940f004e078419856438cd616f2b20c6951aad58fe26e8702ac7b19041b4563b8d0a58c2b1cc6a708a6196ab1bc0cd24c558d603180610c5958ce32f86010d6158c625086b0ac5f5124463c8c70d6158b62a3863d24cd2c8e0a68b22a4571acc91585d8ac571a743a185eaac531de445888b724ce48dc31f836cac4f192432c82a0ac4b050c0a78a96ac47007c0118156a72b1cbc9ca56218e8e49f213ac0870ce209d2b0fc06100b60bda1f0c3e108b55876181831cac37094418483a3070d4c6e1d1931aac3305f47c051a58d0a4692b0bc3c92c2b095c1c253b187924ec2b09cfe12066057c74c5611889a151ab07d52900e60a82b06c0db01315696ad28386ac171cfc2f551c99e3e40f40c18f94913f007c8e4405180a2227c257560980be018c0d756078be2073c2e6522b83ee48aab02d18105aa0b7411895eeac07230c47252e18ca2195432c92e0ac03189406f81aeabff08e417f55fd853e50e49c455fb81c60bfaafbc70106ee1542a13d5f7284d57e616a921905b957dea4f85e30b9957d618795cb071157ce31585ccabe35254032843f03da173288ac5cd222a1742af7c0d505fd52562e8949503d9190e226864311be48dc4599124abdb46ec26792e5a5ca246aaf5c073012d5136372944ca62b093c98a55e98be20d043a855e784ae461aaf2c6670e1a16faaf1c30923ea054c26e91bd26515786a818330a92f009c01f9496abbf197c300927b11b2512422e86b0a4671e2c9169232abbb15740a291f6abb719dc128829aabb3572ca1b53fd8c024ff4a5954438d06197ca5986012885575e2fa9068ab77242431d95baabab093433b865aaba7053c3d0879f0c7618e436c915aaba310e420955cf8f1620ec9cb55cd8e221804ae251ef8cee114c8f755cb803a00840ac50eb889a156487555c9803a093ca944e79810e0e6473c5473812e01d4a395301a7d252ca25fd301235d12f625e84beab8f0c141c7933cab8b0d1c3978750820f00cc08348ab825622aaa57c12b295d471e3c091c6a6431984990400188460002aaec41f2ab9546e02b951aa71b16cc9c644e58ac2139246ec66311b9467e01c919ea2231de488848698e6a21a2292c4230a491c663c08718a4c703a4931553f824254faac9c7292b254d9e0759366a8bf1a3ca2f5429888a50a2a05c63528154d1e2ae9346ab830c1cae054978d3a525aa1fc683287d00160928004908710c4421554d81865532aa4c42b2a911236061848cab87168c0d944e388ae138a92cc12924b14f8e1c693e2a8071554a0153db8736)) (q (ReplayFast.packedGroup 6 0x2c0aaa2c69b049a0bbcb6a829eaa6b503414e51a3877e468aa3ec6ff2d1947ee3c091faa8d3096cafa54598efe58e29bbc77f26ed4e1e3bd9386a8a3169ca47542f806a50ba3d5c7810f55512e3849450a73300acaa252d9889a154c236424b8bea092c96c48cb8cd64e640eb88caa7270ed4561537985de57e29acc34717514cf622084c2a4cf1d0cb3a463f916222dc93392370c7e0daa99bc66f26b13c8e0318f22838f071c10852f98722289a965c7bb14c54a1e3da87bb192512b606584ac99170edc1b64ac9876a2b22272c14311fa322c27251a580b6130a8adc49f2b5943fe300874f28d221a2791c05b098932361cb92f8989b22f42c749058f5a3f0a47ec307076e4cf2434c685094e1ac2430d04703063c8a3ebd31f28fa575a3abc3eb0be24b0a38fc307250d17fe6438601192913d6123836489a7198c8d244d18d0a129cb1943498f823132186c649220d092e47e915a8347068c89d41d985de355a0d1c24b03b2246c89081a3061a1c24a5a8b4d2d62297a186c1d9061a1c7c12583070e5e0ee448e884f2dd2246c89081a3069216143e094b50f2e192426884d32d6225845a48b4f2dce2d32269c92b14b6298cb738a5e89a30ee43cc830706c2135cb5285510b46090c0a095eb079e2854b4d836686931d2c0ec830d0e3e1e640d1920c861b092c48d9121069228541868b3a86934f8cae0430d860e0d1cb72424b8346544c0ecc1d90bfe5b6c1cb8a1503b217fc1cb870707721cbc18685ff072e1de4183872f123a0ee40d188c90722289c1258a5f0e4a247c93d88f314c619dc38385ad24ce1334333877f2dc6288412682ef05360a7c0e796eb0be25792125c92d0e0e092c186ca5526f2296a0ecc91b07720c1c0ec8c61061a31bc43484cf27250c36b7a87251236448453396b116a626fc0d1874b09ae0d243848c85266e19ec18683fb27da54d48c1434989ae076463096f50e4a246c8908a672d622d4c4df891d1192247c469927b03460ee439783070ef24b2c2b48c512dc2092c64285ad11e6499c6498349068213442fa90fe89a3247c64685b3190a1dfc39289bf188a5b6407f8b7b2c8a57521a4c8c9109e1cbc19e84f50ead092e26b93652bd20c32124c74b0f91076648d912114ce5ac45a996f5123e23640d183b9060e574c434890506da2dec11e86330c76512c64287091236448453396b116a6574c434890516f631bc4de83070e5e0ee4430891d109e5ba40d1891f11b25bd41b6823d0c6618eca258c8518f614ac124824b0c7e1354392831524f61de4b7b92670692134426987d7105207642e183eb09e1512ea2c944b05de324aae9d5d30ace31eaae9c58525971d2cae9430d83d64cdc33d83f925965724186940f2396094cb078550adef2324427872f06761d440fb85f126ca321496c93fd191a588464956f5860e2e9c53383470e165b92b79c3df07f94e4e89091cf27251d5e3a987570e1217c49b28c84ade3129c35a56ef8956198c35a56ed8d061ac2b75d4390d361b2c16b80dd22ae024c2d99550adc31904b705475893e51d29bdc69926f5052e092814aadd300d4019833eacb71ac4b2d846aa8b34d94a2c944aadcf0ee4a59891d1192247c93d872f060e1de42d6870928864ff4a2a94490e9e499c067834b069210a426794b0adcb2474424838f06394e4e9c98548acab19b4b2a56d98b5a19a4b6c53798cda15649bc56e3848e5b64b70c4472d495b6e1ca85fe91e7232447956d98ef21a4412388de91e716b438488f32d3d571638595c4aaf71de4121866511bd21860a6855710c255eab61c19f095615842ca569fa8921d3c1f5851709e15a6eb4d817102de39aab4dd04902d63aa23a7c7090e9d327e25384ab193d59fe3bd96c2aaf70db431d86412af5456e38486690b7d21a68ad8a6683471d2c0d188690b0a574e3cc87c8a7131a9c9c454098a36163a434c1a3071617fc63d838b077217fc0d188690ad231bc58091a3915e448cae9515b829a31ba434c1a307160c1c39785ff10d12eb6126869b05de0b52434c38b18a2299cb4f8b008dc71a6c16b45ff8e5e1c1cb6341a38f321d2c37181a30b0a1f320d1c1a307525b8c371838b0e5e0c1c5a78a150d065a6c55f41a3adc61b8c2ff870b07720c1c43481a30ad22e7a434c6e30bfe1c2c1c583b90e5e5b6448d91212692289c0a18aca8dc717fc38486d107161cbc33a96e3175a468c1d4877b077228545a685b110d218ec31c86e322b62d22434c30728122ce41dc8869235e246c11e91212c724d240a68b48975b5b8c1c591a307521cbc1838baca347468cb7185ff0e161cbcb7496eaa3471f04b7196e50f8217fc3858b9e8dc7135c22996a48bff0e2c1dc83070e5e59fc42485ff068e0c722ffc3b9060e468cb7186e303470e2c0d183a9142a2d3c2ff8b4883470e2c5d18b9d034652ca371d1a30f321d2c3e696e307161cbc18385690dc60ea45d6d6db14291b8e1c5872f07720c1c37184cd23462eb431d8a272d362b2a8d1c38b07721cbc18387c12dc65b9c8d196eb075228545a4814d0aae5b82b75c38b07720c1c5ce913b0347289c48d814d0345468e1c587c12dc65b9c39796e90752468c50a56db968a5a7c55f51a38e5e44ec48d9121234618ecb6d56e98cea0e2c18383b92abe50243bd8b611676044c12695d52c72289c2238b99172e) (q (ReplayFast.packedGroup 6 0x415aa15c56b18dd504e30085f5191150462b78c60a70b053c9c286e10a854fa6267814f0a91230e461961aa78b0e5cb6052398e5a48e2975c68525d516460cf8590a75f19dcade536b872e29a2461c8c326354d7e0838bd4a6b317c41ff9266a61b067c9864b65878a2d92998c3c517a54c063949300a60f0ef49835301a6021d3a983c3c317714bae3009630a5bf47e4983524b898e5a4a919d5df2bd947de1e383c313ed47b60768156a38b068c52151b78e525a8c9f4874e977f1a445df519d8e662a328a2c3bb06d142368528f1f055a423236dc3bf06d118ee3d0879f0c761b6a888d19d0a85432690f9642a167247c9c7506da19241ba6a3c5f31665318e39a8bd0977f0ef43d049c38d061e82485c243072a48ca479c7352d8d232e8fc91432221230e1be91c72c1e07848e64723889e1c8a423c3c5177d20e68db91ae905f5a8c255913c902310dc20b480580f2055a3fbc7410ee11fb6297857a8fab23048fb935f0f4222d4366862f25d51d5633685650f1d1c8e34795ec8cd3129c330858f12161e2230cc7290f35181e39085cc8c0b1b2c33a87c88bff201441794128bb301ac05143f1851a1212138c287293d074609a9176820f29a40838c9b09ca30543a581d118e2135c1f8835926b22ea41818271074e2d542ec87c118fa311c04385612d1117665348271074e2d5426b874b192a1f342b48c53188e128404385d90aa2167c22c80971d2917661d38b5514d2311c04395eb0b3e3a52138d107296a19d41388c8687e31c7453489c5074a0c244069107220648345aa8401188e19d40a985670ad2021c64a8b0318c60474629859f0216128472341d1820e326c2728c1503a2321c33c83f1175212761d291068803025caf5825d070d0fc63a5831506b20d1c0838c9b03a2321c53484e5182a311c2ad94b5074e2d540438e9907df025c04c82778036092e02d8102848b07e464741d18eee29a40838c9b09ca3054397874b0b5a16e438481d106b24d645d4830304e21f0463e855704962d541cc81d7048a0c6c2f885f5108e323ca3284cf18c658848c0906c849729a45d482710f8231f438485b90b5a1c743c08113188e09dc0e791910496323c1f78c6309aa58843a386190fed0fbe3bb92bb099e1fb213bc25102260e9c33a8781238a54a415082738d765542138c7090b7217fc1228b5504930e9ca8942458732232a0e8c1071936139460a83a50e3a1d2c0e887c1241907561e9918683a3139460a8309020e326c1d281d102820e1c325910683a31cbc0838c9b0e3a139460a83a50612311c33485b90bfe0744226931314d1074638488b325be22c2083ca690f061d2c08387c682f7095c9984177ac961ac2083c7070ee6139460a87811386270435488f306120924623866d0aca05dc64785b304e62d541cf80870f222444487891324f6222c41c88c9102209c40bd8277190e16b4af283ef2c8607440ea83f10e4a522c63195e908da1004629936b23da128c63892730fb2135c13a882b26522c0c12281fd093a4d9c08385e31ee5127675a960d216510061cf856926d631c213bc0870ce61c8c309827684e3021c2f88271190e19cc39182778b9617341f581cf228909c604386050c0e09c42dd93af278a11ba138c08709ca305418486a90f02270c4e0872f04e209dc320823f08da522c0678c6324e60d2c28f875284e71a542d98c470aca0c243c089c50746586c33b8251200e0504b0781e1239a31c4a458c63099e5844120c8b52d0505de47984e5182a174c0bb8b550746586c33b82512c1e073c0f59157190e55142fa95e516fa231446195d682ef311c2b2866d049216142728c1511e61aa438389c513862704397839f010e1e44488890f122649ec445883911a62324408840118a612e434c827316fa090464385f52bca0754b2183f10ad231c4226846d02f6351c06685d902ed05ee397834b0eaa04a40bd424184ae021c35487810b6219cc39191fb088e11bc23683eb084e50ac2e581cf03ca17c4138827726f6033c31d82450482039c25985d7113a0f5c3ea44018e0e311c3368565073e1e4448888d31116021c12488f3089211bc1f5849d190e19cc200449d8bea504463187252495100662385650e0e19b41cf87911222222c043844908da128c24e846f07d61dcc2d791ed11a620e412488f30d521cbc3928401190e17d4a088c63249714ac97845d9828a2c0a200c3eb0d1616e4a1585cb039e17c413885d70bb2100410b83f505ce211443c5069899e492a139c23f2bae41a464385f104e523ce4798565188d23ce5d4839d06064d643838c470cda1e444878849063909263c1824890c7211417144e5834629a42728c9b072e218c8868c4690c724248a195c089cb068c534886316aa0e4c4798c7d188e13945814863aba6218c42495f503460c1c406935917521c2c18e55f58cfa0e2c88355e9889a4f162248c710ad2314a479c1a30f82325438e8a69060e1de439795e916aa0e4c12195f510ca218c93d888b107223644798c870cf24f142f88c470cca021c13b81cf0ba20fac9d78c710ad258ec62953af8ab64eba9e2d1ad278a311aafac3932b8157a60d187c1192a1c7418387790e5e19f4406910726b22ea41c5870b2ba62194431927b10922324479831b2b8a321c0e785f12359574e0d1867d220e0e2c53495c191fa) (ReplayFast.packedGroup 6 0x20f61228dc9186637c46ae883d00d2378437f85b10b6616dc3748033066e048c6e1820d04220b348aa9157042608bc6988dd5066237f4060897717662ed42fb9272907b01a46f085b30b6e0c541a1917f1b86083410882cd22aa01841178d311baa37f48e38d55107a45dc6ba483d80de0624b7e883ca38f03ac08a517f80d2378419b8d5da6ce3552619cd5d22fd294e529839d071e30ca529cabd0722294a8bfd17f02262ea45aa839914d145fe5d48c9b073a29a26aecdc9048a01a432a86ff0b62191c2db86e90662073c4e28b7d190e35742f895d70226326c333971d2bca0a7c9d7887b05be32544748df78d021aca6aeca690de2326403486e90ee2193432986550dfe191c6ae8c1507020e1c8e396f724b935761b083932e5a208a6a7cd4f1ace17546ae4df59ade351419b8d729ab3378c6e283371ab127c6a678d8a848b16cc2db82a5042209141e98dc4887b15446384357a986014cacb406993e216c42da806906ae0ff21aed3670a290d5e031806506ad01a621e89f106ba0d543e1806899e71c3495740a7adf63252034c9f10b6216d41fe84330876107402f8059062a33cc21e858529b25cbc9b586550dfe191cb6480ff237a01a405382a105fe37d441193eb28dd37d66fe8df91b6637546848df708c209ac35793a8814f195437f94c3070e208c6fa8dc3014e37da1aec5b10b6a5c6c1ae8dcd80c60ff2679c43d0f7e326221ec9f1087a279e2d885b52e6910f64f8972f26d616cc4f38cf3087610f464797331b9a163463e4cf3a2fe27c24f3c9f10b6216d41fe89e7022627c4b97936b0b66017c031806508760d743de82ff22b25cc4a8a8cf2ae675ccc7095731ae6236724f3c9f109d627c42d885b513ce5cd621983fca7e74fcc218842f1c354fce9f98e2293cf279c6e4c5b3191d279e3e4874b13e25cbc9b585b10b6a37346e489e7297a5cca4f3d72f26d6536494089f122fe108c01b972f26d647ccb9881290b1a033429489e70fd15cce70f85d51b955cc66c585d51b553726a6c8db700564dac70c84310f921d2cb97928113e25cbc6e4803522fe017c21d8e1322b23674094858d019a4942acec6670e1a567498f56c9826e5b2209fc13f0ede0d72b97c5b30b6e528ab95c5b30b6a105c2b98414ae531e5c3e449f1ae564dac32686470dd253d43b7813f29aa1b2c2d287c92e521e5a4b7c98513e207e44b7572ba9b25caaafdc2372bf55cae64a96fd14d24dac6df86ff2e5237f4b9581132e5a0e4c1378c150802346ab96c11316a95cae37e86e90f8e1dbc27857298dfa1ba4278832b0ede0d62b93d1371b554fae32a864d05ae0b541c5864d0ca6195437f864710460e1c07691c7278532669af8c98a6d71db49f54823982a4dac64d40a79b66195432380992872098414d8d3127ce0bf4061847510460a943fd80a6848b09145ea5725982a0ed45ea5723888a08e4a0356eb8b6216dcb7557219a1a1184705571f938a29a4a2881d2ae3b271432a86ff29860e1c9b58c14ae3716c42da806507f95c666848df308be37dab8bccfd1b1a09ac6c4571583de0ca414f57139a8a34840c18d68841708bc10557119ada35c41358cf8a5071bfc2d886e90662321c9418c9aae1f1114a03570d80be0174a03570b9bba36f41358d169b63374c6d8826b1a0d164663e8a691606158c2c852838caa191c14d8ba925062d5217ac5b10b6e08c417a81ee9b5b36b42dd8dc6ae1319b4b83c55f0f1d4a0e1cd9282ae0b067c5345137a26e3622b81c49523252ed62d885b3176617cc5da57018b4e074a668c6810d0a3342a52d4a51c495bfe2d885b300be017431356fd8b6216cc64385f3191d5bee5be82e116a95be637886e90ee2166c3e556f78de21ba429a8770adeb16c42db82872dd708c40f754c7a98e3892a8acdab2a2a3632b73c29f03dd5b966de85bb1c1d54860799520adc7350c70382af1bbd051e0a38dd0adc3110426451058e4a4412b6dc44d089e30d2b6cd005204a09ac73a56d596e60b845a45667acce0e0a902c67b0c2a4812b64c32b06ad4c8e2679322a8f719b438385fb28f64ada626c555189a5b1e8e787db2d8349c4368963aad4b1124a2f46198d1e1862b46c5ed1819594e34e87432ca55a260c1905908ea417ab41c6172cb157261ce95e883c719ec0f195c8aceb021c6604fc5a37a1dfc3928fc4accb0aec8a0564b8126026433b955082a304940a8558b807e562ab21c67d0f2d58f611194f8a2a758f48a95313889a4c4ab1fc39504860ef43488916a79b19f41d38251279a1e5ab1dc559256d58e61df91178286445ab19c7db26b5445e1cb9116a6a30edc9a856318ac6067c81e535d81624b749ae4ab594ee12ac55a5611886a105a2edc7370bb557e6392877f0ca61164b32490b8cde242a999c38f029a4ccaaf9c5ad2be557d6484878e90bf217c1b55145a46e24543c74471848e4512234c4710c6211a2a03c5b30b6218a248bc9172bea1b4ca0355f5a35e1b3448b543f877250faaf4c6610f1551ae39a946aaba317bc2f583e32ba1577e39283ed041208b419855d7846a07baae9c30f04b60e22ae0ce9302be40aaadecf19206e060c7c54f119e22060c7bf45db8d16176aa4ac3f929294c969928544a7bb199c9ee48c38746230aaddc77f2c7d5516aaf96c92b761e2aa32cef7031e3d8282bcef708ea))))) (q (q (q (ReplayFast.packedGroup 6 0x17c42d885b3022632b46578b570e12432490d4ce794ba154c52a4cb3902a370c2d885b31c22383c6748cb31aa2155455685f5156532ce2d885b30aae157467585f519cd30cea018cb3186533a67078e11102a370c2d885b31b6a34346fa8d4f1b3605b46fb855319d137de2d885b329e537d6686864d0c8e382cb9086cb1bc254246cd4de18b1605b45374db5822620543a5864d2c1a50843024c6981323432554cc790aaa155c55d4815902a370c55487bd1c1e31a42ae8cb38ab6155c6594c698f7a370c7078c33a806299a554cdc318f2383c2ab8a64902b1f3440a80690b6216cc52e8a6114be298c344921b0cbe17cc48f8e1111b25bfca5f876b0d6206e4706858d1b35205640a8e111b8616c42d98e0f0aae31cc63a85f318ed2636075926c902b52fcb7f8c690c9a194c2d885b30ed61db47068de502562aa4705842d102a3764927843923e638246cd858d131a34d424c951c931b382c0668c331aaa37d46bd8de102c2087c6f996f51b6920567058dc30b6616d411180cf131a34d46fa8de1006e00cc70488151ab537d601494ff1a1a53840388df181fe46f24c6ce0b019e088c32686530b6216dc04d80311bc200a4a7f8d0d2bae458ca7094c31c121264b0d8d7b08ea05344c64de18fca465c42e835312ee0c546e3812d2a0d2aa609594bf2dfe31a42d885b30886459c0268aa90992189c7048dd9091608bc11a8037084634d46e394ff01821f948cb885d066e0d4c6ad8dd5862a04b26e1cdc31c1d37262f98e109b87370c5478dc9022606cc6cd816302da35ec1ab8d0c9b93370c5478cdd0aca329a54bca970abe29b26e1cdc314b632ae2b085631955370e08981b31b36370c68683571af6058c52d4dc38366366c0b68a5a9abb366c6a7c1352549323e01c8d54990f16cc2da9610986700d40188d351b8e2ed611582bf23ad2aa62d885b30426089c1118e111bb21b1c221862690cb01ac044484b85864b7241ec461011d205624a851108351ce601495428bef01c48c5459184320cdc0fd443d85ba27c416c434587722da2178c0bf019634b2175c5f5155109162fb80a782fa05fc68e406980d20bc44f880a7076609141758b7d087a0d144bb8c99102a1f0c941838b0c9a191c365849b0de21ba43b885170b62326c643928b12261f742c842f1814e0ecc1758b7d068a2f5432686550dfe0b5464c8b03076e30541788380887b193432a85b322ae501416a42eb97aa0bac053424597aa029c12282eb87822c0a122cb7d068a029c1d9864d0caa16cc122915705aa0b74b7582ef05d60bb401c87c7102a1daca5f920f29e909165ea80a70766091498d95191829091603486ff0dd20cc41a280a70766193432a8245007a27c416c8d5507120eba122c0690dfe1ba41988345014e0ecc326865505aa0b7401c8244871b0ce46a94345868a0e3421e83a5182910f65d48345071a0e2c4258bd4871b029c1d986550dfe0e0460a4345868a029c5ea83b502260ecc034864d0caa1bfc2d885b30dd2323c6438b7d16aa326439c866b04861ef464a96052dfa1a04198838b14d20e34467886511a62364915438d8ca61bf40a0814d08790d165ea811316aa2ea41c6884a848b355447c83ae814f2f5464c824516fa0d14053883d05e316cc64785b1190e326c33389f12dea0b7c1c580690de21ba4945891111b22ed464a86c505e20bcc3b88c33027213ac9b3958b1b5a534c19b8d4e986701a46f78dd1066e4d9c6b34bb58b66323cb7e8df693e316cc2db822b04190f364f88d90868b0f345da8c33068a0f3a40acc9900d25be21a2c3cd176a30cc03483450caa193494f883d0de21ba41b98ba919322c0c1d18a6916aa20546ea8d5d0c9a19542d885b712ee575cb7f94bf05ae06bc9e093671b925c4240aca691b8616c4643870d079a19543268b03176a31f40d9819f1b5625dc16b809b102937563548bb2976b029c2f88dc3107a0e2c03486f10c9a16c432386e9190e32645da928b0ee21f2c48985170d961f7424d85909b935c5c0be815f19ed370e0538c9a9af3034cad445f79a92062469243458b6616dc32a864d079a0d1416b820d00c201744bb80a7253e01a437886e9035e17dc64c8a69176a3576b8087708bef2c0c64d8a6918fa158c0cf8da6868b16c464383cd068a0b3404d87110bee2ecc40ac1b3014e20f41c580691606326c5348c7d0cce158c0cf87911b22362c4848337102a06525d9cbb3193117de18a80a700d21aa43e385f729c25be22fbc83d014e0c541d886550c8e50e414e4345868a050418a80a7107a195437f838907590d1618a86550c9a0f3494f80a7107a01a42d885b30b6e04b46ae82d7041a25dc02e8061042645dc6b98d211ae2361c1a28031076206bcb7e8c8f190e09846b485f7138253e26aecd551af20b346fa4d558b6e16d403c80ed004d34c61b983ac9647598c5918a0e9867193432a82d512ee381a5dacc992dfa2ece3e18c94879b09145be40a7907a044c5d983a518662ed41e680a705f2375a5dacc99186620f45d983a502260e2c03486f10b6216cc3748c8f190e2d5460a8c950e7217cc121830706ca219446991c103ee34c45da971f0ee134c6326865524c130ce3de8c98976b5bfcaff4bb3907a0e2c5d4884b822616c41818c8719322d54388866b0f7a3254b7e884a92ef16cc2db822f0419) (ReplayFast.packedGroup 6 0x345c68081290b120884a584d05819603146824d5b825204846b04d5589ee52c269ac571281920869048527104213cc0d394a1014d3436230808a99d704a40938dea99d300ac0148d00999b00c406f84b30b6605fc62d81a7054a206c41087fb27ee11cc8c98cb3241200ac6dc954d1b6d32ce10991d72501316e0bf92650bc12cce0669516962f361c70f8d672c6e2abe71195271c310e366e0838d1bc52aae37886e90ee2338ca528c9093cf1b243e749db9b02361c3a68d7281bf12cc55580de904f03a40c5814a81bf037c2598d250b6216d4a318a091b56279c6c48221005600e42d985b71b4210bc2758da5155e3634a8a89db019e2c5c41393751a9203ac8de80712e2e528c6c58dd527cd2c5e067889d1b4e13ac6d28587096a1184a1c8cfc955f13ac6d28da11b5600e437885b30b6e16d43748bb51b162abc0648cfd00e2009c0758d49162e36443b8874d066e2fdcb819730962f00e42da85b71b422abc0648cfd00e2009c0758d4909d636945da80d50de21bf42d98237230610cc6ce97310a2a13dc62d4aaf93ce36245da8d8b037a03542758da5191e36ac6d0842f044200ac01c86550dfe16dc2da8aaf19fa01c401380eb1a920494a178339066e365c6c882c3046e04dcb6494d505fa0e1c3db83ce955f362c01a84eb1b4a36ac6d0842f1b1208840158b17241222a45578d911086161c6d34b1789d636940958d91155f08dc8c184332e6235a42d98da708c2059c53949db9b2236ac37886e90a2e1d343b889da93cf369ca6c8d911b5628246d086f10b6216dc37484eb1b4a1dc43a689db27ca5bd467e8d9302e2118453b49db8c9a191ca8a86cb192124fe11d918282772abc63c40df8966037c58b813a9253197cb174927842e09b4156946c8b5324a449f81a3124d04ee2d98473232616c42da8d9d08ea32ca06fc9db096604ec06f89e71b39037e25985a90966037c3fecce90965037e04d864d0ca616c432385b3026a279c24c8e19150229fc2f985f515062a1406f86ca8277276c04d84b30de2193432985b10c8e16cc37483ff1666333467487fd0932387c2758a8114fe24cc2f985f515062a143b887c30d9647cc09d4ce98b6216d4a3145a981c216a458881b08f2316c42d98790999b16c42da8cb3a97a36823c8c6c7249d06e61ca879081bf037c3e181b89667276c5994ca594d602642ac8113150d32763d6857e9667194c1ff864d0136126c24c8a5693b712cc32986fd13b62c5c58d8da70aa22cca634c6670e1a477a599ca091b42026c32686530b6216d41fe805f0866026424c8d9d02262c4a58dcd6919fa059c6d34b17955612ca589c47515592c462d885b51b992ad6344948881b30364ad44aad955a32942ae8c9c955b156c2b28cc6940f1dac31149db813612cc378864d0ca616c42da86e909d628245558da51b4e36844ed94c319fa0ff40b88461087e10cc6c98dab09323674aa984751b221dc43a68ca293b736846d2809b0c9a194c01d803f140e352424c89db1b392aae2d885b52c120ff2504c5b10b6a52f23fec5a91a9d02263fe8088896712cc2cd94f4940f1bc437e803b007e145240ac03926e112ce50384b3102a194c37e85b31c1e15446478d35006206cc6cd80bf14121624706913522fa1dac3b78e091ab638446f28121155610941138aad298600f449c85d51b8d2ab6686802903492aa63649418941306cc6cd88150dfa194c2a88c8f1a6a03b450386e91406060c6ad926d09e1281e50381b31b35281e40a86530dfa383c2a8816d01da547c6864629a7725052259c4b318f218a46cd8a07155a382a503c6291b3612cc63c8a071c1a16247074a07896618a46cd88150ca61bf450285071ab6383c2a88aab156a282a259ca071c12205425980391aaa4852503c6291b362aa440a972b226a017c0328439086a38347088e0b0b1a35443a68de527f21f246f9811302d631a2259cd35102a193432986fd0dd20ffc2598573093213c4502c139088214ea259c3ff155216042598e0b140a4d9c6ad4a05955201a43148d9b102a1bc432986fd0b6216cc08281830a2a145c7078551156a281450385f5236e38443618a08956b05b46868953298512ce554858109e618a46cd80bf084211d455a86a9155a2c4453e84b30306066c44e8d5b114e26342918e0c956b18a46cd85b10b66188c7088aaf155b162c7074629902a193432985b10c8e16cc09a81b123e6488406f80e101a65cac3148dd91c1634d424c8e091c221b2c357847519120bac6664aab82fa060c6bd8c8f1a692aa640a85750b6652846ad87ad1bfe06cc6cd818515f620542ba85770f5a37fca508d5b0366366c0c28af30b6616d420d8e09155252846ad85b109ee100c7068b13027214ec2fa84451c212aa65998b1b08062c5a40acab51aba32cc40a8dc3155231e43d88ce8955320546e185b10b66383c2ab85550b12383455487b10f6e1dac5568ab31b922ada554c8151966370c2d885b315522ac455587b305d6188c7084ab59b6a382c65988151b8633ac3d88c791c1e155c55a4db59b6a2052659c8150b6216cc3a58cb30c4636d63d98cea996732cc7084ceb9b8633a66198e0e996720546e18e0f19661ecc6194cb38e9606a42ab8aaf8b6216cc5574815902a1d2c3e68cb31c1d339e07591bc996732cc40a80691b86339c2ab855b1866)) (q (ReplayFast.packedGroup 6 0x26d20d3ccf7009633f40d384f71a2a16740258cfd03b704d405d81b6834f029c1eb81a71a26012c67e8135008e02ec0538d172a5647f468a41a7809633f405d81352b11012e02580bb014e031405f82f1034e53dc67a8a07176a346c6818a7b1a1e0f5c2ea81db19ee452467c80e902fa07fc204880b13e907fe53d8d0f09ee345424585992679076e06281a7017e33d401c9521034e031417880bf19ea2ed468194f7140e346c53d8d0f0baa195437f85b319f207fc6848387181a0d8c0ed41ff834e031417880bf19ea2ed468194f7140e346c53d8d0f0baa029c2d885b32dea34042dd8c7e83b7342c16195a6834f076c0d3407180e218a20edc2f113e202fca6f81ff141234dc05382f1140e350c2db85b127ca34a42dd804b009234ac2ea882910f2183446a86c9104a57ec13081da90f308dc3a59502905334f46a186f10b6216cc37487711a5e1d3467741ff817e537c5048d37014e0bc45038d430b6e16c49f28d290b7602ec2d9844103fe34744f88d2b0baa27ac9228d2f066e2fd20ffc441014e02fca6f8a091a6e0f5c1788a071a8616dc2d893e51a5216ec02580bb007604cc92280671a5e08ac69585d503fe21e41fa41ff837a012c0248833105222e40ff9537068e1832504c483141129ee2438a098b6616d4ad54a0788861e42202c3d70809229eb27810c85e3032c68282f1019a537c6ed484b82c6530c6b845e18426089411382210bc2374a259c5b10b661b0c50340a7896613ac05347fd884a4822314c2c30161178632a85b10c8e16dc6d7971525090f6606a884a8547057caba40a78966282405340df844a08741118dbf29b237ba053c0a701be12cc2d885b30b6a0ff421f82a307b2388c7108d1508c237840b68a7314e237dc2f98a770f8629d21ecc0df0546033425985b10b6a029c1fe8433087e107403194e302520f6429188a9114e207c2f086290ffa05b40b1816f1a1e33e4684803722ee0cbc6ae47fd9a2e385c014815f02d600dc6c18df92412554c1138dec8c5303340d645e181be033425985b10b6a0ff421f8059298a06b21ecc0df054612cc2d885b5014e0ff4219843f083a019403184f307b2528455743d98de21ba41ec82270442178431487711bda05b42308df714ed18a62d985b729b2083494045e19a02536468343d989e61784a7185b10b6e0f640148ce929b207c468383150e9a22aa2f0c11b29f50f662798129019a194ca7186fd24121f8c45487f10a521d2c1ec85510bc218a4a8893f919c518a63a580cd29c635440d486a90f76470c23985828bc3385c687816d08c237da1eccc8f0bc2385c68783d91a6d178627984f7274a33dc6b18d1d07b305b468642a3896616c42da80a707fa10cc21f841d01be538c70d8d131c3e384c0948029018a00dc1ec82a329610f6611382211bd253646dc42a389e613dca508d5e814f037c2598a09014e069ea1c8b32814f029c0a3d4e92985029e58884b314121ff49f980df29c6051ca6c862924b204b40818dc3054636d43a580a714f6361a053c4b314124fcc06f85e1014e229c2948d611b7600cc01582210fcd029e40f81a72872029a151c0df24b24fcca71819909660f6453d81630546366a53dc5b31b0235b46a2802b044200cca5884f309ee04246be4629828e037c19586291043371c0b181611bf118a6323814729b21bf43298551096628243fe93f301be538c32686290d9608dc06d8b17104204a46ad8e1b1c4200ec555918300e210cc69e84991c2a11d46528a7a9043193432384b314121b2ca6c80df199a316c94094391a5220846954c5b846e4f2258bc2370b6616dc6c38d811ada04a41108821041a35ba410c02b104118a60a394d9096628243fe93f301be538c2d985b70c52361c6c08d6d035204a4015822106aa08346b78821806a49ba314c14729b22c442598a090ffa037ca7185b30b6e17840d4874b06aa083494088211556356c6f88039005e18a2555c03b19cd208694084b31412037c00d807129a218a408a8d5a8c534fcc06f8ccd1a7a34a401588208bc312cc50493f301be16dc2da8e23162e04a401d80eb199a009c0388d42828f12cc50487fd27e6037ca7186f10b6216cc2db85b50dd21dc467586290bc22aac6da81a9007603ac6c3802700e2350c62d8ccd054a4f946ef9681028d2aae2598a090c9a1bfc2d886470b6e1ba455545e18c521ff42598a090c9a1bfc2d886470b6e1ba42f08aab8d96276e9f2833110870a34b0645e18c52037c67584b314121ff49f9884302c6058470e8e251bda37e45558227065e462c1468dbd00e20be40158d3f054a00c49a985e0908718a406f8ceb0de21ff43748771096628249f994e31b0e36046bf8d831ae6276c0b78227192235d4357832f1ae235b48c5802b00e2348401887e9108518a606f8ceb0de21ff43748771162212cc50493f329c616c42db812d0206370c6da86291b6e07cc1498dc79b0605bc6ba4db59b6a536a6e1c01b1412193432a85b10c8e16dc365918b27ca54a4a4e4db781be33ac2598a090ffa4fcca7185b10b6e18a40b1816103e60a4c6fc4db583522c5e06f84b30b66359c58b926309e60422588cb11096518a606f819907b2338c6cd81631b0235b43148d449b3738846de86291ac5338e4ed816319c535ee21684af249a148a052c0a505c535766748d1b1a2a) (q (ReplayFast.packedGroup 6 0x128e09481270ea5027622484a3013a11e26a2c72928e25a4a6a1c4dd007e00ec98186e50a2934f672184611f4534be12d95b29a5b139457f4d2b892e124432d41318262045408d851301ed342e0538d0b08be380a694d211092e56ba301c21700660494218860305c934766199571151d023e062816d011d34560be810e9a1b4f6c51343f587ae107c1fa4d05826e4b9a677c02901921f92674c427005a033409387e2955300a405e87d891bf1e04184948a91a3017c02e862a8baf1cb434284030bf6175c468847691ab1d743b380fa8e9f110455442a3818a0a8a306c65f0e5a146c87f44d3899e1574a4042a995e62bf43428aef08921284331874f16061dd4a2f92b115f6247c48d888b112e23648e78ce708f2134c358842501820894674874b0e7e33ac32286a11586345415482e12be6237c57c860d0dba1c5468688d52cb62bd43f890690ab654342a44ce995fa2bbc33184a10d0a2c0c958891f11b2222c2248aff0f8e4bac57c86790e36596ca5a8ce9074e2afc04389fa99d32b742728ace8e9f2bf4579874f19d22bdc3da87b9160233bc57f474f95fa198c488874f0f6a1ee45808aff0e0e1e24481c56513f51d3e488890315e62bf457b8d0515f222e458087b115fe1cb428d874e9a0b2bcc4598af725762bd445f8afd094216c43908d1d15ba34146944d1d95e622fc57b8afd09423474694caff281234862b089fa9a3b198c3dc87b115ee2c046748911288a27ea674c66319d134565618add048e1de457e8aef0cc61284224868508e62c0c1e892b1077a247c46f8e010b3e1302686c6630942112438a85b10d0a3414581877528be4ac457d891f12361cfc675888b112e23643ed86450ca2134c154965b05be0b8446f8085157e1b3c14f83a7071657a45804d058cc61cf43dc87b115ee2c0426b932915961c3c95c891119d3225c674890115f533be5798afd0f061d2c38387c70f9e33bc2b58af499df1984267948119db15744fd4ceb8d0a236444b84a1260933a6255889711b221a49ac8ce788921a1423b4ce3855e0ab48484cd99e1e3c1c1558f24954b2a94676856115792a962af85651549333625592bb23f222eca044ca58e4a0e8c1984b2b824a048c86340af96562b541dc8ae2810709640578082983f12ac2508c1e98ff219c91b88b5122a151c318878e98b740bc775847520592fd68728ea908be43825e0c57108252ed671b81831c4d2cce38796b496633c4c1569082962f061c0c78f52962319dc80346438eee190a557c46121512aae2a992710db2443a53dc6952d05245e1ca891694130ef49c849f590765ad24edc683078a4c824dad14322120efc31d48d7923e2364b7646b38d061aca45cc70d257121e616c919905a50c6e1a38303063520fe01992c6905b186441d934c905344648958618902b1b6490147d3a2125a8a3c8c5ad24d118a60eb8e788bef19843c745a1a44e19049c245338cda43aa219cfc3277a3d621e6d29920cd022603580bd011217621b1c03d0072196432782dc8117022c23a925e834f035c0d341fd845e10e42f28626814b02940d541db88665bca0d3c435090e131204fc6af085e49ca038c05d00c253ac048406f877e2da2024c77b0f020eb2020c4e709da1c0a009c0410096004c0ed8d488083012c0098d49034e16846af80c328723472009c013008216840ed8012808f005c08140418026069c02380bb107e04d437f85b10b6e1ba42ce810313b60102023c013026a069c05d80a707d61bf437483630b3a010411b915909e214ccab380928083542c69680c31bb5004e0d3804b0026368406194391a49004e02581a7008e01c46b480e900261e0c0208d8d0182537c69240418036369c6b480a707d6195437f85b10b6e4f94503918b2e4e364c1c3816901fe552a009c04b1ad2069c2d885b70b3a3494060806f1b1a4f945038d8913e22824053804b1b3a0f5c6d58041009200b46c59731037a004c3e98885105a552404f81fc80e3069c02580a707d616c42d985b700e2368407694c10b3a00f401f8d25018236349f28a072e4e5cc44f5407180960f32023c04b008e01c46d083cd8186323c6924071834e02ec0239597022603b402585b32982167402c803d007e27bc692973101821e446c64047834e012c02380490176029c1f585b10c8e16dc3748d6901d201c41b1859d1a4a09140608d8d27ca281c6c497270c52044c3cb86c911ae0be417f82a50456362c1e6810d1062563a1b1c01b0176024c0d34071809635a40d380bb0caa1bfc6d080c3019e34946c68bb5278217dc6c581131b260e1c0388d9706720d8c5e046299ad209142d88b308b3b16dc2da8814834f069c2ce8629018e012c0ed8d8c8c5320a431481ff190e167402580bb014e0fac2d885b3140e21e44f891591a9236946d597311b3a13dc66c94d9226d21e64148a070c5207fc643859d009627c443c8d4f0de21ba43b88d910b6636946d597310e9a2fda43cc9f12a120f320ffc6f10dfa07fc28a48298b3a069c064804b01761da46d04629834e18a4064804b1b42031ca288dda8c5302ec2ce92970c51202e05383eb0b7636b4a6983371a9918a6220859d034e031c05e804b017634946c6848b0d9213222cec1a705e21664064804b0b4e3682178c0a707d653d20d3c1a71a1e029c1f586fd0dd244d427841ff886a) (ReplayFast.packedGroup 6 0x2586014802d1b59240622695ec911f2694447899f1202270490d891b0fb6264c262c66d0abe1312480c993005a19b42af8577132e456c9dd8900911f26944c9846f23424aea262c9610f1d05e66df84c5005224ac2ae8dd9135625844c9846f111e204c0bc8145129d11be336846e92c324ac1c5839d072e0e7c4b8898712c207ac128867b2c1e586a6ecc55d1b693756015802d1b13199c6c44dd38c3a4d926e6c355230513164cf89b90e2e14d46df89af005215a498191930ace24ac4cb899b080637344d989930aca128475690f1087603742624dcd8f8626e26e4c07302ad371e014802b1cfa39fc27b8e3a9b8710ec2624dbf937a1efc4dc4daf8cbe36ba6ddc029005a112433184a108d536de33184a12cb536d6015802d2b3911be014802d089a15642374471872e11c26d7c02b005a17cc2e04dad895611a26d2c67b04a20e8cb0d81eb2c1d366e9a6921d269d362638685c29b0f062c09183351a5e55b48ba468b8e6e100c345844f099e484c23b4cdd9866277466e4d55824a3552557cd87155e42bc22f90aa955f11945574d879d223a3c22e8e8c9b0315942ad8c6e9aff117c7244d7da2ae0b5a6bdc56b079d35d6136923e9ae3048c42c82e89adf0a7c129825102ad35b634b966a9ac31df4b424d51a56a150a6a2c2db2a8d23c62d68711060623c26a1c6fd0de61be437596aa9a7356645e14d2f82460432686c12509ee11d46bd49818cee2602256c6630959339e2308de0999b197c975495f8cae257a655c07f1a5d32962508ce693bf154c666417b8f0205ea0dcc66f037127762ab8caa93b3193cae849d78e1e57224a0c7091281274e06b957e880b107c20249c986123292041c4550105085610a958e89bf137cb5945d9817a17624c7c72526510cc63928330931713546a849838e4a512a4c0c69b26f125d610e939892e7072c8b9496d8dca509a4afc64b25c125763b99654929b1ccc98749438e164e524a0c72927f900060928000926b00b4aae4933807a546a492c6632c8d09c6197827085130a2424242a388be0a8a486cb0115ba0e5455f48fd9a1a0e7c1ce8b3a906b1f6c8908305287a18cc1b2469f872e23f2346c3a7296906deb3e9214808f00e401f8047036e15f422984990d321a344db4471828611c2346c9a9007200fc0238193138a06dc2be845312a61a3434f921b12361f6c48689210fba015400b80152ae2055c49289d7106a2502492d107074a040a486d2b912e65ad2414c56312711a7e023803f007206dc2be845309321a7c4d8468d808e27140db803f007215f44a9845309321a7c366868d13ca480c49087dd13a220d449c468d8da6011c4e281b7007e00e42be895308a63e5c41489df12da1a341e3891d109e4df44c14835895615844a648298d9a271490189210fba254c4ca84ab129a158449641b792a626a40238573036e272449a8561105116a63898796836f26a402385730b5206da414c05500a600e401d819f03624a4494941b780aa014c01c803b036e4a44949819f125916a62a985571261118e0bf8ece837f5a8c90f9448832719143248498808f011c4ec804713ba257c4f4849f121a15844a14047808e26a42bf801900b224cc0c9895507fa135c0df85811a86354428b882912b906fe4aa85611249064e0df89a91266064c25389d300b2011c00c83fd139e15fc2c084dd007e00f46a88d4313aa145c3848d450be217d4b6789d0832706fc4d4805500a600ec0d88931033e3d7c02c804700320ff40c989a9126615fc0c1818f23e224843ee85970a2e350c2c04203830e063c7af4193935224cc0df868f0afe080c48f8921112e205c23c8447225225fc0a083c50b52064a101d36d12fd06fe4d489330d1e011c3ba803f007a006401c8059093e11241fe890d12ea4a6c7958f051a723ca444988970b02118c1eb841f06b6247c27981bf26da4e3c90d8409106a080a4bac49f121a00ec4ba8fa308ca53a47234975893e243402a8053030653a44ba8465036e41324bac05500a606dc73849578dca1bac28a490d807200ec4864933808e26a400c805907fa24ca4a6c03900763ebc79881830b2924ce4e3895700aa014c0d8893329d2067c2b0894b9cea417c037c45f20a1011e4d4804700de252c4ab89750e1e253448d87db2572271a4a6d3971301252e023894b135225344b9c563126125364a6894b135201bc0238039007616044b9890d9f5e2434798497392e6129c01f89d32d7a274490d891b0fb64d6c498494d92aa252e4d4806f008e15fc01c803b0abe127c7d78f310b0224344a4870f252a4ae428b89091ac2442430c895c921b0154029803f131d01be4d480470afe00f401d806f1316157c4868957129a127c7d790950b02252c0d1833712ba430c3b78d60921b011c4c589a90abe01bc02a8053007e00e401d890d093e3ebc798898f836e5a22486c98f121a24ca4c5c06f0afe160426e898b12fe068c6a889d48b53067c498406f808e0c2439287830b6215fc3bf858109fe35843e44047808e26fc4d4857f00aa014c00b80151ab606c40ab91291ada005c00a8157079e0d8c2d4806f1ade25744a681a3129535be01c803b033e10ca037d30700de251a6b6c58109ba35426b0c03f007613746a6404780aa011a6afc7071abb159495b4d5b874a52d26a8c03f007614bc6a6c7410a29)))) (q (q (ReplayFast.packedGroup 6 0x12ac2538b04a1933c3477a50ad8192030c71450ab9ce202f477a4e33818a033405f8e329e1b080c82249a7a7ea269c78650a9a15242b485850a98b1a1624857509f95ba0ee45814e2d818a02fc71642a985522bc2844caff0c022be2841c4450a752f8e61d855918c920e657c8c59179a30f46058c7318ce4d44b63884c8c2b1a0cb768be3107110fe21f83df03b6185420a45ff8bfe2d0a5bcc2e116f102b605680e4a0ff1df434e81cb292d233e63f88ce9707096495582d690b3128462542e3844621641714b7f8d522dfc5c18b80a0f3030477a4fb7884243d2725c1831e8d20f6725883d1f6d41de7db818521d941ce839858b0b1a43f2839d0fb0b1243e2820c26b169940b60188ec8a02303040638e289aab00cc6aa4ed1830a3b427d1c183030e3e82795c77d1e0d3ca60c181a48ffb00dc3fe4f0f96960b845ba4f07ab0604626c3c0e91b0d3c161a28b7c8b9719ec38a85ca9dc704cc29d4edb8efa4fc26a1c32500810c9e39283270e05215e42b8d43044a085c8444d4390ae41e410d909e90af0864113822320fd21562868d42821b0afc1158208801b087c19a953f10aa215c4018825001a043276ac18503063aa41ec8e3496cb55b41a64a2d9bfa28b2562cb6515a20f0c5624b65878e2d92651cc910956129c6514e8d8e8e145273fc34703f2376273eceed1f8206247ab4e7b9e823f0c0c18eda96d30f045b44e799cf206340c0818b1d7139e6219817f02fa3b12003c2ad000d390e52389fb029e296a71dc2cb2639389e5658b9f033e289a3f6d5710fd9388e0d18ab89c43296495d8a5a946f388453187b3146e28ba710c7bd14c5386e52a855314b528de70684e514c928d638386689467298c5328a5d14b2296c4ef8a548d1728cc51c8a3f146a28dc51e84a70d15385621d84ca9c2338344fd8e0f876e28ba706c309148d382e19091708eaf4b1408644678cc6236444584670eae1ac2704c24d0b6219ec32d4e078aba156453849178486245a700d14322120c1c1dc946a86471c941914dff8cde58fa442c0ed278d1fe621d94188bbf1bb438084f08b93194c3268498891b01e403f82d8880f107c1eb8475091a101c44287f8838307042ef843f0b924604ab196d0845f0fb411789969bfb2f3c1a38c909beb3b547de81831e752fce00e8bf29be707241064cd7876a29125f6cbed0216335a082c105252605f40c18ee29be341342328e709bd73bd480882ad20412c8e0a68ae695db2c8c5764de5a1ce41cc2dd90de9847018c0814c1f8042040a5f1c7350e621ccc5f14529885a14a260dc0d500cd2a3e5478a032d7e2b8a547ca8f149605146114a8f8286053c5474bf380360c4a45dc8bb0b252aae89189c2943f00f41178066914f222c8e787dd114d22363d088b50fba223455588a7143d2e1612196ba97072e142508b82950712ac24f8a82953f08644554a7d953e29bc2508a7c920f0c1c1218906815f02bc1df8bf2982f305c60d8c28982f307c60c84a7182d190e1c9864297e72fcc1db8c2c9bc300b401580291cf5376639a833a9bab026c3d14dbfa09616ec8204db5855a49ca338c023004a0c4a321c2430ce2190a6d7c5bb085618426d6c2cb254e196a6a8c72506120e94ad247858c621b443c2854091e71c3c1c888f2914f113433184ab114e151268ec19f2b31329e05c80b7003a017410449f58ac227d2610c725074a48325fec4572bf12fe638184f107d6029a5f3d5a1287d2f86076815893eb113425588ad828a067c456854491cf0d1c3978752847f19943bb823f0d0e0b8435a88e7239e5b7c1ad49c1a3b208224d9c063267d26be4fa96a093374424b50499786620c2c10449938066001421192c491bb30cc6538d1d0aca3372453c59502be4b6241ac5af080623723ffc391106918e62268683237648cc48f46358c7218d48ea4345a60e0d145b145ff98820b845b640a38b621c54381409f8d9a1b642ae8d508013089404f4007842e17fc3ff80a3000e002445348eb877a4efa3d0c9210f3e24844e188eb0f424e6a475c9211226155461047a192421e844cd8997135e2484347879f11d61ccc4c9499b935e24848ee88eb17f1265e4d78921275a266c4cb8bfc933724849d689130aaa266a4d7c92111d61ef49d68bd093371e7c3d088eb0d9a18bc3c48bfc932f248447544f98a2e13e24c9cbe724622f824b8c12b2a8525863bd86950cea196a495c5e322ad23362c796730d61223e1fc80ff004d1316081802103d911be17d83e8838b19849e596a080e305e44d789a51372223c4cd892b134a01c44cf8993038a26f42378887111647e448896c0838b1ef44d9899312c2221c884897080e3223c4cd8741134a00b40538573098a26f438987bd2b76265c4d289b3094e00a401589930982233483b8eb11356071419394b5052601c40f644c58ae6265c014802d132636d4224866d093e26ac235888b12221312495c9af12561ef44d987b11382486c48f888b1b5a267c2a989929b5b15cc4cb8dbb132525c63d8921b1381223e4d2888f135625c46d68dd51b5e26f43de89b29b5b23148848dad125726f42b1892a9b5b1ef44d987b12d4227024b8c971135523366d788cd12c125c66da89bd0f7a26cc3d88daf251a2702447c9a5111e26f44b887b1138125c64b889930ac224aa4b8c7bd13665a8448f888b1326) (ReplayFast.packedGroup 6 0xc241fb815b2ab234ec75389331836084ca9289dd03ba3dc482f8ad9159d07767539525215620e40cf81dd1cf62b5eb4d9036926710cc56b8839961617cc57d438d8fa208c489a8c1b0b9109f613d94a109d61a2c2e887b10a721dbc3b5874b0aee1e943d695810d461df4354828704fa332c49989f10b661bfc89a94fb250236e41d1874f19be53f49478aa9071a34ea405c9fd0956280a1c6d4c524b642ac405838d066620e2345c7170f4a1df4626868a9a77297c52d8a5914ce33cc52a4c4d8f6214e43d287ad0efa332c32386ff0caa21dc6dc4a0d9402280c4fe8c4d1419337657d85f315f117463d2877d0cf617425f1ca5b14ba299c6268a548b970e3c1ce8c1284f73dbc3b5827b09d6172a334ca5d14ae299c5138a550abe1c3c334427b84f63dbc3ad85350e2e1df45f1868b19ba194ca7494c30fd933763be87170eb61a2c29c85352ac201048c487d1061224642bd8dc92ae12f8e3d6827b1ede1ec429c875b0a6a1df466586470dfe19543298db901fe0cbc14e951f0fd9263602580a7005a376c6f48d3b024e00c4a564877865e0a72345c299207e1f422f3cc3314b509fe66e856317c509ee7b787b10a721d6c3b785370a6a1dac38b874b04c21df43549451296e1eb43d484e709d61a2c13f828b04621f4443b827b1fb2179c60d8eb70b6e44d4a7e8933062a4c6c033898d05da440473c840724b647cc053802d1d4e543c1138997824e465213fcf6f0ed61dbc3ad87b128a21eb43d4868b0a7214d438b877d0d52265c13f8291126615ec8bd95612312591432d49979ede1dac3b7875b0f6251443d687a90d1613ac35485350a6e52dc29c877d2c4e0a84ab08041132e3cac1fb95712c564afc87f8a7d1c223dc46f28a3aa1ff3a9c87f8ad79ee22b5c8648ad9833e2f2a56bcad90be62b5a4cbcf6f0a6a15ea1fbc22b07ee0bb44cb50ff993e17cc63a84ab187d37ce1158df28d1713ac35485350a6e52dc29c82610efa145c143828f04fa0a3466585e7126644d44c694fb13e24a043459215257e101c6a1caa91a8629f2345d28129f61a2c6a18cde9b7345dcb3383ac8543191c32a82a095532aa470f4d438d52130400994c51552327ca6996e5024e3492554c0131a2636e487f8aa89997350cab0468b8d521a2a2e8c7210b6213ac3e885d08d1729f47b8868a993f327c6658c9f094232b281fc6470caa0a7a3e8c13923121f440204ea7a07e47f4753816f1d6947f60b5816d21b940fe73b903f02e2419a8f9ca21148e0ed451751df8c924d2a8bac6452d3132de30085fb196d3dbe3be86a90b361e94672c4ed02723394081918902261f3a672c80d0f9d16ae35485aa8bcf4bdc2f34a838efa03ecb4e4a7d8d5229f454184a714d516ae67285aa886f10dc20c4e0785024ce2678c1392599337eb9897271b4e33c47038cde9a4b029c0b6845d22e9101e05397311a4a36846ce840719f9179e3be962b24ce3dbc2f351d980fa02e28ead1d516a108e611c95eea3af0efc93a51d5967e13945a04b7996f22d42668c68319a1471e16982d9007a196412a825908dd3ec67d890e6a3871c84a184b69876e2da2862d1e309313ec686283351f61470635790dca37b59b448850ab978612ac5e55099a1323dda840cf7f216a0ce48404aaf803242ac1fe8aaf1399458e32496509947328c63c446f88de009a841c76b210541ae62284ab18f540b638795e88c574b0c222862a9fb3529c3f7906a9a8b16946a24e8f9d1e458a790c18503063c827bcc03720593cee79d818102fa3de279dcfd9030a3cea8d0c33515a1460e01b80331f4d17e62fc95011905456e312915aa2ff084c1078856a2e745cc87f5175889634028b9c121024e3dd43578f88a2cf1aa42d986232a293a3e0658e8ea2c73a3c06780c71ce12fde2f9860117ed456e16d92230a7545661bd8702a2ab2b0c1708abea21f5c9cb8b8b4c9a8f129c2558c34965f3bec8878f64965b351c59785fb165944ae21b929ca2333ec40c290e6a21f063c825508f8b621c84a0d84ff210542160c28f829ee33dc485b8f9b066e423a7b8d0851f060ccc7b85085866a0ce48425087866a0ce48434e7b866a0ce480544339cf610ca6a3c6011a8d43fe09081271f0517e630085f89e87062c7e044a9a04a1abc83344a58952129461a4ebd80663af276ecedd03063d0a315c62b0c4608d4b3850fd960a2bda101cecb04063e6a7adc0cd085e49ba73cc0331eb5269e06589a6886710cc73c8ed3031e3cd287dc2bb05f143d61998f50a0f341e44d350eb87d6029c1498297050a1734ab1865aa1bf0dbc3815079819e41e2005c02d0fce1fcc232956500164b8a835c5b70e052c9610f822720d52c2e58584ab164909a61348b4ca0a71eb48225035a0321abc81a4f6f87c6104a554c0a71c3a1194225c02b0b7610ac22547fb95521fec9fd4f5b806e00d47b74ebd806a00c475e41dd8936414c7b18f6521be077275cc0331d7136fe6df900287ef00f4115806683bb3d3c7a88f5b037a16ec22e81dd286a0fda86fcf4f1eaa0c647ab50ad9e26061476050ab8956129c4e34fe986c6503a75cc0311d713d267a481851fd1306e01c8c1a9d6f02ec719803900cd16460de85909cf739e473d8187030a3ada747d0ab018a033474750ab9cca03248104e2d9c5a3ba405e8e649c6738cc85690aa960b)) (q (ReplayFast.packedGroup 6 0x21666a3885899471aa453e8ca3193e180454b4e6da39655c2037c06f1ce930fe61e85f3187d397ea1d86b49c97197c3328b4c997f29542558a5c976b05b45da4cbb997e32ea716c44524512fae2b2855b17d5077e92381de9a4b34947164df594aa376e2508a569b73118422e8e6c9a970e4c1cb8b529a8b3c5c0c18f889a871ebc8ac4d3b80e60ddc0ab4245848a5c4a425cd8d10963772692c0cb2021337e127829c934f269c83c42a9a15e0aa40608f30871b0e3466f817f1c95337e770817d1d95216642c8c3a99b33bec7e781891ec92abe5578565155e156c5904c8785864842619ce7102e240e246ec8dd15fd283656c8a0d20790aa615490ae983709f43f64a97952e397c0b68ffc97c7040c0778db8952f057c0b18eb4946713b45de45e784fe179a501c05900aa14ea500c4912cc927765018a010aa627f246ecaf315ea2c049598aee8ff73bc476e817f02fa3b1a351c441099517466fa85d102fe05f475f45d19dd206247a944638d523c3cb6a85530bfd0e367af8ef503123f22082cddb020a118c94942b38ba2336415990a683bb0abc3fd413f84fe04fa0b2c185030e3b0a09fcc33152e237203bd4a1027201dc35181dd0efa145c35484eb09da139cac0857702ca126c22085a5098a420c3ad876f0f6204fc1c680ed22ee306c94895cb02b20c244c7915d190e132ca0c87ad00ba02ac10781ef19be2f8c1fbd4c504fe5b9470289dd1ac50e360b284c500ee5604a5081dd0f621d6c2d284410aee139c276877d0a2e1eb42458d2508660ebc48686a929ae0fdc13f8ad92079059603b838d0ae205921c6c0770aee139c27681390d4603b48bb8c1b2522572c44f81590612478c03c915d102212620b2c139210601dc2bb958109da52840ee877d0d521e9409f816505b631348ad853b00b24bdc1c6809914650e363be8bbd27f2459c9e485f9298a352a0b2c1dd0f621df427684e70f5a1e9469283af0272420c09f80770aee5604354867f071a12449e0816521f620e469d416583ba1df403b95810aee1eb43d28139210613b409f87b109ce34941c693c1075e059469d438da9420e32692d6610caa332e4c78cf0983715dc0ad4c179ec6063c77c468b8d163fb40be8fa097ef41147af818b1f9126365fb8c1702de263260bce6502e240925fbd0a5203605b47444b7fa45a5112200c4611c7d059613f8c1702ca1abc20041659d2242940b28fda88033ff475a816521b90aa67d790c3212a3cc4003c123000d04f6184840080ef166c03b813d03ba0b6c04c413d8552166c09e4ad995b2306c752815f1fc92c1e0b481711c992b660b0816f15b12abe587855d160d0aa627382a90e4a2fdc21b832b065e0c94a50813909d61aa403b8d452b0207743be859b0f4a3134665853b22b6423c5de80592a2a53ec9e492811a851f460b7816d1d4118ae090800a827f13ac2d887d1283504f609c807705b63134ac5908324ce0aa407f84eb0d523514392813d0f9e18ac08e813f0f5a2aba519c6a90bf23a9c5194aaf8bf23a9c53e8fb1145d13162d28a0485531aa403b8d4509ce13b409c810301de457427581dd0efa166c3d28c4d210633c4262941b0552533453e85ab1c3d169e0198faa827b169c09e42a9827a01de0ee82a9012e01dcaf585350fd92aa682f90d902d63ac24c6c16b1d2119a61b983ae855313ac27385350d5213043d885390eb61dbc3b587170e9607743d687a915520aa48be917703660c54334947d191e10f417c8aaf29fa36847b8898c955f45f489a94fb0dfe1eb432a838103ba51f40d98a7d1d4e10bc7b78f788cd31df43e8898f0b9e19fc54142a983ba1c5c3b585350ede1d6c3d887ad0f522aa427386a90a2e560455782a917c619a44968cb2855314d426087ad09ce1ec429c875b0e2e1df441c8c1719e255c422b8f2b055257e401c8432955f1c5c29a84eb03ba1dac3b7875b0f621eb43d48aa92b0214e43be86a914fa3a9c41c86af0fa2010467885cf1e562abc17c857b2ae2115c22c8fe8955f139c29a86a9098214dc38b8b7f155e32ce5fe9570982f09fc7fb90d902ca3ac25bfc6a914fa09fca528cf127a2305c83590ab072e470484c4aa98d5213043be83af07622ef41978655226a59848be8c8f036653ec21e82f9196654545548b7f14f910f632a843c96ff004c35484c105f22dfc65994a522e63494b715087942a0b84510507da28a1a7a159c2b320f93f663be80fb02b1001e19b80069ef3496c6cb4f6f8d52305c35482a9076e42aa75bc0331ef1395601b80331eb9379642b8e790fcd376e0828f4a9ad30a3c86744a98952417a679c9fb19cb2b741cb8b0099c72b740cf8c0899971daca144c4d80ca507a0eec59b03b9306e0b681631ca92ef65de804097ef1df42d9874322ba2ef61928cf090df29944378a2696172fdc5de4ad982d63972506ce7502ca3f324eed087179924ce7b1904903163f3241cd5111017369c6c981691ad11a2e0c081851e9917466718cd887ef202c50641dd83ba1e943be86a919c909ee219895283bb07742e887b10a7214dc38b827b0aee1e943d695810efa1aa4a6b9439294209f4ab0804123120c246e4838d88662be45778af315ea33cc580427da26a17220eec27d04f65284275868b0ba21ec429c876f0a6e1dac38b85770f4a1eb4ac0877d0e9e0e3415095610082) (q (ReplayFast.packedGroup 6 0x366466e8edd0ac227ecacc8a2e9dbb3d8c82c84f720c533769c08cdd0be6067c5304d99987e31024cdcaf914be34745e648c5828252d48bb80611de626cc0fa8edd133623145658e272b322e324cdcd9921b25b642c690da918b3a941cc911b14c6266c4624edd96862d3c50a84ab0ac242ba752cb4d0732297a6a5d3e127c62cea420c4c10c23366481c460f83ba15f22d3c30506cd13a676e8c0e83bb0024a5a9107118e1c7432286492606076c07685812c46055ca5e80790931042633a910680e3060c79740098f9615f40048071021242dc881815318f629740e18af718ae2f2c08e965c8387159461d41098afa183c03840ad8e2e4c0a038c0091812425463d8c7d15ee0efca2788c6801315f442090df09d2440c004877f21b640f42c681290a9e160486c8cdf08e6120c24586c90d860df4af590d51df63c7c85290dd219a3a94211822503b9002627488410afa16e4184910321be1dfca3c854f0b021a644c786110f92070c3ae874b0e7e435c8f5807122ae2cac00486c12b6208c4b6284992932042495140098d321b2c32586732bd6461c1d983d31a960a9405682d7131a3a9c3e895330b4e0022595ceb516563d8a6a5ca6914ce29849ee8a5e8c2313a42be85810d32437c42087c90b7251e48819149131e153c36486c30d7e1d74b6291fb21ae0fb41598a2116720e7c5bd45b991fa299c5a98399174d13a686f88410d522d0486d903d0f9204a42c6874b21b21b2436190a521ba032c21884e90b024294112874b0d52120c245942114f63bec752807124e61844135908d0b7246048384b41a202352c5a0839f182544065238a15072a299a86bd657066140e686d903d0b1a436278ec0632349070e3b686b70d7a1874198865b0386575a6ccd0390b12162c86b48819f26060c78e48418afa4404307d1ef0b0113a611282e91082220430785d309d201c46cc90d49b5f08846d7424f849e009a880c8c70afa19dc3bf80ed2d3a1a642c050ff8abe2c0287dc0ed2d39437e86f85630ac2311286fca550abe299a867c77f240142de63d8b4b073e2972857c7d12bd63fda84cc70d291140e681d85872071425660496cb18f5346668c8c78a11f31ec6048391173d337e35c8cdea10b19dc8f24e238caa191c2d985b70422455ca9a843c947f28fc6484d19979613946044a4f9b52057c68c4a3f949e388c51f508399222f3c1a38ba2a0f3521c83c4d2d959e34b456e5079a3225af48ab506b9932301c5e481a318d938ae8e28abc94970c0c1e19234947328e40d18a4a9953155c2b08ca89b7336e415582af1c5536e66dc8e30a06b029c232845d1a2540be0538d172e16117c3648e1c863f247442481d7063d337e35f865a86270c4c1918cdea0373cf476b81831f7d3fa622284410d9524ce7f48932a02340440c281831e4940467cf81871d9d3fa67f4818502fa3faa7f4cf4b03023e7a063cfe9204a031c73a4fe9819603147484fb1888256da70cc0a70856107c70c4fa1981e13945e74f79978a0d1c5cc4f71807a16cc4a989b1125a067cb984f5da46e568a1bac31106ea4dea76ec3b9179d38b62b1935a8f0b1e3c3c2878c962b4744898878c961b0074b564a0b961a127c58a49f98d52282c76e85b30b62029c1f589f9291e14bc7168843143636ac4a58cb6943716c42d985f9143638925edc33717b527e650586a9088252dc2bc89f89e8b1aa43e548f787a210cc47b42bba5420aea782c04921be0eb2163c2c7242137ce35282571be60b7215cc2b9058a196a779c6252cfe4eca778c3452e4a3c12191c3232ad123de56e8acb16062bec47b8ac290fb21f42044ee19d923bcc76fcf5d03123f1a764cec91dbe060c7a24ec982fe05f476443d586e20f5268ac31503e5328e0748d148bd317a42d54a0b8a5e1aa477881b31dba14bc35487cd0f9e044c50585790a0e328ca4983a502b5328e05383eb0b661aa42d886230caa1bfc1c483ab01fe0cbc7b884330b3a3b848878ca30bf244627b8c9530b661aa42d88623165a074c4fd4ef18aea1f32505c7ad13f314bc77849f79416283c4fc81a313ed3b7629786a90f9a3b743be87451779022e210808a930300744c046fb8dda1bea6fdc71d1bf52aa69a18aa89edf0edc9c94907876e241a795c07923d934160778d049a2b048468a4f178cc221a212fc07b04bd34ee07c8d3a887b193421e4b2584462c924b0c1352a091d3e2d9896089bf16943a7445188a2137a785c6632cb51eae1bd87aa8c0700ac30141778cc605da045c0c90115002606780088d031a04a3d4ee98e4a578a75fd085216d2c5e7858b171d7e06147744367877e0d9a768c16302be345a597cea102b52aae5978fa31da10d9e55583669df700dc0188f2c99cf0ea49e04a1b9c3e339c68d45a7806e169a509ca1b1426068c5084ef59c362972778c6a90f993b8606b96e09dbb1e4c3b287ce9d431e049c14db9855a3a0a65dc857293e2c9237dc6fb0dfe2ef2463c57d0b02114cab842c9918e16fa12fc2c904bd32de65b8cba929736e44a54df19d423fda6dccdb91be13b2e7de8fcf0d5e3f220f4c1e923853b1e81a902e9d6b049c0908f869bf7590c9e04d778fa226343578ea6986730cc0b0816f1b0930ce6fd81631aed2aa61f6821106160cc23e8caa90fa230ca750cfdb0d5e3ff2744c37b079d351e623856118f9) (ReplayFast.packedGroup 6 0x1d34ab7501998f245945cf50099e3a07fc9664e879b723a1a7dec1c7042216dc66f4f538e823c0e26a851485570aac7814e69a16a45648504e65a03e399480e901920463d4c7de900900520ccc10c8f331325318e3c0967a97f30a1414b865a975f1c4c3a0852f17f12de65bc8c90960f1ca46314ad9a40a32645d78cb0941b283456c8b071cd149367f5924ba092057c75452478b16161c73981671f953abe7fc8eaf02be418a812c67d2bd51406284850091a33be480a8f632066001c812427984f21794468504da48e4174214904ca48f10b4213904e9e6704a47995233885a48ca922cc03189e13945e2523581b60b14027523388524342915c03300623b0a1c7cb9f071e302287ad0f51ea9456678c8f8b000e422a781c2af1e0545168a29158a453310c1a38bc29ef310b4a584cb19ef2313a654cca919613c26a4d8f08826b04d496652238d3657f245dd2df117543c63a187788e2343c427b8fae863f1c4418f5221abd61f428dcc5fb2d6a46e478b4f5d91b2488227ac3bd1eba13d2910c5f11e2d47f624f96a4984b325c60984e517a510de21b91fc91cf1c2c47348a78aae229a5f4cbe91849352e9f08d4b1721487eb6a8c6aa43b0f0c5e445cb8b962e441cb8ba6914f247c48d88a712410b2632f82c8a403480464d52139892128461c509d9f86059c7354e919d0e40640b6909c9ca3484c748816d02c63942748cfdb02be3a42909cfbd204a059c732520fac26394e907816d02c6394a907d20f1f7d3a4e749816d2055483e0b38e66882f009420b5205973a2f241a38c6c97cb1ccc5f25201873a2ea28fec3e5083544963878ba4898f131c2a24bafa49652e25aec66d16852d669e993b7274e2d6241bc6a12cb1190e5d7839916b909d61218275106e47e48a191248a8f113432183930a8d458e2ad8c429df70e4c5a44b7187265aba170c2e116e12fa60d18be897cb1ca439a8be48f3b091c1de879c8a8f1b3c2a3425584aa3bea026d3b30099186e102861b2c151b76183934924aa0cfa31fc30522c64d6a2a3c6dd0dae1b7c31f85469077186441d93b6898f131cb5151f783d648128b1c90923f2243c3b984cf0aba58b218bc8c90e16197c30083170f21217e1779243175a5754a1c915722c51b8631992c88c831e2c48491f9029a15742a285430c821b8442f51f3ac061ac28f2c3eb23a31c749814ceb88b2115c1b180268ef3198c675463f8ef218fa6dbc087089236da86fc6f121bd23d639083f907d25a5c1ff85f111e9472e3f0921aa38b1cfc38a9460a3870094339845b0cb50bde12b82f6a25704e489551c1a0be3fdc0af8eb099971e0466551a5a99a28ca787cf0f18ed46666048393169524062ad8900a2470e9cb214f2fa2463cba8cac4752aad45ee39f820ca2e753a45fe41cd84b60c3c0e651678e0244c2003c0c1000d456e19a8bca81574664055515990b231da658ccdb0ab632c2493c06b124d451642c93d6a1c735a411b95ee9feb3fd40c090e284f310e413c8a1ea2634c641c45119a9061542880c5f91902504c64850efa07e0c9c14c50df8dd21bfc37e8bf88993018c02d84c89e8f1b2470a4bf79e8e2fda582d61526b9282e5828a0a9e933d247e5904703163d82836ce09049a532a820d06d20de410474d4d75844635d20c6c18d1dd54366324864f0d95435e24b95b0a14b4294a325013877e30024e9c9d3003e561a7f3c423202506367df818d20553d1e7a3818102fa3e6a7a3cfe7030a3d1a85bc17f02fa3b0a697c3351a5d3d269ab8f48a15f2ca42ae8b1ea15318044c1509382d6392260bd011182e59e2734ce6902ce3f02839ce3902de38fa82dc7072b9d30663008ea6947f306465a81a317b102be0578c2d15c60f145dd45ab8b5628fa799c1251e65404e218905a9e6704ac7aa4f31824e04847c24ef79e623cca2c4cbb70b12162c2c38ef7055a404a798cf310b1a3be2833c6a705b11b9e37386ef0ee1408637984f09e5f0ef4917430d861a55c26f5c4d72d0d30c607f8e6c8bd317c42f44a0f944247dc5074bb7a1524fbc833902089d313a46184b9588a61302529ca53172a0e5c5db45899bd642a42c49093055a3cba833c587204540e63b187590e05235e46b89c296170f141df8b0a98632f3c6188b349c3740e470d85870b124112832c42521dd3abe7578e730b163aca830d07320c2419c2c39064985f0bac61750a5830a061c766509582463d82846c1831e29283e50783c1148909ce139949c99670cc4a268701196540e670d90e30b16411a77dc20705ad3bce8318fb303063cca715ca511c562aea70dd0e921ca16348244d998e0e4e7a47dc64b05ad170639488fb0ea10776384875080130bc400485c103ba441c33a8c5718ca31f461d8c77089a1a0caf6855b14b907762e0800903ba440c0a084d72a265a1ca508c5718fa30ec5a58a5d15ee351e5e58cdd810e2d5608595991c7e05bc724499ba19a23160b690368ff3122c3fc82d68b8317042be460f9c3615842ab8c388b83183c00491030b822c0c534819f2a26311c6a395eb25122d522e0c60f22060024a5a910709ae544c38e93030c8a192432e86752d0e48341f581db294216042e08af3186e317452c8bc70d0612ac0cf8561078a4f622e0c141296a1dec39988c5061255e44c7938d07661d74a26879f039e247c93d899b0b82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3944111819f02920ecc3cf89210fba111c2cb8e8f0d86491c3a6cdd507191b0e0cf814901963abc0828fcd20b20b344c983372029165e0cf8e5509364a9c36185971a4a33647f3874c88ff1b2493c8105248e0e320a4c12302563d82054c00706b2483c80c82a500921e0423994591a5611fc4689205020a3bdc7198b2b01964c94054814927fd2b162be91ff0b01292e525818b030a3efa525cf5503023cf24b5cf591c82057c7a047d7ab823f723a7cfe91dc518a698e84328c07406c3018eeb03123d52301c17f02fa3b02003c0490f0206cc47b8006841f0cd45674109a51e067c5618aff15f62be43eb8ace800f06cc024820f22ee524c03180070f9e441ca5a864b2c6a1f343d683811d4e177c0ed92f52201001e1078109041e45dc02d806101da1624a49917100921e043e486972d9a0bdc30193c3283a337c0034603a2e21a5c8bb805b00c2524c2bb92bd1e3a001a17bc78105ee1b0432d4007a93206cc09690972356082422586110c52001a107c0490f02083c30187cd0f4a1e543c987a901f616246314603841e1f3a2c4c0810a9e0562107cac70f662b1c33a8049041e4a44ae590ed0afe318c07691e2841f01241b98377158e59dc33a854f23f6083cb0f9176841f012456386750a9e318c34c858109e647ec0aa80b906f21d3c2a6837306ee06cc3c08d250c06337c3c98ea122d213fc289835922fe3adc8bb820f023e001c525858920323a5c21894b100523a1c4b545899c3616242b08ac516f9292e8308a4a800f305c0034ac780921e041d886770f921a5c63181cb0a9e2f8247bd4cd21bd190e321839d073e2cf242fc85f0ac2158c587485f96121594594462997b215945f8447f88fe337a301c6b70d7a318a191cb81170e2b1c2b28c1680930c8c02483ee864701241d5832280eb37f484a8f431ead012603a80492a2513268158337201d0f8600e80150036094c9bd4075825a01d402486290366172c1f094392d9a10cc0ff81b3207a3f94671843b829a2bd21f0c049064718a405ac1b3141901d63149215009218a4186877f036601d43e487cf0f521e9433b92cd00b6013c50640758c5201240d987212ae22834324865908b2493c92a81f12a51012605a83ad0f2619f408980490c5201d43e687a50f5228cc1ac92cd064615e4978843b17f255441f0443b899206cc8a288d123810c8e1d68113009201d43e687a50f264b3402d8359025a1ea43d680b50cfa18a42bd90af13660c8c695824d22810c8e0d9920f0866234480c8acd019649348e084ab234101d605a83ad0f26044c024862903661ecc2be84d5025a4564278832300ea2b52191c0b50afe0eb433e8113009218a40d994391a5609341e88ef106b223449264075816a0eb43d9857f0afa104487681130092098431481b30d921b0c21d95b708fe12ec03a95d51c0e0f447788fbd06b2234430140b5875a1e4c33e8113009218a4ab884d70c9e114c05a87cd0aea1e9438186fb09e24b348c492fb00c60184a54832328a617bc88a40b5875a18a4ab8845908a6193c26b87930cfa044c02481b30f661604749812d11ee0f3c56a80b5287202e48b2885e95ab0f3c92184331de2386c63c8ae309ca2b5247bc3ad025a1e4c97887b32ae2114c327867d00920e2c0d992a7201210ec3a384c3225a23da749c3ad0c5255c422987b30b021e4c089804922b1352e0a68ae88ff704143fd845d071918a60ad96230a9a3a4c1d586290f9e52d48bb949300c61c7497746299d260eac0848e930756352c0ad854f161a05740d987c90f5203b48bb94932452055c03090df00fe072c0f68cdf0ce618443144e9382ba03b4a49922921be3a4ca8987cf02ae01fc0ae925b2d213a4e076815700fe0574a4990df245245c40ad854f03660eb433e969d0f521f34aea8cdf07a23bc470d90191d2642e292ec7a50f522a0a92dc6bb0d825a7292ccf1120513c9e7938fa320953b6679f81831db142560c281811e7d37f681b8f8b02fa3f8a13bc0b904ee02da566cdfd159940c672d8ff91d673acc8314fb7885e10b47db4f319e663cc484a90309e77016c9664e659e7639928b2d1651d19495600e802121fb092c0494b27a1fa2c9a927c05d00c253b2003c2b3000e2b1a914c0ed1b9146964fc8076a1db1a5c34c857e9cb743b472d816d1f9543b60b181671ce542be14b8edb009d3c96836949e8e9b1d349d5441188223a32784c50523492b7e03095f085970b2c6954ad195be068c5684b35965a32445e78b3503462b9a0ffd0af0aae158c5904075a9d21a6404c80930cee355c00e801b00ea07fc241937b0dde1452729c2ab1e1131d62768cca8c070acc853909120ea43b47cf8f2521d203043014b07960e3262525d01919322e7c5ba8bcb149631d2468c8d11ca5422e9148b96a10348142ae8c1f992e2e9c1a38bd28897112c8408f8b066e422a107c20f0422018460f4eb382be3aca8b2c50f22d24624189462998762e7c5a5862918e53a5e818816d1d2d3db628a81db09e102d617781130169112e840833506663db2105c5e504150886110844a8d7319d43bd86b891a348142ab9018800f0aa400388d0a2b3141467850978b9616e412896909d173a2c0b6901c800f2edc77b858d1f66425c00390c6a16b4bb4b2082108d731ae423e40cb9ec639240af8f4a814b032c052501f866a) (ReplayFast.packedGroup 6 0xf3c17b82e6868b029c1f585b11b223524b93894b17b6362a17bc3cf24ee067c6858aee85cf31e40578d0b147d097e003832b000e02d43e483a50c9a097c30280690c9a19541e78d1912ee0b541a28d971c06162c702425f816a001c3e483a529e2097a154c2a91b22048c6a442a98242049c6a9425f80d21aa437b83cf21be08f600980a7005a193432a85b30b6e44d4a7d8e191f620b648bf83450422378c6eb8d971a6637140938db483ff2f3c2d985b704220ea46ac40b5836602d2065c60f228a0aa205ac1ff016a1dec92440b5800e032c05a87a515a902d606581ff016a19a41c580070f920e943ca832b064a001c3e683cf0e4a45a427f86a9062a4d9c12f823d0afd097e9e0920f0916124469590d704be3a3c1998acf12f20d3211ec0072782483c9b38149062a15ccab8880f0cae193c22c8363243208f41528e5104460b9c8ea8c99248a1a3cb57898919c6261c82a92728197001c39280cb0f4a19a40ff80b5064a1c0c5de832f06561eb417b83a50f2a4f049b380070e4a1c0c18a800f09ae37842bd84950916124469590d71d1e097c1a6891885ef00e489883ae819719a43e487950f9a15f432b8792816b02d4003872509aa032c18483a51ac21f22065c007016a13543348725064a4e746b08513079e10cc69640b58cd207fc00380b506120e943e796cd0f921a5cb3087a5276219644c7913100ae00ec01e805305ee10cc4a3885f056502d60ff83af0f2a19a41c580070e4a231c3d487a50f5a1ecc1958325065e03fc9b3800f177a59a40038725260615ec2198315241e237448c82df1582386c30780cb016a3aba48cc919158e396a46ec483244a394448c91c708c632a2334c0070cd22b9c01c8079160a0e943e488dd0aea572c44c4b059e562b9e00387250cd2135446e83a50f2a49743e6815b079e153c19280ed0ca213fc92d8cdf24823bc470d8d188cd319a403c800722be23741d28f2a91bb07fc0038725075e1f243d28ea08cd3001c33483a50f2a001c392925d0f9a19443c9466983fe0ebc00387c90f4a263c2a6866904fe4d9c60b88dc95c705140a18c0695ab0c949ce40b5866a02d2563cac715fd2b065718b1f161209d45604ad386662b3a564c5130a1a263a563caf70a362bca505ca0b164d2b1638391b892d700dc01991831caa16347d449199ca2483c92689330196048c6c38fcd1cba3f4c135800c919f122c260480fa54e122c89447d787820eec5dd47939db62b121d4c3a916d62f3a3a7c67323011ae674590a685cf052417346578cb255c2328c6510cae192c87d454b82be3a121d4cbcf15922b9a1a6ce791cca2fdc7a4842d1e660d3452587d6869b0ccca5642e784460b9c935834c8293049c0a442858a0e1d3a11ec0bb2afa3a3a0ffc1b303fd083e5678f6f15b907fe00383a90f921f3c34b86770e4a0e8c3d28a830efa5b34107828d050a2fe411e9367287210cc16c8acf15ea2b7458083071ede4d1a054c1ff015108f62a59172841f001c1d487c90f9e1a5c33b872507461e94541877d2d9a0cac192832f0e0608f414e865b05de152c90793671a5210cc0ff924d041e032a11ec00707521f243be87250f4a1f3c34b867707462a0c1928703099a5b341c5823d09ae09fc9b3893315ea2b7458081ff159e0534467404f874648a2024c0ed0efa1a5c33b969c800f013c02486b9000e1bfc32a9401070d1ae602786550dfe001c02486b902260d5c1c487ad0d72013c00381130c9a1f34421809928425c3430246b98f921eb4027800700921bfca009666809f001c024880f0f2625ac3c9804f000e012435c87cd0cea1e04a398d6d2cd11ae6024880f0f2650dc02780070f024f3c128867d28721f341e98d6d158a1ae49c382ef2dae181483c89188f27013c00380490f020e9c56987930f2a1ea43d29551158d2b4e024804f000e0e9c3ca87cd0f02025cb348ad304ba43b426e8ac495a759a4b4390ec959b1adc35e9550958f3cec048404f8092001c407804f0f9225ae1f787ad279d013e00383b1052e01243c096cd0f921ea4027805b17c51bee37a86fa91a319dc803932d01f21622407c0070d87495c8bb40a985662b0a003c007015206cc361835908fe36446b9815f1a0d1b0e00380a9036604b437f80490caa0e2437886fd048a1eb490a94cd0afe15f424a85148153001c05481b306b205ca2cbd15515f90cce2cb8335066638f479c815f1ea1165e4b583371d06403c0af8fd48153001c0248781025a06cc2cb843301520e0c58286ed0dea3cea054c007025a06cc2cb843300720124ae980a90f021f3c3e687a50f260d648c489331cda23422cbc0a929cd0dd68ba829923be46a40f843638cb634ac8ec40a9800e06cc1ac80a902e711fc90740a9800e012405487ad0f66599c37687a503661a5c3c0812d259a10cc02d8b052a822c441d840b595b6146c56940a9800e02d400380490f0206cc3e486750152574c0b9825723f60e241b1831106ea33ac2bf4173800e0d64907847f06b204b400380490f0210cc499803904ee23440da8d2a815306cc00387c9025a1e4c33a804907161e041d9836f06e22b1427984d51e1245a438183591ada0f4c393920f0cb6326480c8447015232c40b9847f95962bfc1a38ace82e70ecc3cf891b101e111c0cf847f0b2e00a473a8e3902e6491c0c487a28b2f)) (q (ReplayFast.packedGroup 6 0x5b9a1fbcda7132e37b213ec9a10bcd0696178852f034a5bd402788430ed6137c1ab83f7206a09f421e87b10af909f6297804f04fa01dc3db8a74887b0bc40d28357009e5bd4421876b09be179c1fbc0a70b6238746de8e251a2e16ec22f8a7086af166c178434d814e107c2138e12834b16cc178852f0716013c2d881a50f6e1ef40348a5f14c2296453386670e1a1cdc55a41a5847a126c02785b10b66069408987b114be29845318a1500d219ac2f986890bf9069617882ab047a13040d2852f009e29743e580770aee2adc2aa8a92834b08f42d985b505e214bc408804f014e00b46d38e17009600dc20f876f0ed637b47128227024e06949a28d6302fa060c6c191491a7d08f6155864d0b62191c2d9834d0d9608f41ab9035188230eca8a8c3f29c909f690a8c8f04fa16021abc04f29d2530c90a8ef4847b0d3405383eb29fa08f42d985b505e214bc408874b005a16c42db8da71c2e3774a638e25006e08943b78ded024e48246d794f910b636f41308d1506a50d1619781f2864f16c419385b324362a9c54e8a8b1566163c399870d26150c9e48d89210fb61f742c78aa2864701dc53142e780b2014c26142a18f6e516a11ec04b1b42033c6c641ff8542195437f917703fe0e1c5a041ff8542029c1f585b12e3236cc5388a2903ae285a08cd1d713f5034601b80311a6d013e02782ab0365013e17882ab014e0fac378864d0dfa195437f86f70b62191c2db80d10882013c08c94cd1072323c3b7876b09be0cc487792a32302017416b84cb0d521edc8be806907a6461c11e4119809e0464a61898b05e2034415585b30b6a20440278119298607fc5038f71135107fe02782ab0232530c01e86470b52193432a85b3253e26fc4be89a9136225a42b181f91b9d0466410880a809f0bc409c852f009e533407f8119014e16cc2da82f10a5e2044068804f03fe107ca66832f06560fac323802d0caa16c400994fb05521dac26f829d221e0c8c2f082e70fc621cc1fa43239a3605b471242e7814e0facb7285bb02da34020ffcd9d1a1e05b470b404f85e207fca49804f06ad07fe06880dd03fe044c04c41ff85e204e4155852f242a0b9c07f859d05e21dbc15586550dfe52842be80770f5a1edc1c481fe85cf15f43d68be281a30bc429782f10ede0aac32a94a1064653340688839191e09f42c080770f5a1edc8c381ff887a07fa068c2f106465334a50876f069a0aac2d985b7065e0b9c647827d0b021eb43db87b1087a0c9c10880d106890ea68a287d0869b1dac178432790be282c70e432386460bc4155865301fe1674a8f8c1a86470bc4155865328021fb4a1c827c85ef08d419842e785ee2c6a155c6f70a6a437a13ac39304e90a1602c8053099509168128796841f4d9c024c091000e012412282ab041e0c243d68382841f012412286970efa083c06d964a841f083c122877d00921a5c142420f800e0244122877d009250e417382ab0f661a5c3d6843319ca592c02e83232cd2025ca55801d0412083a191c677262a488c85a820e85cf09143be869700920374b2542ab800e024491487a50f5a263c98d91872b2e014c98c4285a7da592a12fcc331b5235ac0b48d94848b001c392809103a5012604880491419083e734844b1ca62d8a024c049000e1c9404881d301da091412f854d0efa1e944c7925a809302444c680070e4a074c3d986970efa03b412285890092097c2a685750aee0a1417387a5131e0c9c3288b0d2d3a490466f86730d7a2d04308912b09d631349339041041a0aac1078b6916c50b9e0038091048a03b439281d304be15dc142854d0f661e944c7865124820c8c57b87d7016b02d460b4285a59e01e4af3815684bf056ca0e918680931a5c4688048848b024400387250f5a074e90687c8836f00a4730410998f2278c2fa89e4816b5a6c4628e9a812306cc9b380908153193432382848123001c19580b5012216cc4f880072dea02a43e7811305f216c4311864d0caa539c16e8c8f19ce0bdc91283448123001c05a80a90f9e0e9408985b10b66188c326865529ce0244673835729d20b6412281d3165a07fa048c0b5014e0fac00380a90f9a16c42d986230f9e539c04883a50226193432a832f221e0bdc79582d90b6216cc3118a1b03fd02461d281130c9a19540848ce706ae037404882d9048a00540ff91551095042605383eb0b620cbc260910f0aee056c17b40a981520cac00340a984be02d432a86ff000e1eccb6680a92dea279c36289f1036e0e8c1c483f1191e10f41a280d10b6216cc55f885f205e042458441b7816a02a4b7a825f0f665b344f886c513ce0ebc14682ef068a0b9c79580d110be083c70240d1982e067c81a8c3a815302d4003825f0f665b3432686550dfe191c06886cb12ee0b541a68389191e0d8c0db827f1b4e4044054436380b2015ca03434d875e195432682d5069a53a4a1c94c3242a0ea2068c0b529e2001c12f87b32d9a029c1f5864d0caa1bfc37b85b10b6616dc06883a3071245241ab82d904220cbc88783630aea281486f4363814e0fac2d8929107ed03461d7834d245248541b18bad01a20ea612280a886c716cc2db8e230422122c9c4434d8caa191c43b42e7a42a0bdc13f8da684bf001c19580b504be5bd400389f10f921b2436283a510860b9c1a242f79da2360c0b68cf885cf) (q (ReplayFast.packedGroup 6 0x2c80345b5801625ca2d9c00b0cb516c600587028b531984b76459d872e30422c5c3c117a9151e251926e8a73053457045379b4a0c8a1a2c145068a23049cb8bd085e30bc46484409872e301a1ebc3d7081113d61cb864089bf112449284a1110e224423c44c3a4361ccc54544b38e521cd452044b18c520e22225c14d0a8d076634d81d8888b48745b9443d876e4d1a21dc1452c4a309a20fc1871f01101e005877d1a850fde57183f388762b721e1c68f047a46ba1b1ca65148e13945174357847a1e7a193c677064d0d362b68af0868b1ca438391132bb90c9e98d8d6d11850c8e55f839f16010bd633b824d05de21dc9d742f197d23382175d47f29710b8607693c285b7051457642d380161e044c792cc85774844156c00b01aa0aea055c0992c1a017405542ab844a4b52154c397181d0a8e9588af28483002c120429d85c22d1a148ccc30942334a13ec729233902aea1c809701320b4c00e80aa84d32ba41dc8ada84ab1ca43a84241ac1a0a4491a423d93f60f1451741ff96020e7456541df879e10ca0d4c00b17f259a20a3c6910f3904fe34884f4814f0c0c053400d82420032026c6c7009904ee0718f46824f0c1c6454035844600d2089c6a104a90426350861a81bf15648d992030d9a113436c82410a8103462a9888c81530c247e2408f811e4dca053c3c31cfd00360c2800c811f18dc31a4069824a264a027c0c31a19012e2118d54806b0d0465d402f8cde245a009c5571159002e1ab81b3009e029c1f585b10b6616dc1ab800b00ae00f401f83630026369cb988dab13ca27ac89b81ef022620a44f740138016013c1ab86f721be280c2798013005e16cc2d8810900a600fc01e8015014e16cc15580930ac211946818d0f0baa24e2017c00b009e0d5c37b90df140613cc009836300a6005405380931a36037c23289308027013c1b1803f1c3200ec009803d005e029c0168d631b9e385c712812104360f5c2ea887d0fb1002e1ab80690016013c0538035011e012c67e8465024e0ab2025c04f05e20d5c034800b006a023c053842b005a012c06f81a9055a119426f91351f6202a42f080d119ea33dc0908f2881bf013c0b7816d0122342201ac00b00d20bc41ab804f006a40d419182ad01be33f4093c1710122364a06fc58b02da344a01ac5f1009e193432386e9298648542f381130f2e0264b0682db0d9627e465481a8801701a41788357001600d46d5804b298a013c50280a7011e346c232892f09be44d42838ddf1c32359c06f862a811f530ca1092150226179a01ac2f10966002e178806906ae002c6d582f105ea08d42d8804f0b661114aad80a700d2368422e972306ae195437f86f70c8e023cb8b829d142e23dc04883308017029c00594c51c3e11742c58a6e80170bd411a82130b62013c2d984452ab6188c354813903fe287cb91804b014e023c09d858b1b9637a46899135006a049c0b6834d001504ee32a8647053a40d402580a7005a272c5378b5702da36c46898127084e348c13e408f83fe013c2d985b10c46194ca6182690132044c09f406985e204e40348e251b4e0d5c09d844109be051c68b813b014e0bc409c80691c4a10ac6d3804b06ae00b42d885b71bba178404794d91bda049c0ef805d04521a8c6e786a9006a48fc6ba8261068a37e20efc5b10c8e16dc2da81f103de03fc1979446828f012c05383eb01ba56e4a6494392842019c6c184731a7e0984109924f03ce05fc9fb83152dca077c6de408f814e0facb72808e82770bc470e813900d238946d38357009e029c2d885b3027644d470b823d093e117c68b814728720bac2e48a81150a17d453f423d814e0f5c70e8e250856012c027864d0b62191c2d982a9196e0fcc365887310ea226c3f984b108e611d469f92bf2872360c1518d1682773874712804f014e1934323813b047a1b2c191845f1a2e051c42188208647013c63c85b10b6632b42fa8cae80d3369c025804f0b6216ccb91862303fe111417a86a92ab6287c10982351bda049c03480a7083e44d470b40699b9e00d46ee80a7005a48fc93982612e164f0403442f5809e5c3a175c04f01222082156cdf7009e29da155c04f0b6216cc4ea89d10bea273a154c04f0b6616c465b8cb905d632f213ec45d096909a690a864d0dfa5a1ca1180db03fe355a11ec04f154107fe027970c835b001c52e41a5981a28641ca8ab2809f0bc429a81b3009d023e32a85b10c8e0a74b858b4c80d337746e782ad1a7d013e178806909be01a411e86ff034a07fc19896eb04c216c42db93e5062a013c178876b04d200f413e803f1c32029c016802f0076004c15487e30fce207c3f880390e96101c0d683f7206a023c4e6858b1a2506b62c281ac84d301a411e81a503fe0bc432385a90556013c297853704d20c8c3e541ff85e201a426f8069034a191c2d482f10272013ca02810303fe006c8a6427d84fa089c10d8dc084fb37bc10c8dd084d31bfc198813905e908f63b782f080d306941788517009e1bfc323876f0b3616a4297823d093609a4198843d0f6e01a452a8a6714ba157c1934269834a16c42db844b05e214e40d2859b0ed609a40d286470b5209f2134c6550c8e0a6c05383eb0b6237e46ee8e251b7a5b9413443f7814e00b41fb444b83e607c4927903e887b110432a85b10c8e16dcaa394d700ba) (ReplayFast.packedGroup 6 0x4832065c71d0f2e19d432586490c8a52d403680ab0afe04ec26a92f103b6032c9b3851508221d040d084990352034c3b441a9a96a188c5068a5d0b5641820d0c48b13663854a5e92a500ba0094506820d13ee1fe43d38432819752d40ed871d0f2e19d46fd81a1032502ae38e8745035252d415987b30af206a43d8806d193a52d44b987450a0e140c296853125ea207438e87b10f2e1914b2187b30ef620a426094b501560c4c51b40ab83661304506813d28725834055832108662aa406543139c2217a453e90e685674d9c156427581721ba405941a98f521e542bc813b00da06a20e3cafd076e303a0d4c9730ef60c945f983ab0ce21d1426a845b03521dac0778312827704ec0e381b312e60dbc3d984d50e8a19042bc806d0f62001c52e84c104ea29f44fd936717ed09d61ac8a9314ea4e0451685532065071e3d69132827701b426a871d0ef6354413a85b1125e13fc3a38513000e1b94ad2838b14ba04ec1c487950366001c2bf86a313f6183c4e5413b836635440038a5d0afe0dc412b81c7141e288470d813b091610cc4ee82b284eb354438e877b0dea09d4a5a844ba6ce20e4156c4d51ed909d613a825d00da15fc22a877b055a124c3ca85b284eb0c3c18886f500da15fc26a8275004e1144206936709d61452156c6f509aa1c7440f835c84eb1c7402a82d280db13542a8877b0e3a15cc2b38575061a193c13a809109e6112c28284e3004203fc1b1830d0122297437287270dea06cc22b864f0cb21e5429e877b279a0e243e68deb07660f4c03686c9254e52f44b682d680db0d649b3844700da1aac04d82ad21b217c4534879f123a232452b87a3093e28c451495c514ed01b61ac847f13fe27f424f8e951fbe3e0c03690c089c70c340d993670122154422c84e31aa22974081916f00b63c7405989fb0d57180c1c68cb1093e2952271c30d01220d8a225c30d0ace13543bd871d0b621784225835d064a1dec41c42e785ce011a225c4d50ef61c742d885750ae644a4327803f0a0639b497881c92326076cadf85ea84eb15cc26a8741125e14bc4c592f126ce178428a8e6d232610fc0e4960a82ef30248d18c7c827b001c40681ad027a2a3c0ad81b30122083c8cc8fc119c605dc5a58c3b04ea31920bbcce3169630ec6328c772626021c2ad844b11661aac356888b11b205da09ec1b3000e06b438e83a52cde1ecc27182f91e1e04f44c644e3874a576433e931b2c364a4430241ad89c620340d644e389c6297404891070cea31da271ca5d0d52135c38e8c790ef6001c048830d296a57ac4fc87a50aea15dc32085b100ee13040d984e30bbe4884a318c19193d27e604889f18e3a48324f7c52f00ed18de39286370fed27ae2ba80768897156c22546e58dca408241fc05500a606ba3f2c42d2859179610c8337107d04ae216812b0fc910e607592da882f0c942d8420b8872082c2f2841693cf0a648ba91df20d911162228c7082a303cc097406d80da05424f1c391148d0f8633b83e08e5742347c3407180e23eb2343c6870bf647cc39549cb820a0dcc8e449b587a635b416b49a9a5f2299a1dec3bd19ad268629787f69327427c1e283b71829263e36482fc88033e442008f949313042c46a49879e7e42dc7ab48cb8aaa0c1c123911d0da215540a788cb245e24244338789116a18c491349778ade2f02438d00b1e02060c7b544058842117c4388404823b4b6cb2b40f781ee04724b9c4d50e3a19a24b4c479112e42ca4a5c4a11f35196e3a0865a928f42a4a59493982de4a2a462c3bf072226d43ff89091236447a2d0c5550b4102e698e88c5017124c6aaf8e012be924be3a0871709aa16c246dc5ad0c02236a185c4d50e8214bc2d88515064a04b20f0c30b03c1246635d85b284a7302c60881bf1829093e129824e922f017496e48ff8cde2d7247bc84f11a9237607d8158908f1c94af045b78cee16da134c269077e211c57448c38d2200ba340cc11181e303460088c30d0107860f0833091ab1cbc9d148d18e82226432048c580fa16ca461cc030942303a456ce57030a38da44dc145164522360a28d4a90fb042c5e946d985a21b6243bc0d725790b2e0a2814d15d5002e00582ca90eb002c56443e180160f8223ec00b08f921ce0058acc8f27002c3c9465180161942024c00b0091083e005820e90bf002c631450180161402425c00b18e920e60059158826b002c09a482980164b32410c00b2385207e0058cca9023002c8714273801609ca407c00b2071202e0058cde8fdb002c86747e7801642123f1c00b29211f5e0058f048573002c15c431380160c4a3d5c00b14651e760058b2e8edf002c750476b801635a23afc00b14011cde00596688e33002c7ec47038016381a37fc00b15051bf60058cf08def002c83f46f180163c1a374c00b17051b660058dac8383002c0e04131801604c2363c00b11a91a8e0058d2a82f7002c0bd466980163582020c00b0081199e005964a8cb7002cadd465780164dea32ac00b2d15194e00591fa8397002c0e5464d80165752323c00b23dd003e005800e8c83002c4c7463780161c6231ac00b2aa1120600584808c57002cab040fb801603ea314c00b273903de00580f68c37002c3af460580161eaa2fec00b228117d600588fe8be7002c8b045e1801646222e4c00b22d113fe00584fe8b6f)))) (q (q (ReplayFast.packedGroup 6 0x5e87a8f58802b254c00a803d00aa014c00c81b1002e00e401d803f08664a442a68103008f1e94320403f8f5a00f600c8047003200f41424015802e00540ab805500a600640d88039007610cc01e87ad118e06a44c587c48033005c00a8039007620fc0d78049007e015400b827b0b3600fc02a801700320164948854d02061c742788d5b07f901260ab81de807f166c0d789c5020e015c34187330f36246c8e7803f125a26fcaee89a2807f015c39981070d061e6c49088170b3e20fc01f8039007615a4173810509c6305c76e804902820ecc2898197133211d47d542e7925a26fc2b28994820f00f44db4057907e00e401d810700ae0412083c107125a0b9c4f08565186d0b9e08381af007a262c3e3427b9aa2040a083c05700da267202bd2910ace2672024c03f00761c4487b403d907e005c00a803d02b21dfc02485690ace041c3e18953137617e400b803d007200ec60b83b300ae366432e859b0b6a1a542814107807a01242a685690ace041c49685f90aca005c01e801502ae015c02a8955186e271c399868f0f36246c3ed82e704f6190408142e7925a17e42b28057007a0504254897f139e24e440c427b8a821d22083c7c3009317e449680490ac615944e640498efe00f42a780570bf2041c01f892d0076012453d8541002e00540ab82e712b6191c3988689229e2512083c03d0a82005c00a80390076305c0ab804706fa202a02bc541138900f62a08057007a27a44c287c3020e27ca02bc97d007200ec01e895308660ecc2fc892d007e09ec0248a7b13ca477448d87db139a015c2b293d512c909ee49685f9007200ec4a9827b020a15942b385690866116c029803f002a024c61b89c700ae28342018963071627443378a7b20b6275213dc0390076254c08285f9125a15744d140578a8214c41e9403d925a00ec2c280490c6a174c49685f90ac6150402a8053007200ec02b805904f655ac4c2845b033e00f44b785d50a621a6c66c89670c3a27b438693371322095c362929e84f709ec1d98635125a17e42b18541007200ec398868927ba46bc48d87db1c5a4f54338845b033e00f41e985d50a62336430e8b4c8ce325644a48dd3128909ee01c803b04f518d649685850076012401f8a7b13611506496805500a600ec3dd81b10f6e01220d7d6530ad615bc2b8805300aa06bc00a801702b2116c4d8899d0806266201ec03d007200ec2a045f9937e1f043de892d00a601540d7803b009117a634b85b28bcb0e9c1c345ab8d06397a2cec0ab118d161e89e879a8a833d4477381891f7514e639495448a630934177869b253d14b615c83d28a2700fc01c84f703063cb2281c03f007200ec4d8899d13323b742018f2d03063eaa271c03900763bca254c03f007a184cb67449b82461792249c80310564d04088448f8b0e429222dc03f007200ec77044558eda515a228d0f7015a528497d871088231a14b7840f981f2567c0ab440d94ca167464b4367a63e0e5c605434994ca0d1c5134313a82231ea185ca5514ca29644ef8a5a85e32ee41cb8a2e85b7383431442b397362f1c1a38c5e84d3172c1348a6685631fbc40742698b96278c13442918d1e02844b440898cda1a3c3b9855f2572244448489131116225c88487dd22724a6c8f8932b0f36022415886d70d2509a62e58a2684a722cc48f88150a81080e8648f21040505366418ba1068e2f32061c0c301923b4ca068e4c80db02ac3df830b0ade1f042b6806d029a32446358ca106922bf464a8c410c3205142ad937e829b02ac0a685a30b3e1c742cd92f10ef61efc185936707d615bc3e0856d00da135413487471d1a16c42f0825284f3050c1b34253a96a0c94081916f07164d9c129805b00c252d419286790ef64d9c9e6836f07de189497e920f235a11fc13c85dd04ea10ca134c0ab029a52d41c585a30b3e1efc18593670e3a166c97883eb0ade15b403684d52326145439382531aa24f341ac83ef241e11fc902814515b2156c8454253a0d60f3c1298c992d46247c48d888b239e4484134855b262624cc492853884d32b444578c0084a70f3c446825304d2458c7f5425385222fdc59b414d81561efc18593670e3a166c97883eb0ade1f042b6806d09e60ab40ed87270e8e0c4c178906b04a60b6c446814d028a06fc5724253879e188c206825304d23262129c623079e10342c2825308223ff47f98ffb0b46156c21182b315a22f7a208c5fb166a2c2c5fd440d9fda3fac2ad8cb684a7139412942f18f82188c64884e9179e0bc444d83cf09ca3fb46178c0c86271f046a893cd07de0d6418990830b46483a189c3ef1c9633443118c990bf22a5c3cd891f11b21ac4359849b05be168c73b84a902ce3b2a185c0ab26ce15bc3e0856d00da167c2d18a6313f6296c5348df514ae2c1cb6d823d0e990ace3458f651f9e209c82541a1879e40da09dca6914b6468c52340cb8366083a055c13b0156032c0d487bd012206844fb424f8c6a020a0d0c1a901960684283806d015604ec1e781b30f7a024477a893283434d9c0d480cb0f7a0244055813b13ee032c0d481b30f7a024403680ab0afe04ec52e83cf034106a606587950e3a032c03680ab0afe04ec3bd87cd0e8224bc2f0832513160eac1858493081a123c12785b2834310cc7a489330916034e2c38bf681971c74065852f0156) (ReplayFast.packedGroup 6 0x376c33185670c3216ac48f891d05be222c44b88d9119236ec23b8479199a16a401b83ff084a03042f885fb03d20e440f18a891476239c4fd851f05220aaa0f1c7210cf6078c7858085271651dc8ba89c12d1907a65118a2b03461c8433d81e903c62894785808506e910e60aa802687eb051c53442c9828e0b24534435b8c820f3a164c3f51bb6295c224835b0cc604c421c82c908db474c52d42c98a6a0b2221cc7410a6a1c5c342846d123e225c46c84772dda0ffc2f88f0308721fda236d59b0f350fd60988a671bb6295c1ad83f50e4e11243429203123e225c23b873f0d9229621faca5923a614d438b92b12d4a247c46c85a90be21dc41fa8a910efe17d409b832110510fd646c85a90be21a14224889708ee0ffc97f8a21052227ea1ebc55f0b0e1b3494a435b828e04c47a242c98efe24bc3a0871726ce0ab432d8d0523890a9e2f0916e828f051c3dc8ddb028e1aa426087170e7a1eb415384d70bea27ec0d980ef26ce080c5fb92bd00f2016c1698156854f051c6ed8a5702621aa4260857b13de1c5c34284d50aea27ec2f384f126ce0fac3d68faf09be06cc0c18f0c828f051c49e893b02622aec52b84490d0a376c33186a9054e28841648a8d06b6224c44b8891239e22243ed88bf11ca49fc35886b5152a15ac63c855f0b1e16543c7846d095a147428c826d05550d6e35284490d0a11dc23c83ff08062ac43a187790bde214445988bf122207dc520927f0e762a542b58c7913f6157c95c810b0b2a1b4c0c3833e85932aec2b7857518f227ec2f38a952d8e1eb444988bd23b61652153c2a7151a15bc2ba8c7913f62a549a796c711250a9e3b984490d0a198c1648ab1106a100c23b88951122469c47285db054e1ad2164c77308921a1433187430d3a1de4459891124fe2a5426b856b18f227ec2af92b9269e2ccc38286cf11262e948ae835b048e38320a3c13114ce295c22486851bb6198c38381470ce2157c9a69295158a2444290888b112e2364ad6847709a20f5c43f83f4828f376c52b8a5d08921a14331856b0ade051c4888909112e23648fc84770d620ffc2f885fb24ce2a2c93f8a90828f1c1cb1d8a5a82631c7437f8a571bb6051c03587b514ba04c426888e9119221ec342892907d61dec22486632a260b243a2897309aa4bc4b4f86fd0daa1cbc7068a110486236a164c14700d61bfc52b87b514ba04c43068a588263441c33c8a5e80d704c453281470262295c6ed87110dd21dd4a5a871d2c861124342866314be01ac50a87090c02236c13282c88e2304c44f881478e3a051a37fc13114c9196e97891931e05051e0988a571bb6051c1c5806b0f6a1aa452e830b0e8a06a426a879c828f376c52b8131071601ac53286a90ad6130452e91a50aea27ec0d98a590a361e543d687a90f4a41747fa854d0ede1bfa035ca6514d21ca422486850cc618642d5891f05be051c445889711b20a9423c8477199a5bb404d83ff14be17c42fd860b0cf246b47858a6100d654c4089946d040a0d8c130849d03d904c652b86851bb61c4c32d87970f7e1ec452e8a690e2251d41ff81310afd1c4644b87308263198c09885f110d22394884871082630e2c389877b0892198c0988a590e665a942d58147106e29820a3d0871442448c0a38a4682631d0429787f709ba04c428a465b8f621efc2bf87b10f7e1924389865b2ae11cc648f8711a3d228ba32dca691bb6198c11e858111ae196c29785f11c16595a378c10b145d1ba63da8a688daf0af4b0546c994ae100c53046ad85de0934b4a41fb83f620cc67746ab86b227ec23f83ef241d136e26d83110b611a4e459891f237e150a129c46704a51a2e0a293128d03158491d46578cae304c34087b3181d1a06340865718261ec460846818d161a0434986ab180e277c0558c048d571a2c255865714a2309c226801315d51a4e35486810aee13042ba80770d1612ac6028a470366146c671905c85b7289416d8a488d171a0432b8c2b027b1ec409e8a5c8caf1a0460486570d261a2c2bc8add269a244c3ee8c03093e48f4523468b8d16301232bc68b180a15d432b8c0e8d171a0460484f30d161a4c6078077095630442af86810cae0a842bb84508caf2b742558c07089a195a349c7b718211a2e3408c09269a157c48987dd15ba4c3452346818d4a1ed43dc87bb0ade30446078c13180a291c38385651aba24449578c070ad2300c87886808ce31c1c28d92948caf004c52346478aaa1e12055c57502b602aa13cc30504f1169e2d38a468c6b3cbc5df43d187a24e82302c3c90361119e2a9844d0956119a2a0c6970a8117e634b85b68be71ec43da80068bab10b421890f2826704cc3784365860e0d922a0d61b0e4a1df433b81cb064e1c6207cc1292755005600a80f88a6300544684327802a0c9a289c0151861140e00a90c4809b005402644e3802a459a264c015223112f600a8dcc8013005400444a9802a32ca237c0151cd9116e00a846e87cf005444742fb802a32aa173c015127d02a600a80a8850b00545fe427b802a195a0efc0151dd106d600a84bc83630054a4141af802a4412083c0152631019e00a931680b30054a3c4057802a226202ac0150c09014e00a83e6809300540da403f802a17ca01ec015220500ee00a91cc8073005417d4027802a009a00cc01500cd005e00b8e7b0991)) (q (ReplayFast.packedGroup 6 0xc6bc8a4f141a1eac00285051af2283452787ab0eb62812002cd7909ce01345278a0d0f564d9c1558003241e001427987af2a7500168e08a0d09d60b2452787ab000a01bc2828c36800b109c016812301d200cc50680cd1946126c40382cb05d65632001cd79241e293c506804d001619240878c871ca2000c8e087ad000a139c3d585510a0a160a002ca4f0f5a088c64380c726ce0aac0198eb30f2a0014161802b025620cc0be83d280d31724a9e40058c92191419787030761000e6bc804d190e394411180c726ce0aac09180e901ae4ab405982a5059a007c16583370b323acc001815f13a656ac27985d3022220c4100400380d20014001964e821f15b424a8d79241e4d9c155848b238215c42b4847302be043c27b859b1d65043e6bc93670556048c074804d0766043c0a28c54821f108458e8b19021e201c441957308160f6c1ee92e523b9057e82c815f1d5905f615282cd0b220b2a005c04d0f5a35e4527804d00161b64ad3400b9af2483c005804d190e39449b391c10b363acc2168223055603a464380c71c76293c1e982cd05a20b2c13a85b3066e017c4bc849b02fa13cc8bc417d824603a424d817d1db9002e6bc8a4f141a01342b8800b07aa1a8a026d36705b60a446bc8933055603a492582951d6604941748333241e069c19a8d2f1cea2024401885d1036407c1a88a970e960d7c0d580c7019a0afc02691c086bf16140484333845a5b22174c21305d65b24907429585b635e452782818df601043ad859b0121069e14882db1af2483c17582ab01d224cc9258d2f1006048c01987e52382035c0d3822b057e263a0d3c29105b635e452782ab0066483c09180e91266492c697880705d6057c40187e523820a040148809108a0cd472880c72db201a417490590d52069a140c0d7065e09c4a4f80c705020a54953952d101612046e1905085d7087c11182c304e2394216dcd7914190a466bc82eb141a0cac907832f0586087c18a936712660aac14882da85d704b46bc82eb026e483c199812d12662b3a175c2eb02050cb63f1835e85d703bc0788d79149e04b417583138fc60d62175c93315a6483a16dcea902be35e482442cb8a964052164d05102be3aaa161d00502be3a02155ce4902be3d8a148c0e9066a048c5b28d2e84970b2c59041e5833203544998c872a820b0c9ef94ef092a257c3f3417d81d200cc0be80cd0ead070619692e8833b0a2c2e395d6805f28f45228a110d1200ba042caf715ea15545804031808606cc04280311cd648a4361931b2bd503260ae87410c82524c38b892f1e060f9400a403195ee010c9b381b3010a03b452e8031030603245e5810b18ae1d040ce93c300f215342b98641049602ca0cec0c91c622214808854d02de3c6438b876e819303b4914815700f238c2018ca5d15ee066c0ce815d1c8250e49148885202206c40b78f8b07e234ecaa98b171f02088c4d28ec500621d2c0648f9d292613ac30d83151f323e8c215899681933b14018807324a210b4aa78202810b010c9b381b303ca00cc01480ed0e96057457b8a5d0b12098caa98085002240ac09181c1208e03249288221843e0a4480140c9817a032477791492089070627384ed292613ac29786fb0c360cbc6df85cf17d902161318085005203b40ce819b02da305c8a493c31e5643942a695f70382524c275861b065e43845fa9077044241d20e0d553217243a421690e9033606743a580ad24a2088c10c8227043e1ae48489077038241d2131c0852d36266a0f2ca5d1eb205b47cf40438366010c9b38a5d15ee3f0c21994391cae05b47f5404395ee29740f281b326ce098c0218e6a8523088c10c901d04e2403a131c17d02be39020f4c6f5064a20a20f2caf728724d9c4b0843283c706340c081871dad069663e83c51795051e0a381a50f6e31da0d2c575034a051c57b87450efa297400384d50c52190418080cb19b62fbc21e8c28834b04f42798312828f051c09e8c7a828f051c2ba8c090f062bdc52e81e304fe06920f1c14518c9069663287452d1e0bac38784d50c822e7a0a3ca5d028e0e5c330878315ee15d413f907d1795051e1b080ab18f504c63a084d50c8204b2089c7252d2e02760f283e68113421c531403b83961c6201bca570262051c01b8a6708da29a201bc13114ce0b2453283f5006e00ec044891b0fb623f4886403b806e0fd41648a570d0a376c01d809d14c21ca433185fb2dda239488483c2813b1dfc2798725062a1d1c9bb88df05b638440178a12807700dc1fa87290e0e135c09881470592295c22486851bb6198c044891f123a246c445889711b223243ed8dbb0b521ad49a6910d0bf6182c30482df07165a1c0d28113199a00f401d89fb02822a2449b8a3b013a0aaa089ca39142609b4131895d0b3e344201dc4d7061200f48fa89fb02a60a44510847708f20ffc04d81130076009c1f383e8834b1d2432081a48113186452b403787ea295c6ed81e30e0e0984044872908921a1433181e914b24ac42d5891f123a222c44b88d9119236ec23b8479199a16a401b8425018217c430593651476068c526961b13f60504155c5472b3107a638382610112186448f88d9199a16a42f893650ace2a6a0f1c3f514ae1a1433181e903c6564a0f4ca5707ea1c1c130808914b9078e1c5826107ea1ca452b84490d0a) (q (ReplayFast.packedGroup 6 0x3b3c0548f9f01c6084cae1932d2636305c37686f50402495c41440e3807a02a47ca95c31ec6305c4fd816b1c92036ca1140a9815200f40aa8f9501c6092c8a68e4881c73b3c01e80a902a601642c480e313f600f41bd8f951aca04a411b88e322e21f8c423412984c2570c7b180bf06fa0d847c38129062a27241d0828910da39243fa88648253359451391770632018402d8f6905160ae417e8a210fce028452b40e380b200f47ca84851c9228541378f69046207d40a985890e4a101c1e98d6501c6045417f40e381c60bcc7d78a63197e15a46fa40a984263e5401e95c31ec602a48b88f8722ee016c1be837b1d9e04a45138a2f06320d24a118f690bea1cfc8ba8d7d049d02a6406803d02aa054c0548da5025227ec52f8a67145e0c9c38687af0416298a127cf951efa392414c816b124e0fb47b941299f2a3df401e824b1c92570c7b182131d9e508c02e805b11c245dca898641049e04a475a8fb30ec24fb2127c31504c2030419387af07a60a948c687c71f0e1d2c17142159f2a50e47248215049705acae18f62842b3e5401e8f7d28723924136837d142a5a445318a55006e45242b48cbf1f5d035601e8f951aca03547be8215287239241368a15263652644f3891706e9085610a89fa81ab27ec06a8215ab86305a06ac03d1f3e035495e8577047a29a20fac5b9296a07d2109c03d1efa3e5410a826d04250856ae18f63142a00f47ca816b042757ac724420b93b629a2100c2611c9202f47be8299055e238c2ec8f871002088c43141fb9c7e3a7c27b8ea283d304a492941e5945e15945e141bd90c23e720ddce311c82060c73541b9836219020d5c325125d069e335909882fb1c5c3a081310cb5057e1218395029e45442d0836b116a1b4c48981b882a3053c9db9151121247e42d0414b87720c1c39a8930827b1ccc26792df12121e3c31786312bd900565f98014825f411c7ac84f7208504ae0cc810502c62ed2091caf51792042c62a412199321a0c60096af1785045636082b8822302dc34c85fc815715bc055410f853a3172086c3b917cd03f62cf82a081eb1b041394023892e008a078c3f71c8503a637681e881cf1c2c18d40cd8f6a04f2063d66f0be503160e5824e81630e5c97c40a589ce212a041c4e7103d01f621185d480f71e0426d406f8cee1952034c87b062d01361e48df28097136447a402381aa1d7a006c15107060c44097400b822a046c27080f50cd100160008d851a82570c6d4817f0efe1e041f94001a8720002001c43b049500066bc800326ce3d2c72e8fcd141a001418a832f06563f4c7f0800b0002008c728826b001a3fac1668ca680470afc90840018016000c506800506563f841978fd3043e0c547e68d8526ce3d2c72e848b1fee008c0008ff90f56012c7ed80d5057e02c400e810c8097087c0628121006600a41359543001a10842178feb1fe23ff416685090415008e001848b1fee002c506800506563f841978fd3043e0c5472e8fcd018a4d9c7a58121006600a419a8feb059a012c00e81bb01620354728826b004623b47fc882509d633a47f7404b80063fdc7e68e5d005204349768e511ffa37c4135842f2c79002e0018a0d000a0cac7f0832f1fa60c5472e8fcd1b0a4d9c7a5812100663f5c19b804b1ff21eac005804d00d2109c2758fee80d3087c0628738801706f47a58337043e3f340628121006601a47fb800b0842109c7f88fef0a124bea034c4410b4a56d2025cf4b1fae0cdc10f8e5d1f9a03140908033005200040258ff701ae4ab4152821510561f6420e80b3255a007c03e807b0149012e0de821f085a002e0fd8975054a48447ed40019cba3f340628f4b08e600040054005800639747e680c5141a4d9c7a58029000a007c00d807d00f645bc0818fe100c604e47fc806901063f5c19b806f26ce3d2c090803304ee02947fb858d1ef2012c27984131fe102960198d852b6a16140258ff12b0e105427996d30bba52c42d984290b8a3fba041c003141a001400d916f1fc201a408181391ff20184031807d003a39747e68d8526ce3d2c090810d1ca2020c13b82a5059a0b3c4998f251fa609ac05285850b1a56d47fb4083803a020c104406f88e6008c0008ff7090e3fc2034c219043e088c7eb8fd304e23f6a002c0031cba3f3406293671e9600a4002916f02063f8402d8139016602c47fc80690432088c7eb82bf1fb501a6011804d89163fda011c58d0096002e24a8ff0800b000c0058fef2b0a3fdc7e680051ff2163421680ef01ce39740628d8526ce3d2c0148023092a3fc427b804b042603f4007814b231a07947f082231ca1008e001800b1fde56147fb8fcd000a3fe42c680ef004639740628d8526ce3d2c01480b3009a017c277804b00d23fc2005c0032b0a3fdc7e680051ff2163421680ef01e2397406293671e9600a41f5845f00de002c0269375113901be23984951fe213dc202404d81de03c40018d85243202cc728832d04463f82005cff71ff210b46c284b5095e1aa42399219016637c402f805d101e4b043164005800628346c28280800735e45068a4f00060cac8b780f101de0c4a001c06f000635e45068091009a002c0028a4f26ce3c0c24a850b193a1544aa0828500b618aa037c003009a1eb4463400b9af2000c506804d0de602443d787410b0215f42488550800b) (ReplayFast.packedGroup 6 0x29a20e4c6ef125e066639e8008818f14bc3a093671e0502160cc8af303922bd40428afd044a07fc11f87c30f7a2bdc58080c7027906660e48af5010a2bf411281ff13f608fc26a87410f7a2c040cc8b150fc2093c57841ff844a2bfc11f8799010a2bf40e48af503fe2bcc9918b010f8215f20ffc22515fe1ca44fd823f0f32072457a826f16021c1c9b4814101e209d40ff883b069a1f2213acb0113f608940e48af511be586c57d8323239509be0428afd0f8209d2127d23104dd08fe4fd808515fa072457a855d0aae2c043e08af6844b2c0c07cc08515fa03e43db827481f302143dd8afc818f27ec679832303fe586c98d814107661f52042c0c70392166c04280770af90216063859b15ee0214578851703922bd42978aff15de154c4178280810b031c28b81c901f22bdc1128af30a5e2bfc11f8b01010a28d211fc0f9018e0894579852f15ee129c0e48af50d0a145c57786630aa623342c7908908ce22fa112c0f915ee072457a80c709e601dc58187230aae27ea07cc59b018f03e458180c71602072457a80df15dd03e607c824f0f722bfa07cc24f018e2c040e48af512a2253c57b808504ee24444848913112e23648fc91090fba03e45788289047e2c0a07cc661089e1a1478b84a7082241a423c84770b1e165411280c1084a03e213bc1c9010a2c0433082770f1d0a268fc824f15fe1cf40e480c7010a2c0457a87770af22bcc26788ef29ba18f43d6827115961c3c3f58ace84e30504078826d89c61902127c0c70d521d2c3e780c7160209c4484826d049e2bba139c4d50cd109c658087070cc2072457a8ced0f1109b63e98b02818f09b406381c904e203c414489fb03922bd457b855704e63fe2144c7b51a5909ce0368ac684e3031c38e91231aa2570c355423fa3d22b3a063c1c9028227ec57a80ed04da2bfc577844d0ab6031c2638b02818f27ec0e48af515de156c226866315fe572c0ad889f0282031c5618acf019a12ac11f8687157e2bec33e86f684db07244fd8af5159e1ec45778b030f7e1cd457b88a72405072608682710f620434138826d15fa27bc2b58af709ae1cf42fa8717039215dc5788b0113f6066470585630bee1dc47ae891084e304342ba810d0ad604341368afd00ee15dc5788af7158e129c57784c11a4243da0e4c26d15fa04342bb8af109ae1dfcab8856b0aea111c5778a0b15ee2bcc1388aff0ce2175c5808afb0f4a1c744ec85b10bc207242374271821a09b457e857500ee2bcc2b58af70aee282c5779571172a1ec487f845084db04342ba8af30ad62bdc3d98b010aee2bc43db8aff0ce22bba0ccc9fb03fe1904679410d833209b43e5827305122b74138814103322bf41368b0319e60432144c19904da2c040e28af115fa2c0c26b89fb0ace2bcc958891f1236225c3ed89d71596190439f8afb080632945774273833209b43e3427184e206640e28af115fa2c0cab88567007a193c5778af309424ac4b52891f15f61de439f8d2c84e30e2c0cc8afd04da2c040e28af1160627ec2b38af32562246c3ed85f70aca2bba136c2890f7e2bbc14481c515e2066457e84d70b3a09c4a89826d157d09c61c5819915fa09cc56e827116050a2669682738e3a07145788b0303322bf489189fb157e19941398aef010e128422487cd0b3647441f5846b110e44242b382a284e71c748918abf038a2bc40cc8afd09ae2bbc136c9fb010e1284b4387bf15ee13042b08eb0838b2c0c0cc8afd0d0615a457b826d0e2e15cc57996a10e66247c44581c504e62b7489189fb157e2bbc2558561010e161c23482858a2e4792139c1c503322bf4581857315e65a8448d912108a6135c2a8814104e62b2c40689fb157e5ac45674273860a18d4561967f04e507162b98af303322bf42b48af716062c041448b012d42246c3ed81c504ef4c7c57c89fb04ee33ca136c1990ad21f320ccc199160219d488387c1050a09b20ccc19915dd0a262b189fa83330a1458182890ad22bdc2af819905150a261428aff0e0e2c0c578882d15ee159c57989032d510a163de8b01050a2bc438b8b0309ae1dfc577829526060a24007892f0e7e2bcc57d91fd05210a5634785170a6a2bdc24f83d685131bd42ef83eb05120a463e18af685131124336849f0abe46f4144428595de0a14145c57315e50a16581856915ee1e0c22984d70efe1ccc1428afb0e7e29ec8cd85f5081e0724144890922121e6c3cf869107662b0c3268acf1326095c188802702aa5982144c66d0f064ae4b8388b90e1e2be45658dd30c822432142c66d160615a457b878308a61a643bf921b123e246c46987db25725c1c45c870f07162be456586730096374c2d9890d06120bec99342818af22c0a13bc53703fd09d606589fa84e74cd455f4271828204360868ace84df486c57d426d812227ea0ccc4f3158e2bdc57f87070e5a25444a789af15fa4c2c2c9858f033209b446492390ea6128c2178227041e482a136c90f123a4c22127c56b0ade2bd49598af2846f325c2b28c42846b191447d4231a552157490f4215a1423ddc19c907a84272f4c64d8b0118c21a0c40c420ba322455c39f8640840308d43c08641056107d62988008825300dc52a40e38e2e16c4273877081ab1df42f440a9807a02a406a83d90429035605494391c923e54ae18f6302d60352054c03d1aca))))) (q (q (q (ReplayFast.packedGroup 6 0x2f0a139ca2f0d062f244808bc2824309cc140812117990a0613980970f7e3264583802d0f822f3c5e8827b171a5a8c300865f0e16247c93d85bd0b361c74979427b901a0e94abc83091ab6392c1d98947179909ce01687bf012e2c1c64c87c1024209cc1d28309093a197413d8c91190202149cb898311be440213dc02d04e60e943e08d510e4a09143df8097160e55e41d98c992362247c46c849d0cba048446f91010c465bb42b68df50b463a9a139c121005a1efc04b8b0719321f0404283c50b361c7412492f107d609cc8d8891f123a49ec424827784ee2e84a248ba484ef09dc641911b16a109de18181d3068e5124752831c84e702141e28a63192232045d18b4f275a0e640d1c303063d04860168567296a048499d806c82431f046ad84d5296a1a3438d86790f7e51a4036879d22ee1d1c56f402d805a159c0ad806c805b025c3df8c99010a0a04922827b13260f3c01687c1296a0e2c1398fa104ee47540d18c0502164d9c090859f12950a0604b80850f7e00b43e094b5071609cc7d0827723aa0a0448d91cf0ad241ac090868b06c50a06b518c9884f71efc04b87c1005a52d41c582731f4209dc8ea8c9906c65a8c5dc8c9912364484897808484ef52d41c58679193220341b1808523ae52cc48e891b109223248908277171a571c5dc42779932068c5c895c501ce17c40e7860684e732646088bd119220ee4a1f868312365abc890827a805b025c3df8c990f8200b46088bd1190632441dc943f0b5a1a0c48f891b224209cc13b827b96a220345d283632b8e021213bc4cd2af62e14223853f028252ea139c0970f7e32640168c110f8232445e8943f123a1a0c64183070eea2c1c3c88ba5101a47541398362805b025c3df8c990eea2c1c3e08fa104ee02148eb89412966510ca2a9301123e2474111842d019e145c93d944907d600b438e930325e213c483584cd00d209ec0d18c050c72300213dc97b12e109de60584e5179909ce6088b7117a109c63bd892e84df02140cf8c6484b71f1c04b87ce83c74b3c00041d38e121c2c5d041238f1a1e3c36886d30c6631fc1b54097812e1ed40918bd3182602141db8a67028615bc9b380672856063629e815b0f5a3d02091c1d30e0e025c3dd812317722f3c330856b179213d4517412383a61c1c04b87bb0ae215bc2b58123181e301c6018c050cc20632091c56b0ade1e943d6808503a61c1c3dd83b7060e078c63581230cc2096c5ce8a5b04e2323212dc7ff109a23520f1c307076e15bc0e9872f0e0e1dcc9a38a59099e451c9f484cf2c51074e04b87b50f722f4464b8c110ad602146368307076e4d1c532418d89a6291a04bc5a3012e1eb43da87b9031a074c2b58571010a24cc0f18309276212c20e9c18d0b46025c3d687bb0f6a1ee43be859f0ae21e942b7856b04de1c9407d93c303a6021463592130405074e2d1818d0f721ed43dd87ad012e15c42b7856b04de1e9432084cd0efa1c9407d931b0f520504ae5889f02b250749e181cb0cba021460b825b05ba043c16f822b05fe083402f897703a64bfc22785f10a9222cc46c964925961574943426f8282420c60f8cb1240a113c159948d116a244c1378ba513ae21ba137d2050566307c330870709a621ba0f1d08110dd06360c6856f23d506363d687b50f4a15bc42a96b90c82599a04bc5a3012d043e35291aa812f025c08787ad010a15bc0c68eeb2056063ca508f54831b15bca508274822f06340f18fdd02fe3c4a04bc10f0f5a025c2b8856f022e4b3c137808482e73b1c0b98ebf0d5e42ec0c28f8882e73dd40c2909a812f05cc2b892bd00b6025c8bb41738ade043c04b87ad0f724ec469a96b902e609be5258fdd2c3240aa087c0970f720d6204bc09706121eb498d87250f761ed43be85850b36167c2b887a50ade1ea42b580fb021e461c44f8159278601cc9b3826f091a0b7411582ff00be104c1398c172aa6074c62d8275a15a060c20f427393f603ec0ac80732aa6003c5578f15218e430c7c38e99217a42fc22f804e84df0be412d89fb0b2e554c748425b85f2305c1188b16821f15ac2b785710f5a4c6c3dd87b50f72095c98e82f92942021458b92a916f217fc90f92b3021d025e3d6830907124ec498d87bb012e096c2b8931c84b74d9c219409784ba0c249d882f913f6165c04b8e5083a72ab40e98a870ab229aa118c231011105ce0b989fa84a71a6c3658d570e9e08d2127c725082d08fe1e3858a845b1d6c02041d58aa61134341825283a729b401b8a92818b1a9c06241118d6e1af42d940e18f0201e40408d6d07a6045416b40d780320b9c17b406790fa318201dc03b01c101663c092a701ae194c088403b8f4a1e0439283090b62016403387250d2e1afc01d41b583de211a070c0e10e4a1afc2cf972883331e0413d825d004d038608080e106aa074c39286210fee1edc3e1819881c30c243c0892f01c106666a7800881c306d418487250f02038400c84b70af601642d8873d0b0103860e983090e4a1e0407084bb0af601640cc85b083a70c2409c824f0e4a1e040e9865904ba096c0ea822c847708ec17b422d81fe13ac22d41d58882140411f41d3861204e412784410e4a074c139823e83a70754184824f25a6074c2624229845a08a419841d38e4a14ac0e9424f8eb60c243c08040847f166429d41ff8232) (ReplayFast.packedGroup 6 0xb40d68077144e07266108362835b033c3d98069005a033c3d984c1228a06b40d980850232067c82941c7833e04a49c041a9849e098a08cc1a924ee1ec40168119012206a44fd8e0f148d06a608c802d074a06a404881a283531ec41d981b10e2600b408c80cf0b021d043b7859c823306a439283b3019e00b40d9830d2af209143cb81190cea13041d441c597ee021208cc0cf023204a453487b314c506a6067802d0ef652d40d180070e261ec42c087410895068e03b8a268323071c5e7417d805a01dc713414d80ee2ea2098c3c500ee2e32067c5770ae600b40d98077038a0534067880d0b3a0504098817d18ae302463e894d169504c601681b3019e20343928a5914d2291c50a81190e661e7c121891b22421b6c1b6838b060204c4906417d833e050401681b3019e0f3c8f591ed00f2305c2b08c471a7230da0a6c02d144e2e7c5d48b9b000e1ef45d196a112421f74b618b96826300b43bd80c8819f00b4610802d0ef60e9418480c9845a002202ac72526360154b0d40c1876a0c1c12387df10a60adc15a833b067e03041118d708113219c0858143033e064203bc077005a033c0a68315005a04c40be84530ae655c40d9808929260022044c02d026205f4064814d14d202142299571028229743de8a630d0615cc52c96a1123e236452a96ef0e260e2c3ca85a7224605ec044417d8f7a03240344131805a032452e814d14d2296c3de8a630d061dd438983150ef602140d9857d0e8204c40a0815b2b9603ec89193c3142a199452a8cbf0c1e0754226869302fa297c0f995f31116075c96c826720e104c60a6802d0afa1ef40d440c9862a05343de802d010a04c406481a30e2615f43a081a9029a00b42be8085033e06cc3bd815b01f6448c9e18b490732183c0be903c8347067c01681b30e261dec2ab81451f9a15f40ad874101f64f0c0be94b5025a020c156417d82b60dcc3ce850d182d03260be80c9026200b418a81b3029a01dc0d186f30eb61d743ac873f00120eac2c0802d079e02140cf81b308a659fc2a88ef1161a47ac70d8011208e412c81582110906089c00b812f295d068e01687130ef617842ce92d10be905f618a87130ef61d042b9812d0bc220e4781916f260610fc3fb40c9862a04c40a680c9005a06cc04284d70b3a524c0048795005a00242c0845302f615441e9885f23d6122424b81778406386c2478c168263053401687bd18ee31f4341813118ca00b40428bcb2296246c8e7868b187504c60a6802d026205042ce4131829a00b43de8c7702ee04c40d1852f0ae605f20d1c14d005a1ef463b817718fa06cc04281a30b3a1bd43ad81c917960dcc1e280308263053401687bd18ee05dc39f8131034700b462b8c7d010a16742fa8249187657ac1bb91eb1a8e2d2a098c14d005a1ef463b817701931374036813102aa03220bbc02d18fa0c54042838f04f23022067c315019d05360168077062a1ec4067c00714c901de0168077019e2972090c02d02ed01de09080cf034601dc073c579025101de3a5831506b2039c0d1812100ee0534067936714b2146c3788f84834704843d981a2837f09d47aa8eeb031e40aa0d1c0cf14c5053606789fa82434d7c042874b062a02fc090891d272e28ba090c0e70e1621243a5802d0e3a48341c5961d145d039e1a38a2f019f1d2c18a80bf805a001a047c56900d304a4531402d8f82025c3df8c99005a0484034808f1922317405f8725101a0e946a88b4f028247ac6208a63048a06fa05fcba3010a0f149cb810b11ee2472047c06902421efc04b8b07193216143418273011e19e438d94b50716039c3cd891d1242213c4508817010a0f140a681a30606033cb7489b918be31b408591b5099e481c0a2833d043213f4acc8197017e07a20d1c683173a2e6c4808b96829b289c0678a6481cf025c3df8c990d062c1c3cd808f296a0e2c016868d0e3619e413980970f7e32643418069123e222c46c80e716a229942b48c431b6e313a073c91f11b2222c48e8683019e2cec5138569172e36dc5cc40cf91922124ae2960701cd023e3df827306b201a4090802d012e2c1c64c81a3123e247448d80cf24f6212446491cf1356320c4d6814d174231640e987510ea6182c28b8249011e319c8e883eb04ed023e46487530a3e0c0c3a887750b0a133c04789430c7a52342d1859f1b1e379c0b18f5a8347025c3df8c990d062c1c3cd40cf84e601a4090802d012e1efc64c8b07019e09ec1c583a7010a0f141408ba503462d42067c91d1192228448f88d924f6246c32f8775050a1c2430094492b9a16fc35996ed03ba2e745cd821d019e0d2c04284cf0c72042c49a84fc850b2e9462f8c6d099e23c213dcc99007a02148f58141078a0a0462f810b2b3209ec0544281923e49ec9808285289109ee0858a6502da05bc12483ef1c7d09ce0348121005a1efc04b8b07193220341d28d512af20c246ad8e4b028247ac1d991b104e642a45a88c4318be57ac0df8a6484e705045a68c59187a57ac52f81bf99ba0212034c02d0f7e025c5838c990f822f3c5e8827b012e1efc64c87c1179e1a0c0908bc717a21dd45838b8d04e62f340df8bc92376133c034891c837f06fc14291b684e7025c3df8c990f822f3c3418121178e2f4401686790e361a345178b3f2d46247c44588d904e62f3c2b48bc51b6e)) (q (ReplayFast.packedGroup 6 0x10cc1c680c302d207a4104d555049e180c3eb8717210107a60f48eec818713cc7e580c31e6a10b40928523115208240168fc11e6a10cc1ad85cb22de095caec8603070e420414185df2cae3e347dc4209805a3cd4aaa824f0c060ec414182931f71074e01681d31da63f1c5898fc883a705a40e98eed26ce07a60c4898683a7051404693670866555430184d501eb00b44ab85151d1a1d041e7825b240a095cb0d869b013203d402f805d05ae08349788025003a20841fe40c7818e4202046c6ef0df2347c1ae4005805a02dc2cf85a30b3615b42b38585206202340028d1f155a07540e98da283ab058c0ea41d39b3e11d4693408d941a4d9c082838d0256013e090811903123934230802d024a10b427984d50a46229402787f103a602342878261038f093c1d841199e6a059c71c40b7805a15b42b380b7155a04620d1c02d076104669b3802d03d202dc2b3815b02ba000c2d1856d05c2071c60b82450766190c104808100e619340d1811904b508262b38be083d3159c001802d02b60c240ae80ff125e082412d40b7805a159c0ae81410006167c2d1856f016e07a42278545116a248410e87250422096c10480fb0e4e5a4c64c421d805a05042278545116a24849b3815b05c2305c12283b323e248020f4c0b70ace168c2cf936702b607a4108821d05c209164e58c16843b00b45ce839d18dd08469b395cb02b6057439283090a62172403c8073038e305cb44814c83d300b405b85670b464d9c001825b03d203b4104c15b0612057439285c90d36095cae581590b124f0c083848d02220b5c99d9467045208320f4c359240a40cc7c380ed03064f0c0e340b783d215742b380b683d300b42b38c6f03c700b40eec55b188904660ad815d125e22141bb837b15ad000e016800316f6159c00181190aba2dca0eac16d19f5074e04d8ec91dbd04669b385a30ada078c08c41a38306424a001c5a30ada159c00181e30346071e77c81ad02b64d9c60b89cb02d6221471a41ada6ce04120d1c02d0ada000c0f185a30ade159c05081a30282050c0a281051992331c60e938f10ea246cb198baa834715b4001856f0ace00b40508c5318923144460938e8233046460b414d9396092c724413182ba0012090ced302ce38a2001c003023315bc1e940038ada000c90885a30ace4d9c219815d02b6572c44f80ed004e041c01682f904b64ecc98d87410c55041e35d86c10395000e9b38567000603a62ae80b78aca30e2001c56d0b46041c1e381190b3e166c2b785670b0a000c0368433134e080c442843328d25a6cade95531e6202dc03082091d7a2cc46dc8223005205b423080111dde028402840b7805a0ddc076878122ee564498d832f0422360477f8db904d62d6a036c781281a02dc967931d141a016c0748388800700b40ad806d000610cc0b6940d1cad04668cf8b16820f00b42b78c9b0ace15bc2ae8c70819b000408240ab805a31ba03bc55d068901b6016843b0b460f42035c10b069d011e52c8a6914ba295c53091fd14a900b6036804700ee0c24035802d0ef615f44978c20808f01dc03680ab020e011a055c06d00ee0e943d6918680db00b40d9806b02b601b4055806b07ed01b6055806d00d600b409880cd1df609bc7e081c70f620242066c02d010a02ac036811916960e4c0668120823302ac0cf8118826300b4055806b1812301c67181198aae3f32068cfb91cc2059c8024077815600b400387b1038e00b403b80ab0f62001a03bc06b015600b400387130ef615f43a080fb27865074ae581ad00da45dc1388077029a2e8c0e981a3010a046403086251d1221e45cb813101a107261bb892e838f00b42ce41ad8f7a00b4055820f005a06ca0d1c06d00ee2cea055c0ab00da2852055c1ad034601dc52c8a2714d213543a28641015506b603b81c70f32068c0168a59144e135451b81ad0391071e016808500ee1aa43cc81a30ef6071c52c8a27145e4e5c48d9121120e383449787cc83a701ac03b8b9c834713cc035802d14ba074c53481a314ca1ef453196a11236473c7108a54834700b452e851b005a074c534873300d6296c26781a314ba13cc52a860f1c4222ec45888a109f606144fd41d3805a2974279806b0f661ec41858a62834701ac52d81a300ee289c0e99579148d074e0e987b306c21ef41b141d3805a2974279806b14c6295418592bb116a1e843d88a68834700b452e81a3038e1e8445a92bb14a9071e0358a5a83471eb453440bf8d8e0562036c0bf00da01ac016857c817f1ec405f417d92320a7a05fc80d017d01b60be86ed00d601b4891815a82fb25cc406817d09c206b405fc0bf034506b63bd8bae817f203405f417d835a071c406802d03660f3c0be927700d603c47e141c784a217920d6c67d00d61dec0ad815901020e9c99680730a5a35ba08cc02d00ee2e7a067d67516bd01ae067802d010a074c03581d5228a130408c8c47036629a4b82856120bd04660ea806b010a033c0e3802d0366077406781d5098245140e981ad023241142c084dd0e820d6a0eec0cf005a07548a2806b010a01dc08c8b971746270c49087dd0d0204a20eac7bd035901ae01681d318fa033c625868f010a30ec03b8b9f035a135c3de880d228a130463b8b4b179601ac39a81b32d0e44fc3e883a51811074e3d881ad805a1c740d6920d0122) (q (ReplayFast.packedGroup 6 0x4f409c85ad0b5e1b3c36f940b14be2984917838b26ca07ac8fb81410be212a453283410b8104f610e8a5d0abe295209cc12314b603745348733008e288452388eb123e1a44123821d14aa25742b48a568247011c5108a47043a0374534873311d6246c8e7927f14a9011e06e8a69043a011c52d812314c6037c52a412381ba07e406e82ef024629743e18362824703740238a5b14d20874523860f262204f4386814a808f0374279812314ba04e40fc824d02be1fb453280470e7e006209cc0dd04ee048e04787c306c6037609180dd0ad6297206ec9fb024604e406e8a63043a291c3db8a650e0e057c50a890b145d057e10e824d14aa1fb43388a56824704e406e8a63043a27ec5238a5b01e2025c52e860f29ba057c45a8a1512260bbc98f81230297297c1c596a7059504e6510814b0272296c4fd8a47077608744658a2e82970374531809714ba27ec3db8a6514aa288410e8d9b0aee295a06ec0dd0273025c52e40dd843a27ec5238139144e0b2caca890923f2450c2d080dc82731c94084873d13f613cc3be8a47145e03dc1db810b025215dc52d80f103190426354825a81bb296c2bb8128818314f40a7815b120900be04b8a6880331f0c3db8a4703fe087400c802f01820bc45228a3d18d20c1c5e68dd3144d03063e187b7043a00640178a5d148e0924479913b144e246c6e987db14be22e452a402f83fe297452380b7005e03042af8a1504860d9491b8923227629e2060c14b14d100663e187b70182288430b8a7b042e0764241824914f61f0c3db80c11442185c10b81d9086a042410e81ff148e0c1c51381e704960bd406e8019097a04e4373424b8e4a076421a86770d36193423e83e30d5a104c19489a084931edc53442178f6e07e653480b7148e28bcb6e8a1483cf19dc177824d0536079c39293af0c2e29ec0ec843501ba12f4a9180188183087410b82610e961aa45238a2f04920e4414286910e6a479c49180c103ee07e48cd8a6084931c7c91b89151246479c53c8289274d085e0ff8a47016e085c1248a4511862842124c71f246e248c8f38a68842f085c12582490d225aba183c7ff12360e4431d922d223d0c067af8f9102de3eba14ecb7f08e1030e2ae8bd680fb3edc061807d21f10a0614e84630502487ca2e94dc834349dc0d042ff8d2a588493e85ed25f61b9217ec0eb0ee106b600081ac85ef3ebc6bf8fa485e7118423290d085d7117474e42e989323d4c2c142e78d521d2c12d42e38ad2550495e957085b7058c0b78ed8850f0a1c0d142cfa6ce305a075c0eb0eba0c842fa4231812e06ca016c02d0461019e0168066846f00b411b4213805a084a165c02d135109a60168268859300b471542c7805a307a161c02d26610ade016840c856b00b490042b1805a3092157c02d0b950ab60168a52855700b42dc42a7805a1f3a151c02d17d50a8601685e6852b00b4847427f805a09fa149c02d2d990a460169666851700b46984289805a2a92142c02d10450a0601692a884f700b49474279805a1f2212dc02d04b509de01687ca84eb00b46424273805a0eba138c02d16a509ae0168c4484cf00b45e94259805a2dea125c02d143909260168a42843b00b45334219805a335210bc02d157908460168b66841300b45ff41e9805a31420eec02d171107560168c6083a700b466241c7805a324a0cdc02d174d059e0168bdc826700b433f4105805a0eb2081c0492ba613241c4845708b203d6188802681df3e44865818f1e3503ae3bf875d0ece0a9a063c02d0aee15a43e540c3885e10c483240958efe193404a40b7805a2d02046c02d18f5013e0168c96803f569c9539585119e007c12c877f1015007ead3848b254e5614467857f04b21afc06a401b8a0e04ca002c227043621c2001c0850b46166c2b68567016e0014001940d011a006c9b3802d01de03fc49783592102180a00dd40d0359000e00280b70006167c2d1859b0ada159c2c28a0d206203ac00d8105071a04ac061804e803700b4075801b09e600040599219017639440638163033605b472c8e370066061472b82cd1c9e085c00f8f790aba26f2063c0011ca203ac50684f3023200cc09280c71c9a3f240148f790446085c7df83331f75031e0758001023205140b3818b1ce239ac1668e63042e007e092803309e6267c7bc4005816e168c2b68005281a000400f80c383aa35ac0b38cfe803f15b42cf8005016e0004a0685a3141a5554907859b2062000c15284f30b0a4d9c00f8f3102c605b472c8e37085a06142918e5711460b347278219066e124a00fc0b70ada0014a0693670b3e000426a85a3141a5554907859b2062000c2798585023200cc09280c30a1e093c081806300c2016c0599541003e096420a86a10b66031c7288e8f044603d4704870303b641346f094b081eb00b40e38a0c818f1dac36082fe818700b405b859b0b4615b4002940d20624d9c0008119024a00cc2cf8a0d2aaa483c00184f30b0a41540618325065e0344015821f296202ec7479541058e23e43b583ae818700b42d180b70ada0014a068001141a55549078567018d001605b80030b3e168c2cd856f0ada159c2c28005035a023406181d326ce00b40b7816308663b64aaa860309aa03d42ae81dc83a700b40b781630a1e1444285843304123b62061c02d011a074c28785110a16) (ReplayFast.packedGroup 6 0x27ac14781330e2a028c8e2804d04720bf2038c56b021a004c9d987a50a9a19048bb4013812e03e40548005021a004c1e480d28027004c04b80f9021a0a843d28579010a01a60d989332d72033a009c09701f20434150801300e20004034410d83661e942bb84c10f5a15d40dc82912d7245140e240f98f5a0432069ca2101a603e2086c25b010a003405480050e2e025c3d287810ede03ec0d893c300e22884069cb7516e627d45b6401381522884009809716e9004e0548b73000a02a45b7844f094e004c042408d81a63d22005c097054e00343c081c905f2025c153964d00161bb49d84021857e45ac7cb400d812e023401082a1265a0c4400680f903664f0c16740fd8af201a2046c00d01f2025c0028577036615d412d80fd025245148f5820328721f42013c18f1ead008601095e70556008412d800d01f2025c0d98027021a02340e18a5c821b001430789ef0aee2102013d2d30622433481e8187030a3c7c7ca93c30aea47aa010c0a9167209640108005012e02a459c866516c60be4006814101f252643d2802703720c240d795df29420a0410a402784b22ce45b0912712261f7404b8b7516da5b0c510400d81f25264054961726c64f3c1c283830c9609743768311004e52549e78b3926c62d8412c839b293207cc5bb81d71fa241bc0c0818b200200347b340ff95563c9a054c2310f5a4d9c05440f78f4a048a054c0850152096c00280f70aee025c42c80fd040503de04b82a1182d02a6002825b012e0a943d287812b4e02a45fb80cf061203fc8d280f681ff4f3c155807481ef025c85583c11c36010a067c26d052102a6967857727861c5c07d4025829e009204ec55502a1024e3ac82008117079413340898226509203dc7a50a81007e2cf801e80e30f240874025a2a20da43199152800b009464a809718ee02140028a63028a071c04b940300e2067c09c881302e901c600281c700e21574531407194c6071c1cf839d010a00140a2802500e232545d18b4f0f4a36943208c81099a4442038c2a9038d01960a2855d26dd00965318085179e1cd41e28005038e15749b04021873e2882002c25b18d601ec0448005007a02740d1874b02060dbc2fa873f02f202142b58bcf07a60a94ab884590c9e192412485690a6a02b497d877f0e2e4d9c2c284d701d6168c2cf880f021a3cc403e810b0116558c02f8065184602cc04980210c063adc71981f1004a05fc9288070811701f4798826107f61734875828722ae3a3c73c885724a20b947bd4005849231ac03d85690a6a02b497d8717179e02149b3809d0ad6161404481c702a605548bb81d100b64af47919423021a042c067873f0eb200141fc80272866068c47e80a903f63b0c7c78f571f2210040b6808a819f050438b84d70bea1dbc1bd8c9514c60f141318b54804b0d0c5d14005813a31ac03d856b011215a429a917703a2043402d9423049202b497d8bcf010a4d9c030815318460ff401281f11b8e042c95e8f231c663adc08f917107d616143a58627041a01f40c8807124a23ffc002821f1a8901c67b08ecd00e23e148ca8fa880f71c5c63584d7010a02243bf8249179e033c39e807b0bea03dc0d980ff0ede15dc2608c5d14c64514085830081ff0c3c23740cf98d6135c12480cf028254e2067c0850492033c5e7409d98d6135c042808904922f3c32087a5013a04fc0a080cf992a31745318d1d18ed0276044808518d6135c32087a5179e1cfc39381c70a6a15a49b380ad01fe02741c5832f07462d3c33781a707f25a1c086810b039e07340fb813d1572330406785651c9104f60e383c5048e04f425f88530da646d20e7c43908dd069e044809d07462d3c635838b09ae190439f87a50e4e071c6448c9519021a240d3409d98d603ac0448c6b09ae19043d2830923ea14d405683eb0662073c04e8191810a2f3c12181c7123e49ec6c48c80821b092462e4089981e092462e810d0f3208940e3810d18d62f3c124856b0322022463b410d98d604341248c5d179e0f3c13b84e90e960924085824b23d63e7c2d1859b1f3a3d640e3859f1f36442c2b2804684970f3c13b84e918d61d2c2b4824b1f3e168c2cd859f1eb210cc7a48f9b281a442c2308e4084970924a504089808e022434f424998d615d42b38276848f1a3c3448cce84874e5c64a4233910240ea10bd0011dfa060c7b341ff86120cc20fcc2450109008e01182ba83d70bcc17541e785ee34f4232845d1c8d070674791491a4906de11981c0831b1964b5b417f9e6e3d3c0bf8eba82bf39f485b8ed882971c5417e861d04ed04fe3a088c6827b2454491911e8247048c1394139916e2454323400b8c4a4b5c00589a1047210ca091c6410345037632b8c00808f011c52c408f805606da023c0dd148e087453480471442023c6ff8a14811f011c5108a47043a0374534873311d6246c8908a09144e1f6c48e88c9077a13cc09c931f14be4d942f8808f14ba048c4d7923914c6374c5324123a6ca17c410e8a470da61c1c09f8a650f0e374c8fb8a63197e1852047c0dd14d21ccc0238a21148e23ac48d87db043a04e498f8a5f0246296c8908a09144e04f43838a651ba6023a09ec21d01ba29a439980471442291c475891b0fb604e495b8a548273048c52d80471442291c10e80dd14d21ccc475891b224228245138691077a)))) (q (q (ReplayFast.packedGroup 6 0x9542f88023145e0c0c6ec81f702fe014c51080a714c1014e0ba80a3031a4a9c0ec4023800a289c0428013005e299411e84b30f3e24744278a59131228ba009c005002609e400581fd00ee0d640d987ad0922014a009c1b3000a0d6403b82510f02042413c829301ee03e40fe8053287202b401180b900b2079402e82d5002606140f8813d22ad014e04281bf00d2045a01dcc710aba156c0e9400584a2586c1d19187021203dc01d80bb038a054c98a80552872031c0eb815100a601ec1ad892b0009031e12883a3035a461a05dc109014601ee12883a3230e01ec1e940ad81aa1e0435192a0813f025c2c140658b4601cc2b4940d0b36159c2b5858509ae1dfc130874b015a046c07592fb294203b49148f311d6e0d84032809d06f60f4c40782a5106e01f40bc942300ba016c05d80db22ee0c540f0820d10ae3794928886b25aa42c4851902302de0e8204ed31b21f901960398085231634ec997880f00c7080c58b86af01fd00ae3d68138804f56f40b281a0802b570c04f8b0d02b60274042810500ca034c1578027002a031c096917122ee524c0769229028a3cc40308805038226348ba922b2b7a496403181ed1326088c0778217094a00ac1739196802b027404f810500ca0abc0428097002a40dc09680ed1eae2014a424027813a027c0828065055e056c0428107012e15dc00a92bf206e3bb40968026820f027c0ad809d020a019415780d3010a031c95f812d24ee56f2069c09f020e03ec07e92cf01a60194082809d010a0abc778812d2b79041e04f80d302ba03b40a2810702ad0686a428f56828b02741578065020a027c042812d01da194440282d91de256f2069c09d012e047c0034063813e03b40ab80810ca205740e1809f22ee016c031859f01a504ee0c18e2e813f041404f40918122021437786f90efe3b6c012852f0a2a125468f40b182da058c45640af888656da04fd5c304d20214032812d00e901963d683ce804b15fc0018582802b0274042819f04f6009404e8085052a30240a1809f00ca1eb40828085013a30240a18295002a02bc7f1401580ca02c439e9623002a17d2057c3b71795027e0ad809d020a06cc1378fc080cb027414a80650e1e021404f8305118a02bc9e2866d1969027e0428c2d0e1e300433695cf177501960428b932c722ec2012c13b052a021404e8145013e00940a3855d00ca389c6718c570e1e18fa032c53d02b6021404e814500c904ee04e8085033e14f40ad814504d2019608281b31f81009604e855d010a051401280650276577446088b5272e244c7168b8a82770274042802500ca051414a8b930e1e157404f9368804b009404e82ad010a30b40cf810503660682012c09d055a1574042813b004a0edc5c7413b813a0ab42ae8085028a1c3c09d915126661b842d0413b815e021404e82ad0aba0092058c007013b02145238a27060a04ec00c8243013a02c43878391048e2a541188a98848f02145238a2701620e4404e91a314d102c604e813b048d0276121813b0032291c02380850ade297410e80b114b602745324243808e15d45238a27027608741c8870f00320c141218084848f0064164424394d22994118c3bf0a7104ee12180470ade08c45238085043a02c409d42318462090e10e80470486291c5138085118a091c2b9803714f1091e2ba8046848729745138a47010a08741c8902d121247e48a185a114b500660238741003108e63d6932e8463159c023422589fe15f210ac3d3058a1b5a107c1790fd101de0068097041d00364378007058e326423f886f00ee481400685690ace32c415992b112361f6c6ae908a841f001c43740058dc60012005c6a90015080617f80048197032c00241fd8bf2001200cc0190009041e0838004812b025400241d983b20012063c6a9018d05f60be800483f7094c002402d8d5200b201dc03b0009044608880048333066400240d581aa00120fcc9b500090386070800480b301640024115822a0012044c089000907ce354960080f701ec00241e58d5a00120ebc5b70009073e1f08004839b21cc00241c98f2600120e3c20f00090716b4880048097012c00241c3901600120d8c7ed000906be3f38004835b35b400241a78d5207f20c8c6670009062e53d8004830b2604002417fac420012037c06f000905d6326800482a7576c00241519aae00120a7c6a9276504fe9218004827b184c00241398d5209da099c6170009047e3db800482371f0c00241138d8a0012087c6c10009043635e800481fb1a6c00240fb8d32001207cc697000903de33b800481eb19cc00240d38d52132a067c6a905f102a6354862481470bbc002404d8972001201fc6a90265004e3658004801b1c1c892400b801600fc0548005012e2dd45b68b73010a27d4510400b807e004c3c083c90d4a025c006838b00160bb43b582a12a8202140d98245009a01a60798588809b025c1e4803f0366021415087a500d206b407e400b8026189404b83c9231e01340058084809b004c04b825b000a0f2400691a50d4a00fc3d287810146033c32480d310220132069c013007e0f24006838b012e18948c7811b054207e2067c7810dd61e9438093b101f6025c2bd858902f5028e1e480f7001901c618780f4809b008c11c965f026500fe00987a50f02001403883c9007e1814006825b01d6) (q (ReplayFast.packedGroup 6 0x1c3c04281b314aa019c00381a3055640f4299829303024332033c06714d101a653480650092025c52e8a5500d229a43d283611c1a1df431440699c4222d4489934d023e2992033c11f00cb019400580e7008d019609c821d025229542b48a6901be296a030c37d0ca1013e71c818f1c5100de076811b005a013c0728d7700761db4026801d0e0215340ad800d006e040411d81ff01ae187c0f7404f910a0194af5404d812e0574034403b80de0562016d439229235dc076806f2785003601d82ab001a0054009800b004a0dccae580852bd62634096917101da524c8bb85892786018492c91c9005a05ec11a8077007e4714106400d8076004c00a837303e6003201dc0150026002c1b995cb010a221403383d9009e0134ae1803b025a4722033c01506e60dd40309176809f0054009800b05560ad4026c015000e0f6416f801300160094026867b0cba00541bd83b30f02167c2cd89c30326247c8b881db11b21b9435985f101c5013600a8013001600943c080ed22ee0564062814e8027005404b802500260aac01ac11b000d004e0e88015009a013c00995eb01f611cc2c28373113e572c04287d1038204b48b880ed292645dc79893c30332140c030922b24b20914119810d01ea076c0f6803503d648cc6f08050809f00541b995c30026003600a8781090a003407680a92c3e162408a400da2ee2832002c07b010a159c2b4811b0b4600340278c4f186a019c6018005168a30d43368c4f09ae021452b96870aca021ca5092171b31019e33683bf1b32159452b404f801a01ec2b3811b17ca0214b49891b0fb6013c03a8047056e357c0334075808e1d54033cc012026445a027c07b0ace046c5f2969312361f6c48f868f001a166c2d18005009e23fc93d868f14ca295450a87072b260e2c155803d0e4a153c98183eb00ce297c2d685c304ca2572033c1550efe0fe404482fb0221013e027839f16a2357c5a1404f91fe2d64ac98236801b00342b481e8801b01ec2b3811b17ca166c2d1859f010a15a404b868f2d26247c48e8921112e213c40b804f001a0754135844908f60ffca5082b100ce0b0c1338075032e26240a0819b0206025410e8163000101d604281951dba13dc049400d801a15a42b3859f0b36046c04281830142026c26b85a30efe025c135825901fa528403a92fb03ce1fec0c8805b282d01d6a508085014209641358183030e026c26b877f00ea3e9c7648fab08c2153c72281752d0d01d610e8085013611d47cd838d06020254145400d810a028404d85670236135c2cd85a30b3e15a404b8259001a1c9498192fb00ea00141e7813e80eb087413582712d0e021c73884751cdd003600a8075000a04dc15581a3001a40a204ac4d706b604041e98749012a178c15e8207040a07ec289918d0472513204ac3d3079e095c0fc81130401013e08d804e81274174230845d1ce6413ca0692fb20ad01ee04b8bb280eb00548bb8005034600f2037c54d0ad61dfc034ce89101d01761e383c50421015e15180c302cd01263d2805d09ae012400a812d014a1eb42bb8015010a15ac08f81c7000e297409182ab00ea009c43b8610809301740e8877d002a04d4024805680bf047c0e3405d89ae15d43208047023e15ac06540578dda1c9438b8057070d0166150813080af001c0d14055a14a06f2008c1bf1e623adc60b81bb005205b41108eef0022411c09780bd0a4d00de1b980130046001c0058251053e477ca3b9175053200dc02b805900aa002c39f919106b61c942cd885500ba06dc3b8405d8b36167c00581a705d101668ab800b00a9015e01b8373053251dc128829f0026001c005854d0416015611a83d2806f0dcc128829f0cba008c2cd859f038245d4a3b837b0766004c003800b010a1d2c3c0826100f20154166803700ae159c07585690a9a47ac61b80b3101e3cc402f960b02f2106403e8de50fe630fc02c8ea7107a042c5184057806e01541668373004651dc1bd801300ae30fc003874b0046004c1b9837b00aa0b3402b81790f0201e405f803704a20a7c32e859b0b3e07041d9800b00ba01a4497858280d3215c2c284730ada12548f580591cf201f4798805080bb01e43b1875911b9016630a8c4680af45d4003878100ad00de01b82e080af1cfc2f585ef0ec612542e4809e806f008c1b9859f06f6004c00387810ad2153401b880f1aed0156009800b07a5008e009801b801604e2009c0070f0203dc08d811f00360ddc011889f2b96015400980f3033215fa009c0130af901563b28224804709440d8801b000e046c1bb811f0f0224bc2c0401b80aa008c07981590a9e001c3c0802301e6006c128811103ae04740d6838080371e0400d4023800e046c08f80230a5e00ba02ac0f704a21e04040807302f900be12880f70391008e003811b023e03dc12881c9000e1d0408d811f01ee0944b07802301d613740ef814b012601bcb2b946e80475764009c0070e8209443c0857f039e06bc02b93b4800f570c002c00506b201dc0098085000e04b40298023206600bc0df837324b205c47338073110a45dc2b5854f00b60f4c0848094805f45dc076805b005d014e04286032872483a011c08522ee03b402d8023005f0b8c9e14023837e0dcc788816f0e55004e009800500ee289c3c08109005e12cc11e879f123a213c4648a650e16) (ReplayFast.packedGroup 6 0x167c00b800d0016025c042936708660f3c084800b012e005c0069367010a10cc1e9838d00221e0400e81a306de006c146829724aa17443578027101e008401c80c50049009e00b800d26ce02140668cd902c63b940c18f4c80431d642fa401b801600340019367002e02141c680cd0256006c09081891c9a118461b810b0115007600883a306560cbc18a878102121d2c00b800d0016025c2c2808526ce10cc1c686030b360f4c1b88149003a00946f5812b206238cc00d8eb901a2023c216821f0506149c42d806a803b002c006859b0006005c9b38085019a00442b486a7001e006c42180990e6e0b5c01f8193238a45b200dc017001a4d9c04280cd0256046200bc5a30015004600585a3001a002c9b38085141a50e406682db02be05a479a8003001e00340058a0d28724d9c0428433007a35ea007c057021630dc2ad85650431003600585a30212002c04b815d001e00342cf801107a6090401b4011801a03b46e480730022027424240118016025c00b800d28720214167800f23d6009c0b788850b3e04240768dc900e605040318759042606e404e88fc801b003c084800b01da0044006807902b215a495f802d257a01b402d95e722ed0036008800f002e02148f5801b001a0534839816d02e23d5a006c00f0016025c00b8085002247ac2cf87d100360034753842f021200dc10a83d3057a3af4719859b0e96007412280211daa39d2010c00b02f2161400b91eb1d7a05ac83180212029007600581090e96025c10a81790fa23a9c21783d3057a38cc2c2801d02da05c481d900d0043049410d9250803b38cc042801d02de04ea00ec0211ce50036005809702ba0f4c07685890212167c0078037057201343b6803b0a9a0074006819d03fd0086092800b0fa210b404b83d3057a398c084874b0b0a3a9c10a821b02f2494200dc017010a47ac05a8027059e05bc0b8804e8023003c0058097002e02148f583cf24ee3cac05a400f801e48a400d400f8042002c04b8017265e03b4aaa81090e96057404291eb06ee003c2b4854d0b3e166c4078063257a016c8bb871705a64c0c18a832f0e7e54bc0bc94390016166c2cf807d0b0a005c04291eb02e62c9479881c106a622ac42d8fb50ffa48240198fa8801f0de4010800b012e161400b932f01da55541c581090e9602148f5888502b201e412281bf162e34942cf859b004a0524111820300aa11cc833842d0d5e003c07f81bb002245ac01484611d7a0142010c00b012e005c99780ed2aaa04240ae83f100360de41bb802f2b96056404080790b3e009401a931b019e1a9c16e8021045645ec0714035a2ee068c0a7828f02f500be1f8801b06ee002c04b8585002e4cbc076955502121d2c0ae808523d615a42a6854f0b3e166c95f880f04063cc402a8e33037e03fc2168227005e45dc0d185f5009614a439f8ebd041d00be2b492bf0e96161439281b90e7e10dc0bc8eb724a1006e00580970b0a005c99780ed2aaa04243a5815d010a47ac00a815b1e5649dcb118725064a166c2b4854d002200d42d840178006002a007c02f0aba1112005c109002e003c04281b302721df400591a50f5a00549b38433126650e4058811900360caca208053015e02348ad80428037003c00a824f0e7a04e200bc01b001e0054192872502721df439e85b10a9a056a007c1b3002e003c005802b826e1c5c01587410ec20022015c08305a61354004400f802e04dc38b81b703660054190802b02721df439e85b10082003c2fa84d509b252843a58455283609fc86e90d321b641c47ca85bb18e61494308957721a900ae00b8015064204dc38b81b7036603ac09c875d08aa1df42d8800f099a02dc00a936504fe00ac022839706ce302c48483cd23f205842a1404584ea09ec1e6402b881202aa00bc13903661d2c005873d002a1c944f78771010a4d9c015801700b22ee45e58b6304ce198414e402b810a005418a827b19c6067c1cb8143028e2f2c62b83b70e76042c0228f7f1f262a7c36e4017810a002c00b8bb91796099c1cb9630802f002c00a805d016e07840158017290e037404283b7072e030409781d50aea02aa02ed0291eae0cd4015903680b30f2c11780168097053c160876a808f1dfc02c40358e7e106a017c05d03ba0f041044019843a019c3cc8019005e15f400c8067008e09f41ab80690069011e032811a806b296c017c02f00de2972017c0670b0a0064023879900ca00bc00c804700ce00d42c281b307161e043cc88fd0612032413c4035803201bc03387990b02019c0378a5d006a19bc00c879900ca012c03a8357123a246c45087db0f165c2438286d1186e09e40c581330e7e0ffc27c82fc8097019c00c804b09860d5a025c45300de297448f891b11a61f6cb84928b0032011c033879900ca29cc5389571009603d417d81c880df0194002403580de285400c804700ca00d2037c019008e019c3cc8065005e285200cc06f14b6159c52e84dd00ce019403b8a6500321d0438b852f0c820bf45138a5502661c3c336855f14c208f48f0407780de296c2b380670f321d2c13c406f80ce01bc03ac0670e6a28ba037c35700d346cc52a406794d2019c0238a4700ca006404b80490542296c5328707010a03c42bc8a57297222dc45a9237122628bc9aa812680cf0194534809700920a8452d8069144e))) (q (ReplayFast.packedGroup 4 0xc1c0800d00fe08b40fa4009800a09e4001815d00020dcc1bd81ad01da16d4015810d001a08b431b8008801b00140019493125e0022005c0050002071c00180850afa572c43a853104fe01e460b4007810a49dc13980b4800b0214003800301da0034167800b00020012006c003000201e40028158800f0f3c001806102ba03b4000837306f6003400381ad000a572c0ac80e10396004c11480f503690036000811a8007003406c8002801b000c006808526ce03340078deb0015003e000811b010a025c00383cf287210ca006c00d118e0034001800126ce071c38b84d50a5e13c46a683df001e024412f400f800214bc26a87170e824d9c0429439125e1784219835b079e45bc03881cd0ee10036000805e800700040018047001a09fc0249571118e116422b800f141a071c0d5892f00e20052007c003036500360019367010a06cc0664003a6ce000c04285a30199000e2d1800326ce02140008025000a003a005c0e903c602aa000c085003650e4006800b0002005c00880970b0a4d9c00f80030b3640c400e83d3079e0dbc08488f9059a0b443a58e8f004a00cc007812501d60084a2088572c16154480b817900fa4942012c11902c605b471b401d80160034001801b26ce50e40008017012e02c408c800f020649dc84e401b8016) (q (ReplayFast.packedGroup 2 0x2140028279001200440cf9367000603b4011815d0002162400683790346554c19781c302221c9400589a1037207242c0875b021e57ac0e08e1b02ee4614813823f092a003a008c085034a00c2007cf310002067c5db896b011e49ca006c00500060004015800d0dda1bd41bf808302221dc2006d499000a) (ReplayFast.packedGroup 1 0x64ae180010006025c02f400380120f3c004800301da2014328922926ce056c00a815d010a001400081c70a9a49dc00381bb01ee06a43a081c88013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35420 : (runProg 6 (evenMask 217) (s35420,get4 s35420 0) p35420).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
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
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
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
  have Z6005 := (m.poolC false [5, 39] [48] 0 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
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
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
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
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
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
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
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
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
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
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h32 h64 h74 h78 h79 h91 h96 h102 h106 h110 h111 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u42 := (R u106 Z2136 106)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s35420 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3388,Z7401,(R u1 Z5 1)⟩,⟨Z942,(R (R Z4743 u78 78) u79 79),Z942,Z942⟩,⟨Z1777,(R (R (R Z5509 u32 32) u96 96) u102 102),Z1777,Z1777⟩,⟨Z2677,Z6577,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z219 65),Z3645,Z7578,(R u65 Z219 65)⟩,⟨Z1107,(R Z4854 u78 78),Z1107,Z1107⟩,⟨Z2007,(R (R Z5639 u32 32) u96 96),Z2007,Z2007⟩,⟨(R u53 Z2807 53),(R Z6802 u110 110),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u106 (R u74 Z482 74) 106),Z3861,(R u106 (R u74 Z482 74) 106),(R u106 (R u74 Z482 74) 106)⟩,⟨Z1235,(R (R (R Z4989 u32 32) u79 79) u96 96),Z1235,Z1235⟩,⟨Z2217,Z5974,Z2217,Z2217⟩,⟨(R u121 Z2944 121),Z6960,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z708,(R Z4328 u91 91),Z708,Z708⟩,⟨Z1495,(R Z5251 u102 102),Z1495,Z1495⟩,⟨(R u111 (R Z2452 u79 79) 111),Z6274,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7239,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3472,Z7428,(R u65 Z31 65)⟩,⟨(R u4 Z986 4),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1825 4),Z5538,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2710,(R Z6674 u110 110),Z2710,Z2710⟩⟩,⟨⟨Z301,Z3719,Z7643,Z301⟩,⟨Z1127,(R Z4886 u78 78),Z1127,Z1127⟩,⟨Z2033,(R Z5659 u102 102),Z2033,Z2033⟩,⟨(R u117 Z2845 117),Z6842,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3885,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u74 Z1317 74),(R Z5034 u79 79),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2259,Z6038,Z2259,Z2259⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7003,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z771,(R (R Z4439 u32 32) u96 96),Z771,Z771⟩,⟨(R Z1521 u32 32),(R (R Z5346 u32 32) u96 96),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u111 Z2489 111),Z6326,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7263,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3547,Z7453,(R u4 Z144 4)⟩,⟨(R u53 Z1030 53),(R (R Z4810 u78 78) u91 91),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u68 Z1862 68),(R (R (R Z5594 u32 32) u96 96) u102 102),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2735 53),Z6755,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3762,Z7718,(R u4 Z340 4)⟩,⟨Z1162,(R Z4914 u79 79),Z1162,Z1162⟩,⟨(R Z2077 u102 102),(R Z5704 u102 102),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u128 Z2900 128),Z6906,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z599,(R Z4044 u78 78),Z599,Z599⟩,⟨Z1394,(R (R Z5102 u32 32) u96 96),Z1394,Z1394⟩,⟨(R Z2316 u47 47),(R Z6088 u110 110),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u121 Z3028 121),Z7179,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4465 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1570,(R Z5429 u91 91),Z1570,Z1570⟩,⟨Z2583,Z6406,Z2583,Z2583⟩,⟨(R u128 Z3304 128),Z7297,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3591,Z7477,(R u68 Z171 68)⟩,⟨Z1076,(R (R (R Z4833 u32 32) u78 78) u96 96),Z1076,Z1076⟩,⟨Z1939,(R (R Z5623 u32 32) u96 96),Z1939,Z1939⟩,⟨(R u53 Z2755 53),Z6779,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3809,(R Z7772 u110 110),(R u68 Z378 68)⟩,⟨Z1186,(R Z4968 u79 79),Z1186,Z1186⟩,⟨(R u121 Z2125 121),Z5834,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2928 57),Z6926,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z655,(R (R Z4137 u32 32) u96 96),Z655,Z655⟩,⟨Z1447,(R (R Z5195 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2363,Z6214,Z2363,Z2363⟩,⟨Z3088,Z7197,Z3088,Z3088⟩⟩,⟨⟨Z895,Z4616,Z895,Z895⟩,⟨(R u65 Z1692 65),(R Z5462 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2647,Z6494,Z2647,Z2647⟩,⟨Z3341,(R Z7349 u110 110),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3428,Z7411,(R u1 Z13 1)⟩,⟨(R Z964 u91 91),(R (R Z4747 u78 78) u79 79),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1789,(R (R Z5514 u32 32) u96 96),Z1789,Z1789⟩,⟨Z2683,Z6602,Z2683,Z2683⟩⟩,⟨⟨Z249,Z3672,Z7586,Z249⟩,⟨Z1114,(R Z4870 u78 78),Z1114,Z1114⟩,⟨(R u111 Z2011 111),(R (R Z5643 u32 32) u96 96),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u53 Z2817 53),Z6819,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z506,Z3873,Z506,Z506⟩,⟨(R u121 Z1268 121),(R (R Z4995 u79 79) u102 102),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2223,Z5990,Z2223,Z2223⟩,⟨(R u57 Z2948 57),Z6972,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z716,(R (R Z4371 u32 32) u96 96),Z716,Z716⟩,⟨Z1499,Z5312,Z1499,Z1499⟩,⟨Z2467,Z6294,Z2467,Z2467⟩,⟨(R Z3179 u64 64),Z7246,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3495,Z7434,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z4787 u78 78) u102 102),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1833 4),Z5568,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2716,Z6716,Z2716,Z2716⟩⟩,⟨⟨Z306,Z3729,Z7661,Z306⟩,⟨Z1132,(R Z4890 u78 78),Z1132,Z1132⟩,⟨Z2042,(R Z5683 u102 102),Z2042,Z2042⟩,⟨Z2859,(R Z6852 u110 110),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z564 4),(R Z3996 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1325,(R Z5040 u79 79),Z1325,Z1325⟩,⟨(R Z2268 u42 42),Z6046,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 Z3000 57),Z7010,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z781 u32 32),(R (R Z4444 u32 32) u96 96),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1544,(R (R Z5351 u32 32) u96 96),Z1544,Z1544⟩,⟨(R u128 Z2500 128),(R Z6336 u110 110),(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨(R u128 (R u111 Z3245 111) 128),Z7273,(R u128 (R u111 Z3245 111) 128),(R u128 (R u111 Z3245 111) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3566,(R Z7457 u110 110),(R u4 Z153 4)⟩,⟨(R u53 Z1041 53),(R Z4817 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1874 53),(R (R Z5600 u32 32) u96 96),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2740 117),(R Z6760 u110 110),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3778,Z7733,(R u4 Z347 4)⟩,⟨Z1167,(R Z4933 u79 79),Z1167,Z1167⟩,⟨Z2081,Z5731,Z2081,Z2081⟩,⟨(R u128 Z2905 128),Z6910,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z606,(R Z4060 u79 79),Z606,Z606⟩,⟨Z1403,(R (R Z5119 u32 32) u96 96),Z1403,Z1403⟩,⟨(R Z2321 u47 47),Z6174,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R Z3050 u91 91),Z7183,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4484 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1594,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1594,Z1594⟩,⟨Z2602,Z6422,Z2602,Z2602⟩,⟨(R u128 (R Z3313 u96 96) 128),Z7301,(R u128 (R Z3313 u96 96) 128),(R u128 (R Z3313 u96 96) 128)⟩⟩⟩,⟨⟨⟨Z175,Z3596,Z7492,Z175⟩,⟨Z1087,(R (R (R Z4837 u32 32) u78 78) u96 96),Z1087,Z1087⟩,⟨Z1946,(R (R Z5627 u32 32) u96 96),Z1946,Z1946⟩,⟨(R u53 Z2759 53),Z6783,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3828,(R Z7787 u110 110),(R u1 Z398 1)⟩,⟨(R Z1208 u32 32),(R Z4976 u79 79),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u106 (R u74 Z2171 74) 106),Z5843,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u121 Z2932 121),Z6934,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z662,(R (R Z4204 u32 32) u96 96),Z662,Z662⟩,⟨Z1471,(R (R Z5222 u32 32) u96 96),Z1471,Z1471⟩,⟨(R u111 Z2429 111),Z6234,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3092,(R Z7211 u110 110),Z3092,Z3092⟩⟩,⟨⟨Z903,Z4672,Z903,Z903⟩,⟨Z1706,(R Z5484 u91 91),Z1706,Z1706⟩,⟨Z2660,Z6510,Z2660,Z2660⟩,⟨Z3355,Z7365,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3456,Z7417,(R u1 Z17 1)⟩,⟨(R Z969 u91 91),(R (R Z4753 u78 78) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1808,(R (R Z5518 u32 32) u96 96),Z1808,Z1808⟩,⟨Z2692,Z6622,Z2692,Z2692⟩⟩,⟨⟨(R (R Z275 u66 66) u78 78),Z3680,(R Z7601 u110 110),(R (R Z275 u66 66) u78 78)⟩,⟨Z1118,(R Z4878 u78 78),Z1118,Z1118⟩,⟨(R u111 Z2018 111),(R (R Z5647 u32 32) u96 96),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u53 Z2821 53),(R Z6825 u110 110),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z517,Z3877,Z517,Z517⟩,⟨(R u121 Z1280 121),(R Z5005 u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 Z2233 111),Z6005,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u57 Z2955 57),Z6982,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z728 u47 47),Z4420,(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1507,(R (R Z5327 u32 32) u96 96),Z1507,Z1507⟩,⟨(R Z2476 u47 47),Z6306,(R Z2476 u47 47),(R Z2476 u47 47)⟩,⟨Z3183,Z7251,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3503,Z7439,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1008 68),(R (R (R Z4801 u78 78) u91 91) u102 102),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1838 4),Z5583,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2724 53),Z6722,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z328 u79 79),Z3737,(R Z7678 u110 110),(R Z328 u79 79)⟩,⟨Z1143,(R Z4895 u78 78),Z1143,Z1143⟩,⟨Z2053,(R Z5689 u102 102),Z2053,Z2053⟩,⟨(R Z2880 u64 64),(R Z6870 u110 110),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4004 u78 78) u102 102),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1336,(R Z5045 u79 79),Z1336,Z1336⟩,⟨(R u106 Z2272 106),Z6062,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u57 Z3010 57),(R Z7023 u110 110),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4452 u32 32) u96 96),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5402,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6358,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R u128 Z3291 128),Z7281,(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3577,(R Z7464 u110 110),(R u4 Z158 4)⟩,⟨(R u117 Z1058 117),(R Z4824 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1909 117),(R (R Z5606 u32 32) u96 96),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2745 117),Z6767,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3787,Z7742,(R u68 Z361 68)⟩,⟨Z1175,(R (R (R Z4954 u79 79) u91 91) u102 102),Z1175,Z1175⟩,⟨(R u57 Z2100 57),Z5746,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2917 57),Z6915,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z621,(R (R (R Z4071 u32 32) u79 79) u96 96),Z621,Z621⟩,⟨(R Z1419 u32 32),(R (R Z5124 u32 32) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2346 u110 110),Z6186,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R Z3074 u64 64),Z7189,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z871,(R Z4496 u102 102),Z871,Z871⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R (R Z5440 u32 32) u91 91) u96 96),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2611,Z6442,Z2611,Z2611⟩,⟨Z3317,Z7310,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3620,(R Z7527 u110 110),(R u65 Z202 65)⟩,⟨Z1097,(R (R Z4843 u78 78) u102 102),Z1097,Z1097⟩,⟨Z1950,(R (R Z5631 u32 32) u96 96),Z1950,Z1950⟩,⟨(R u53 Z2763 53),Z6787,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z3835,(R Z7819 u110 110),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1215,(R (R (R Z4980 u32 32) u79 79) u96 96),Z1215,Z1215⟩,⟨(R (R u106 Z2183 106) u110 110),Z5855,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u121 Z2936 121),Z6938,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z672,(R (R Z4261 u32 32) u96 96),Z672,Z672⟩,⟨Z1475,(R (R Z5238 u32 32) u96 96),Z1475,Z1475⟩,⟨(R u111 Z2435 111),Z6246,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3102,Z7221,Z3102,Z3102⟩⟩,⟨⟨(R Z914 u66 66),Z4708,(R Z914 u66 66),(R Z914 u66 66)⟩,⟨Z1724,(R Z5492 u91 91),Z1724,Z1724⟩,⟨Z2666,Z6534,Z2666,Z2666⟩,⟨Z3373,(R Z7379 u110 110),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3467,Z7423,(R u65 Z27 65)⟩,⟨(R u4 Z978 4),(R Z4763 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1816,(R Z5525 u102 102),Z1816,Z1816⟩,⟨Z2699,Z6646,Z2699,Z2699⟩⟩,⟨⟨(R (R (R Z280 u66 66) u78 78) u102 102),Z3686,Z7633,(R (R (R Z280 u66 66) u78 78) u102 102)⟩,⟨Z1123,(R Z4882 u78 78),Z1123,Z1123⟩,⟨Z2026,(R (R Z5651 u32 32) u96 96),Z2026,Z2026⟩,⟨(R u117 Z2835 117),(R Z6835 u110 110),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z543 u91 91),Z3881,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1299,(R Z5021 u79 79),Z1299,Z1299⟩,⟨Z2247,(R Z6016 u110 110),Z2247,Z2247⟩,⟨(R u121 Z2976 121),Z6992,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z758,(R (R Z4428 u32 32) u96 96),Z758,Z758⟩,⟨Z1517,(R (R Z5341 u32 32) u96 96),Z1517,Z1517⟩,⟨(R u111 Z2485 111),Z6316,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3211,Z7257,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3531,Z7447,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z4806 u78 78) u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1854 68),(R (R (R Z5590 u32 32) u96 96) u102 102),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2728 53),Z6749,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z333 u79 79),Z3756,(R Z7701 u110 110),(R Z333 u79 79)⟩,⟨Z1157,(R Z4900 u78 78),Z1157,Z1157⟩,⟨Z2064,(R Z5694 u102 102),Z2064,Z2064⟩,⟨(R u128 Z2893 128),Z6902,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u74 (R u68 Z587 68) 74),(R Z4032 u78 78),(R u74 (R u68 Z587 68) 74),(R u74 (R u68 Z587 68) 74)⟩,⟨Z1358,(R (R Z5060 u32 32) u96 96),Z1358,Z1358⟩,⟨(R u106 Z2284 106),Z6077,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u57 Z3014 57),Z7175,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z4457 u32 32) u96 96),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1566,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1566,Z1566⟩,⟨Z2560,Z6378,Z2560,Z2560⟩,⟨(R u128 Z3296 128),Z7293,(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3583,(R Z7470 u110 110),(R u68 Z163 68)⟩,⟨(R u117 Z1065 117),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1917 117),(R (R Z5619 u32 32) u96 96),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2751 117),Z6773,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3799,(R Z7755 u110 110),(R u68 Z371 68)⟩,⟨Z1179,(R (R Z4961 u79 79) u91 91),Z1179,Z1179⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5802,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2921 57),Z6922,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4100 u79 79),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R (R Z1442 u91 91) u96 96),(R Z5135 u102 102),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨Z2356,Z6198,Z2356,Z2356⟩,⟨(R u128 Z3083 128),Z7193,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨Z885,(R Z4512 u102 102),Z885,Z885⟩,⟨(R u1 Z1668 1),(R (R Z5447 u91 91) u102 102),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2635,Z6462,Z2635,Z2635⟩,⟨Z3327,Z7334,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3639,Z7567,(R u65 Z212 65)⟩,⟨Z1102,(R (R Z4848 u78 78) u102 102),Z1102,Z1102⟩,⟨(R Z2001 u47 47),(R (R Z5635 u32 32) u96 96),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2784 117),Z6796,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3854,Z7835,(R u65 Z430 65)⟩,⟨(R Z1230 u96 96),(R (R (R Z4985 u32 32) u79 79) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R Z2210 u47 47),Z5966,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2940 121),(R Z6942 u110 110),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z677 u10 10),(R (R (R Z4317 u32 32) u91 91) u96 96),(R Z677 u10 10),(R Z677 u10 10)⟩,⟨Z1481,(R (R Z5244 u32 32) u96 96),Z1481,Z1481⟩,⟨(R u111 Z2444 111),Z6258,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7229,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z935,(R (R Z4737 u78 78) u79 79),Z935,Z935⟩,⟨(R u106 Z1746 106),(R Z5501 u91 91),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2670,(R Z6554 u110 110),Z2670,Z2670⟩,⟨Z3380,(R Z7388 u110 110),Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3422,Z7402,(R u1 Z6 1)⟩,⟨Z943,(R (R Z4744 u78 78) u79 79),Z943,Z943⟩,⟨Z1782,(R (R Z5510 u32 32) u96 96),Z1782,Z1782⟩,⟨Z2678,Z6578,Z2678,Z2678⟩⟩,⟨⟨Z225,Z3647,Z7579,Z225⟩,⟨Z1108,(R Z4855 u78 78),Z1108,Z1108⟩,⟨(R u111 Z2008 111),(R (R Z5640 u32 32) u96 96),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u53 Z2808 53),Z6809,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u78 78),Z3862,(R (R u74 (R Z487 u66 66) 74) u78 78),(R (R u74 (R Z487 u66 66) 74) u78 78)⟩,⟨(R u57 Z1239 57),(R (R (R Z4990 u32 32) u79 79) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u111 Z2220 111),Z5978,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u121 Z2945 121),Z6961,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z710,(R Z4344 u91 91),Z710,Z710⟩,⟨Z1496,Z5261,Z1496,Z1496⟩,⟨(R u111 (R Z2453 u79 79) 111),(R Z6278 u110 110),(R u111 (R Z2453 u79 79) 111),(R u111 (R Z2453 u79 79) 111)⟩,⟨Z3158,Z7242,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3488,Z7429,(R u65 Z32 65)⟩,⟨(R u4 Z987 4),(R (R Z4784 u78 78) u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1827 4),Z5559,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2713,Z6682,Z2713,Z2713⟩⟩,⟨⟨Z302,Z3725,Z7647,Z302⟩,⟨Z1128,(R Z4887 u78 78),Z1128,Z1128⟩,⟨Z2034,(R Z5660 u102 102),Z2034,Z2034⟩,⟨(R u117 Z2846 117),Z6843,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3886,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1319,(R Z5035 u79 79),Z1319,Z1319⟩,⟨(R Z2264 u42 42),Z6040,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z2981 121),Z7004,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z773,(R (R Z4440 u32 32) u96 96),Z773,Z773⟩,⟨Z1531,(R (R Z5348 u32 32) u96 96),Z1531,Z1531⟩,⟨(R u128 (R u111 Z2490 111) 128),Z6328,(R u128 (R u111 Z2490 111) 128),(R u128 (R u111 Z2490 111) 128)⟩,⟨(R Z3237 u47 47),Z7266,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3548,Z7454,(R u4 Z147 4)⟩,⟨(R u53 Z1032 53),(R (R Z4811 u78 78) u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1863 68),(R (R (R Z5595 u32 32) u96 96) u102 102),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2736 53),Z6756,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3763,(R Z7719 u110 110),(R u4 Z341 4)⟩,⟨Z1163,(R (R (R Z4924 u32 32) u79 79) u96 96),Z1163,Z1163⟩,⟨(R Z2078 u102 102),(R Z5706 u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u128 Z2902 128),Z6907,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z602,(R Z4048 u78 78),Z602,Z602⟩,⟨Z1396,(R (R (R Z5115 u32 32) u96 96) u102 102),Z1396,Z1396⟩,⟨(R Z2318 u47 47),Z6094,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u121 Z3036 121),Z7180,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4467 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1571,(R (R (R (R Z5431 u32 32) u91 91) u96 96) u102 102),Z1571,Z1571⟩,⟨Z2585,Z6410,Z2585,Z2585⟩,⟨(R u128 Z3307 128),Z7298,(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3593,(R Z7479 u110 110),(R u68 Z172 68)⟩,⟨Z1078,(R (R (R Z4834 u32 32) u78 78) u96 96),Z1078,Z1078⟩,⟨Z1941,(R (R Z5624 u32 32) u96 96),Z1941,Z1941⟩,⟨(R u53 Z2756 53),Z6780,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3823,Z7782,(R u68 Z379 68)⟩,⟨(R Z1203 u32 32),(R Z4972 u79 79),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2126 121),Z5838,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2929 57),(R Z6928 u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z656,(R Z4144 u102 102),Z656,Z656⟩,⟨Z1450,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1450,Z1450⟩,⟨Z2364,(R Z6218 u110 110),Z2364,Z2364⟩,⟨(R u128 Z3089 128),(R Z7198 u110 110),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨Z897,Z4652,Z897,Z897⟩,⟨(R u65 Z1698 65),(R Z5476 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2648,Z6498,Z2648,Z2648⟩,⟨Z3351,Z7353,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3430,Z7412,(R u1 Z14 1)⟩,⟨Z966,(R (R Z4748 u78 78) u79 79),Z966,Z966⟩,⟨Z1790,(R (R Z5515 u32 32) u96 96),Z1790,Z1790⟩,⟨Z2684,Z6606,Z2684,Z2684⟩⟩,⟨⟨Z250,Z3675,Z7588,Z250⟩,⟨Z1115,(R Z4871 u78 78),Z1115,Z1115⟩,⟨(R u111 Z2012 111),(R (R Z5644 u32 32) u96 96),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u53 Z2818 53),Z6820,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z512,Z3874,Z512,Z512⟩,⟨(R u121 Z1270 121),(R (R Z4996 u79 79) u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u111 Z2226 111),Z5994,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u57 Z2950 57),Z6973,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z717,(R Z4376 u102 102),Z717,Z717⟩,⟨Z1500,(R Z5313 u91 91),Z1500,Z1500⟩,⟨Z2469,Z6298,Z2469,Z2469⟩,⟨(R Z3180 u64 64),Z7248,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3498,Z7435,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1002 68),(R Z4793 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1834 4),Z5570,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2717,Z6718,Z2717,Z2717⟩⟩,⟨⟨Z310,Z3730,(R Z7663 u110 110),Z310⟩,⟨Z1134,(R Z4891 u78 78),Z1134,Z1134⟩,⟨Z2044,(R Z5685 u102 102),Z2044,Z2044⟩,⟨Z2866,(R Z6859 u110 110),Z2866,Z2866⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z3997 u32 32) u78 78) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u74 Z1326 74),(R Z5041 u79 79),(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨(R u106 Z2269 106),Z6050,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u57 Z3001 57),Z7016,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4445 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5365,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2507,Z6342,Z2507,Z2507⟩,⟨(R u128 Z3246 128),(R Z7274 u110 110),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3568,Z7459,(R u4 Z154 4)⟩,⟨(R u53 Z1043 53),(R Z4819 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1877 53),(R (R Z5601 u32 32) u96 96),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2741 117),Z6762,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3780,Z7735,(R u4 Z351 4)⟩,⟨Z1169,(R (R (R Z4939 u32 32) u79 79) u96 96),Z1169,Z1169⟩,⟨(R Z2082 u102 102),Z5732,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z2908,Z6911,Z2908,Z2908⟩⟩,⟨⟨Z607,(R (R Z4064 u79 79) u91 91),Z607,Z607⟩,⟨Z1404,(R (R Z5120 u32 32) u96 96),Z1404,Z1404⟩,⟨(R u111 Z2332 111),Z6176,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3052,(R Z7184 u110 110),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z854 65),(R Z4487 u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z5436 u32 32) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨Z2607,Z6426,Z2607,Z2607⟩,⟨(R u128 (R Z3314 u96 96) 128),Z7302,(R u128 (R Z3314 u96 96) 128),(R u128 (R Z3314 u96 96) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3601,Z7510,(R u1 Z176 1)⟩,⟨Z1088,(R (R Z4838 u78 78) u102 102),Z1088,Z1088⟩,⟨Z1947,(R (R Z5628 u32 32) u96 96),Z1947,Z1947⟩,⟨(R u53 Z2760 53),Z6784,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z3829,Z7789,(R u74 (R u65 Z415 65) 74)⟩,⟨Z1209,(R Z4977 u79 79),Z1209,Z1209⟩,⟨(R u106 (R u74 Z2177 74) 106),Z5845,(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨(R u121 Z2933 121),Z6935,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z666,Z4225,Z666,Z666⟩,⟨Z1472,Z5231,Z1472,Z1472⟩,⟨(R u111 Z2430 111),Z6236,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨(R u128 Z3095 128),Z7216,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨Z908,Z4676,Z908,Z908⟩,⟨Z1712,(R Z5486 u91 91),Z1712,Z1712⟩,⟨Z2661,Z6514,Z2661,Z2661⟩,⟨Z3357,(R Z7366 u110 110),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3458,Z7418,(R u1 Z18 1)⟩,⟨Z970,(R Z4754 u78 78),Z970,Z970⟩,⟨Z1813,(R (R Z5519 u32 32) u96 96),Z1813,Z1813⟩,⟨Z2693,Z6630,Z2693,Z2693⟩⟩,⟨⟨(R (R (R Z276 u66 66) u78 78) u102 102),Z3682,Z7618,(R (R (R Z276 u66 66) u78 78) u102 102)⟩,⟨Z1119,(R Z4879 u78 78),Z1119,Z1119⟩,⟨(R u111 Z2020 111),(R (R Z5648 u32 32) u96 96),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u53 Z2822 53),Z6830,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z518,Z3878,Z518,Z518⟩,⟨(R Z1282 u91 91),(R Z5006 u79 79),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u111 Z2234 111),Z6006,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u121 Z2973 121),Z6983,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z729 u47 47),(R (R (R Z4421 u32 32) u96 96) u102 102),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1508,Z5333,Z1508,Z1508⟩,⟨(R (R Z2477 u47 47) u64 64),Z6310,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨(R u128 Z3197 128),Z7252,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3505,(R Z7440 u110 110),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z4802 u78 78) u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1848 68),Z5586,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2725 53),Z6725,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z329 u79 79),Z3738,(R Z7683 u110 110),(R Z329 u79 79)⟩,⟨Z1146,(R Z4896 u78 78),Z1146,Z1146⟩,⟨Z2055,(R Z5691 u102 102),Z2055,Z2055⟩,⟨(R Z2881 u64 64),(R Z6874 u110 110),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4008 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1346,(R Z5048 u79 79),Z1346,Z1346⟩,⟨(R u106 Z2279 106),Z6066,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u57 Z3011 57),(R Z7027 u110 110),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R (R Z4453 u32 32) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1553,Z5407,Z1553,Z1553⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6362,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R u128 Z3292 128),(R Z7283 u110 110),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3579,Z7466,(R u68 Z160 68)⟩,⟨(R u117 Z1059 117),(R Z4825 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1911 117),(R (R Z5607 u32 32) u96 96),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2747 117),Z6768,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3789,(R Z7744 u110 110),(R u68 Z365 68)⟩,⟨Z1176,(R (R Z4957 u79 79) u91 91),Z1176,Z1176⟩,⟨(R u57 Z2102 57),Z5751,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2918 57),Z6917,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z644,(R (R (R Z4072 u32 32) u79 79) u96 96),Z644,Z644⟩,⟨(R Z1420 u32 32),(R (R Z5125 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2350,Z6190,Z2350,Z2350⟩,⟨(R Z3075 u64 64),Z7190,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z873,(R Z4500 u102 102),Z873,Z873⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z5441 u32 32) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨Z2613,Z6450,Z2613,Z2613⟩,⟨Z3319,(R Z7316 u110 110),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3633,Z7533,(R u65 Z206 65)⟩,⟨Z1098,(R (R Z4844 u78 78) u102 102),Z1098,Z1098⟩,⟨Z1977,(R (R Z5632 u32 32) u96 96),Z1977,Z1977⟩,⟨(R u117 Z2780 117),Z6788,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3837,Z7821,(R u65 Z424 65)⟩,⟨Z1218,(R (R (R Z4982 u32 32) u79 79) u96 96),Z1218,Z1218⟩,⟨Z2189,Z5865,Z2189,Z2189⟩,⟨(R u121 Z2937 121),Z6939,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z673 u10 10),(R Z4268 u102 102),(R Z673 u10 10),(R Z673 u10 10)⟩,⟨Z1476,(R (R Z5239 u32 32) u96 96),Z1476,Z1476⟩,⟨(R u111 Z2438 111),Z6250,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7223 u110 110),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z915 u66 66),Z4728,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R Z1734 u42 42),(R Z5493 u91 91),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2667,Z6538,Z2667,Z2667⟩,⟨Z3375,Z7381,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3469,Z7424,(R u65 Z28 65)⟩,⟨(R u4 Z980 4),(R Z4765 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1817,(R Z5528 u102 102),Z1817,Z1817⟩,⟨Z2701,Z6654,Z2701,Z2701⟩⟩,⟨⟨Z281,Z3690,Z7634,Z281⟩,⟨Z1124,(R Z4883 u78 78),Z1124,Z1124⟩,⟨Z2030,(R (R Z5652 u32 32) u96 96),Z2030,Z2030⟩,⟨(R u117 Z2836 117),Z6839,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z3882,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1310,(R Z5026 u79 79),Z1310,Z1310⟩,⟨Z2248,Z6022,Z2248,Z2248⟩,⟨(R u121 Z2977 121),Z6995,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z759,(R (R Z4433 u32 32) u96 96),Z759,Z759⟩,⟨Z1518,(R (R Z5343 u32 32) u96 96),Z1518,Z1518⟩,⟨(R u128 (R u111 Z2486 111) 128),Z6318,(R u128 (R u111 Z2486 111) 128),(R u128 (R u111 Z2486 111) 128)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7259,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3543,Z7448,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z4807 u78 78) u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1857 68),(R (R (R Z5591 u32 32) u96 96) u102 102),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2729 53),Z6750,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z334,Z3758,Z7703,Z334⟩,⟨Z1158,(R Z4901 u78 78),Z1158,Z1158⟩,⟨Z2066,(R Z5695 u102 102),Z2066,Z2066⟩,⟨(R u128 Z2894 128),Z6903,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4037 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1363,(R (R Z5075 u32 32) u96 96),Z1363,Z1363⟩,⟨Z2293,Z6078,Z2293,Z2293⟩,⟨(R u57 Z3015 57),Z7176,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z811,(R (R Z4460 u32 32) u96 96),Z811,Z811⟩,⟨Z1567,(R Z5424 u91 91),Z1567,Z1567⟩,⟨Z2576,Z6382,Z2576,Z2576⟩,⟨(R u128 Z3298 128),Z7294,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3585,Z7472,(R u68 Z168 68)⟩,⟨(R u117 Z1067 117),(R (R (R Z4830 u32 32) u78 78) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1919 u102 102),(R (R Z5620 u32 32) u96 96),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u117 Z2752 117),Z6774,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3801,(R Z7759 u110 110),(R u68 Z372 68)⟩,⟨Z1180,(R (R Z4963 u79 79) u91 91),Z1180,Z1180⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5819,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2922 57),Z6923,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z4104 u79 79),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R (R Z1443 u91 91) u96 96),(R Z5136 u102 102),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨Z2357,Z6202,Z2357,Z2357⟩,⟨(R u128 Z3084 128),Z7194,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨Z887,Z4520,Z887,Z887⟩,⟨(R u1 Z1672 1),(R (R Z5448 u91 91) u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2639,Z6470,Z2639,Z2639⟩,⟨Z3331,(R Z7339 u110 110),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3641,Z7568,(R u65 Z213 65)⟩,⟨Z1103,(R Z4851 u78 78),Z1103,Z1103⟩,⟨(R Z2003 u47 47),(R (R Z5636 u32 32) u96 96),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2786 117),Z6798,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3858,(R Z7838 u110 110),(R u65 Z431 65)⟩,⟨(R Z1232 u96 96),(R (R (R Z4986 u32 32) u79 79) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2212 u47 47),Z5968,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2941 121),Z6944,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z678 u10 10),(R (R (R Z4319 u32 32) u91 91) u96 96),(R Z678 u10 10),(R Z678 u10 10)⟩,⟨Z1485,(R (R Z5245 u32 32) u96 96),Z1485,Z1485⟩,⟨(R u111 (R Z2449 u79 79) 111),Z6262,(R u111 (R Z2449 u79 79) 111),(R u111 (R Z2449 u79 79) 111)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7233,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z938,(R (R (R (R Z4738 u32 32) u78 78) u79 79) u96 96),Z938,Z938⟩,⟨(R u106 Z1752 106),(R Z5502 u91 91),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2671,(R Z6556 u110 110),Z2671,Z2671⟩,⟨Z3382,Z7390,Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3425,(R Z7407 u110 110),(R u1 Z7 1)⟩,⟨Z950,(R (R Z4745 u78 78) u79 79),Z950,Z950⟩,⟨Z1787,(R (R Z5512 u32 32) u96 96),Z1787,Z1787⟩,⟨Z2680,(R Z6586 u110 110),Z2680,Z2680⟩⟩,⟨⟨Z228,Z3651,Z7582,Z228⟩,⟨Z1110,(R Z4856 u78 78),Z1110,Z1110⟩,⟨Z2009,(R (R Z5641 u32 32) u96 96),Z2009,Z2009⟩,⟨(R u53 Z2809 53),(R Z6814 u110 110),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z493,Z3866,Z493,Z493⟩,⟨(R u57 Z1242 57),(R (R Z4991 u79 79) u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u111 Z2221 111),Z5982,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨Z2946,Z6965,Z2946,Z2946⟩⟩,⟨⟨Z711,(R Z4368 u91 91),Z711,Z711⟩,⟨Z1497,Z5294,Z1497,Z1497⟩,⟨Z2454,(R Z6280 u110 110),Z2454,Z2454⟩,⟨Z3175,Z7243,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3489,(R Z7430 u110 110),(R u65 Z33 65)⟩,⟨(R u4 Z989 4),(R Z4785 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1828 4),Z5562,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2714,(R Z6694 u110 110),Z2714,Z2714⟩⟩,⟨⟨Z303,Z3726,(R Z7648 u110 110),Z303⟩,⟨Z1129,(R Z4888 u78 78),Z1129,Z1129⟩,⟨Z2036,(R Z5661 u102 102),Z2036,Z2036⟩,⟨(R u117 Z2847 117),(R Z6844 u110 110),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z3976 u78 78) u79 79),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u74 Z1320 74),(R Z5036 u79 79),(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨(R Z2266 u42 42),Z6042,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7005 u110 110),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z4441 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1533,(R (R Z5349 u32 32) u96 96),Z1533,Z1533⟩,⟨(R u128 Z2497 128),Z6330,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨(R u128 (R u111 Z3243 111) 128),(R Z7268 u110 110),(R u128 (R u111 Z3243 111) 128),(R u128 (R u111 Z3243 111) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3550,Z7455,(R u4 Z151 4)⟩,⟨(R u53 Z1033 53),(R (R Z4812 u78 78) u91 91),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u68 Z1864 68),(R (R (R Z5596 u32 32) u96 96) u102 102),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2737 117),Z6757,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3775,Z7721,(R u4 Z345 4)⟩,⟨Z1164,(R (R Z4925 u79 79) u102 102),Z1164,Z1164⟩,⟨(R Z2079 u102 102),(R Z5707 u102 102),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u128 Z2903 128),Z6908,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨Z603,(R Z4052 u79 79),Z603,Z603⟩,⟨Z1397,(R (R Z5116 u32 32) u96 96),Z1397,Z1397⟩,⟨(R Z2319 u47 47),Z6170,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u121 Z3037 121),Z7181,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4468 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1572,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1572,Z1572⟩,⟨Z2598,Z6414,Z2598,Z2598⟩,⟨(R u128 Z3311 128),Z7299,(R u128 Z3311 128),(R u128 Z3311 128)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3594,Z7481,(R u68 Z173 68)⟩,⟨Z1081,(R (R (R Z4835 u32 32) u78 78) u96 96),Z1081,Z1081⟩,⟨Z1942,(R (R Z5625 u32 32) u96 96),Z1942,Z1942⟩,⟨(R u53 Z2757 53),Z6781,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z384,Z3826,(R Z7783 u110 110),Z384⟩,⟨Z1205,(R Z4973 u79 79),Z1205,Z1205⟩,⟨(R u121 Z2128 121),Z5839,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2930 121),Z6930,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z660,Z4164,Z660,Z660⟩,⟨Z1469,(R (R Z5210 u91 91) u102 102),Z1469,Z1469⟩,⟨Z2368,(R Z6220 u110 110),Z2368,Z2368⟩,⟨(R u128 Z3090 128),Z7200,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨Z899,Z4656,Z899,Z899⟩,⟨(R u65 Z1700 65),(R Z5478 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,Z6502,Z2649,Z2649⟩,⟨Z3352,(R Z7358 u110 110),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3445,Z7413,(R u1 Z15 1)⟩,⟨(R Z967 u91 91),(R (R Z4749 u78 78) u79 79),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1802,(R (R Z5516 u32 32) u96 96),Z1802,Z1802⟩,⟨Z2690,Z6610,Z2690,Z2690⟩⟩,⟨⟨Z251,Z3677,(R Z7593 u110 110),Z251⟩,⟨Z1116,(R Z4873 u78 78),Z1116,Z1116⟩,⟨Z2013,(R (R Z5645 u32 32) u96 96),Z2013,Z2013⟩,⟨(R u53 Z2819 53),Z6821,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z514,Z3875,Z514,Z514⟩,⟨(R u121 Z1271 121),(R (R Z4998 u79 79) u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u111 Z2228 111),Z5998,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u57 Z2951 57),Z6976,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z719,Z4377,Z719,Z719⟩,⟨Z1505,(R (R (R Z5314 u32 32) u91 91) u96 96),Z1505,Z1505⟩,⟨Z2472,Z6302,Z2472,Z2472⟩,⟨(R Z3181 u64 64),Z7249,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3500,Z7437,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4795 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1836 4),Z5571,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2718,Z6719,Z2718,Z2718⟩⟩,⟨⟨Z317,Z3733,Z7673,Z317⟩,⟨Z1135,(R Z4892 u78 78),Z1135,Z1135⟩,⟨Z2046,(R Z5687 u102 102),Z2046,Z2046⟩,⟨Z2869,(R Z6865 u110 110),Z2869,Z2869⟩⟩,⟨⟨(R u74 (R u68 Z574 68) 74),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u74 (R u68 Z574 68) 74),(R u74 (R u68 Z574 68) 74)⟩,⟨(R u74 Z1328 74),(R Z5042 u79 79),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R u106 Z2270 106),Z6054,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u57 Z3002 57),(R Z7018 u110 110),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4447 u32 32) u96 96),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5369,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6350,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R u128 (R u111 Z3247 111) 128),Z7278,(R u128 (R u111 Z3247 111) 128),(R u128 (R u111 Z3247 111) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3574,Z7462,(R u4 Z156 4)⟩,⟨(R u117 Z1053 117),(R Z4820 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1879 53),(R (R Z5604 u32 32) u96 96),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2742 117),Z6764,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3782,(R Z7737 u110 110),(R u4 Z352 4)⟩,⟨Z1172,(R Z4948 u79 79),Z1172,Z1172⟩,⟨Z2083,Z5739,Z2083,Z2083⟩,⟨(R u57 Z2914 57),Z6912,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z609,(R Z4068 u79 79),Z609,Z609⟩,⟨(R Z1415 u32 32),(R (R Z5121 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u111 Z2334 111),Z6178,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3072,Z7186,Z3072,Z3072⟩⟩,⟨⟨Z859,(R Z4488 u102 102),Z859,Z859⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R (R Z5437 u32 32) u91 91) u96 96),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2608,Z6430,Z2608,Z2608⟩,⟨(R u128 (R Z3315 u96 96) 128),(R Z7303 u110 110),(R u128 (R Z3315 u96 96) 128),(R u128 (R Z3315 u96 96) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3602,(R Z7518 u110 110),(R u1 Z180 1)⟩,⟨Z1090,(R (R Z4841 u78 78) u102 102),Z1090,Z1090⟩,⟨Z1948,(R (R Z5629 u32 32) u96 96),Z1948,Z1948⟩,⟨(R u53 Z2761 53),Z6785,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z3830,(R Z7792 u110 110),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1211,(R Z4978 u79 79),Z1211,Z1211⟩,⟨(R u106 (R u74 Z2178 74) 106),Z5852,(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,⟨(R u121 Z2934 121),Z6936,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z667,Z4228,Z667,Z667⟩,⟨Z1473,(R (R (R Z5235 u32 32) u96 96) u102 102),Z1473,Z1473⟩,⟨(R u111 Z2432 111),Z6238,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨(R u128 Z3096 128),Z7217,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R Z911 u66 66),Z4692,(R Z911 u66 66),(R Z911 u66 66)⟩,⟨Z1715,(R Z5488 u91 91),Z1715,Z1715⟩,⟨Z2662,(R Z6518 u110 110),Z2662,Z2662⟩,⟨Z3359,Z7368,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3460,(R Z7419 u110 110),(R u65 Z24 65)⟩,⟨(R u4 Z973 4),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1814,(R (R Z5520 u32 32) u96 96),Z1814,Z1814⟩,⟨Z2694,Z6634,Z2694,Z2694⟩⟩,⟨⟨(R (R Z277 u66 66) u102 102),Z3683,(R Z7619 u110 110),(R (R Z277 u66 66) u102 102)⟩,⟨Z1120,(R Z4880 u78 78),Z1120,Z1120⟩,⟨(R u111 Z2021 111),(R (R Z5649 u32 32) u96 96),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u117 Z2833 117),Z6833,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z3879,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1288,(R Z5008 u79 79),Z1288,Z1288⟩,⟨Z2239,Z6010,Z2239,Z2239⟩,⟨(R u121 Z2974 121),(R Z6988 u110 110),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z730 u47 47),(R (R (R Z4424 u32 32) u96 96) u102 102),(R Z730 u47 47),(R Z730 u47 47)⟩,⟨Z1509,Z5339,Z1509,Z1509⟩,⟨(R (R Z2478 u47 47) u64 64),Z6312,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨(R u128 Z3199 128),(R Z7253 u110 110),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3506,Z7442,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z4804 u78 78) u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1851 68),(R (R (R Z5587 u32 32) u96 96) u102 102),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2726 53),(R Z6727 u110 110),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z330,Z3739,Z7688,Z330⟩,⟨Z1151,(R Z4898 u78 78),Z1151,Z1151⟩,⟨Z2056,(R Z5692 u102 102),Z2056,Z2056⟩,⟨(R Z2883 u64 64),(R Z6879 u110 110),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u74 (R u68 Z583 68) 74),(R Z4020 u78 78),(R u74 (R u68 Z583 68) 74),(R u74 (R u68 Z583 68) 74)⟩,⟨Z1347,(R Z5053 u79 79),Z1347,Z1347⟩,⟨(R u106 Z2280 106),Z6070,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u57 Z3012 57),Z7173,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R (R Z4455 u32 32) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1564,Z5411,Z1564,Z1564⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6370,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R u128 Z3293 128),Z7285,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3581,Z7468,(R u68 Z161 68)⟩,⟨(R u117 Z1062 117),(R (R (R (R Z4826 u32 32) u78 78) u96 96) u102 102),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1913 117),(R (R Z5617 u32 32) u96 96),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2748 117),Z6769,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3794,(R Z7750 u110 110),(R u68 Z366 68)⟩,⟨Z1177,(R (R Z4959 u79 79) u91 91),Z1177,Z1177⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5794,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2919 57),Z6920,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z645,(R (R Z4076 u79 79) u102 102),Z645,Z645⟩,⟨Z1435,(R (R Z5126 u32 32) u96 96),Z1435,Z1435⟩,⟨Z2351,Z6194,Z2351,Z2351⟩,⟨Z3076,Z7191,Z3076,Z3076⟩⟩,⟨⟨Z877,(R Z4504 u102 102),Z877,Z877⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R (R Z5442 u32 32) u91 91) u96 96),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2623,Z6454,Z2623,Z2623⟩,⟨Z3321,Z7323,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3635,(R Z7535 u110 110),(R u65 Z207 65)⟩,⟨Z1100,(R (R Z4845 u78 78) u102 102),Z1100,Z1100⟩,⟨Z1984,(R (R Z5633 u32 32) u96 96),Z1984,Z1984⟩,⟨(R u117 Z2781 117),(R Z6789 u110 110),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3840,Z7825,(R u65 Z427 65)⟩,⟨Z1224,(R (R (R Z4983 u32 32) u79 79) u96 96),Z1224,Z1224⟩,⟨Z2193,Z5954,Z2193,Z2193⟩,⟨(R u121 Z2938 121),Z6940,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z675 u10 10),Z4272,(R Z675 u10 10),(R Z675 u10 10)⟩,⟨Z1478,(R (R Z5240 u32 32) u96 96),Z1478,Z1478⟩,⟨(R u111 Z2439 111),Z6254,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7227,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z916 u66 66),(R (R Z4734 u78 78) u79 79),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨(R Z1736 u42 42),(R Z5494 u91 91),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2668,Z6542,Z2668,Z2668⟩,⟨Z3376,Z7383,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3470,Z7425,(R u65 Z29 65)⟩,⟨(R u4 Z982 4),(R Z4766 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1818,Z5534,Z1818,Z1818⟩,⟨Z2703,(R Z6658 u110 110),Z2703,Z2703⟩⟩,⟨⟨Z290,Z3691,(R Z7639 u110 110),Z290⟩,⟨Z1125,(R Z4884 u78 78),Z1125,Z1125⟩,⟨Z2031,(R Z5655 u102 102),Z2031,Z2031⟩,⟨(R u117 Z2843 117),Z6840,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z3883,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R Z1311 u10 10),(R Z5028 u79 79),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2249,Z6034,Z2249,Z2249⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6996,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z760,(R (R Z4436 u32 32) u96 96),Z760,Z760⟩,⟨Z1519,(R (R Z5344 u32 32) u96 96),Z1519,Z1519⟩,⟨(R u111 Z2487 111),Z6322,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨(R Z3233 u64 64),Z7260,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3545,(R Z7449 u110 110),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1023,(R (R Z4808 u78 78) u91 91),Z1023,Z1023⟩,⟨(R u68 Z1859 68),(R (R (R Z5592 u32 32) u96 96) u102 102),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2731 53),Z6751,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3759,(R Z7708 u110 110),(R u4 Z335 4)⟩,⟨Z1160,(R Z4903 u78 78),Z1160,Z1160⟩,⟨Z2073,(R Z5698 u102 102),Z2073,Z2073⟩,⟨(R u128 Z2896 128),Z6904,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4039 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1364,Z5077,Z1364,Z1364⟩,⟨Z2295,Z6082,Z2295,Z2295⟩,⟨(R u121 Z3026 121),Z7177,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4461 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1568,(R Z5425 u91 91),Z1568,Z1568⟩,⟨Z2581,(R Z6386 u110 110),Z2581,Z2581⟩,⟨(R u128 Z3301 128),Z7295,(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3586,Z7474,(R u68 Z169 68)⟩,⟨(R u117 Z1069 117),(R (R (R Z4831 u32 32) u78 78) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1935,(R (R Z5621 u32 32) u96 96),Z1935,Z1935⟩,⟨Z2753,(R Z6775 u110 110),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z373 68),Z3803,(R Z7764 u110 110),(R u68 Z373 68)⟩,⟨Z1181,(R (R (R Z4966 u32 32) u79 79) u96 96),Z1181,Z1181⟩,⟨(R u121 Z2121 121),Z5821,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2926 57),Z6924,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4112 u79 79),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R (R Z1445 u91 91) u96 96),Z5146,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2358,Z6206,Z2358,Z2358⟩,⟨(R u128 Z3085 128),Z7195,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨Z888,Z4552,Z888,Z888⟩,⟨(R u1 Z1674 1),(R (R Z5452 u91 91) u102 102),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2645,(R Z6478 u110 110),Z2645,Z2645⟩,⟨Z3337,Z7344,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3642,(R Z7574 u110 110),(R u65 Z214 65)⟩,⟨Z1104,(R Z4852 u78 78),Z1104,Z1104⟩,⟨Z2004,(R (R Z5637 u32 32) u96 96),Z2004,Z2004⟩,⟨(R u117 Z2788 117),Z6799,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u106 (R u74 Z470 74) 106),Z3859,(R Z7844 u110 110),(R u106 (R u74 Z470 74) 106)⟩,⟨(R Z1233 u96 96),(R (R (R Z4987 u32 32) u79 79) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2215 u47 47),Z5970,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2942 121),Z6949,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z706,(R (R (R Z4320 u32 32) u91 91) u96 96),Z706,Z706⟩,⟨Z1487,(R (R Z5246 u32 32) u96 96),Z1487,Z1487⟩,⟨(R u111 (R Z2450 u79 79) 111),Z6266,(R u111 (R Z2450 u79 79) 111),(R u111 (R Z2450 u79 79) 111)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7234 u110 110),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z940,(R (R (R Z4739 u78 78) u79 79) u102 102),Z940,Z940⟩,⟨(R (R Z1761 u66 66) u102 102),(R Z5506 u91 91),(R (R Z1761 u66 66) u102 102),(R (R Z1761 u66 66) u102 102)⟩,⟨Z2672,Z6562,Z2672,Z2672⟩,⟨Z3384,(R Z7393 u110 110),Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3427,Z7409,(R u1 Z12 1)⟩,⟨Z956,(R (R Z4746 u78 78) u79 79),Z956,Z956⟩,⟨Z1788,(R (R Z5513 u32 32) u96 96),Z1788,Z1788⟩,⟨Z2681,Z6594,Z2681,Z2681⟩⟩,⟨⟨Z248,Z3671,(R Z7584 u110 110),Z248⟩,⟨Z1113,(R Z4857 u78 78),Z1113,Z1113⟩,⟨Z2010,(R (R Z5642 u32 32) u96 96),Z2010,Z2010⟩,⟨(R u53 Z2810 53),Z6818,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z500,Z3868,Z500,Z500⟩,⟨(R u57 Z1248 57),(R (R Z4994 u79 79) u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u111 Z2222 111),Z5986,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u57 Z2947 57),(R Z6967 u110 110),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z713,(R (R Z4369 u32 32) u96 96),Z713,Z713⟩,⟨Z1498,Z5296,Z1498,Z1498⟩,⟨Z2465,Z6286,Z2465,Z2465⟩,⟨Z3176,(R Z7244 u110 110),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3491,Z7432,(R (R u65 Z34 65) u66 66)⟩,⟨(R u4 Z990 4),(R (R (R Z4786 u32 32) u78 78) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1831 4),Z5564,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2715,Z6715,Z2715,Z2715⟩⟩,⟨⟨Z304,Z3727,(R Z7656 u110 110),Z304⟩,⟨Z1130,(R Z4889 u78 78),Z1130,Z1130⟩,⟨Z2038,(R Z5680 u102 102),Z2038,Z2038⟩,⟨(R u117 Z2848 117),Z6846,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z3992 u78 78) u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u74 Z1322 74),(R Z5038 u79 79),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2267,Z6044,Z2267,Z2267⟩,⟨Z2999,Z7007,Z2999,Z2999⟩⟩,⟨⟨Z780,(R (R Z4443 u32 32) u96 96),Z780,Z780⟩,⟨Z1535,(R (R Z5350 u32 32) u96 96),Z1535,Z1535⟩,⟨(R u128 Z2499 128),(R Z6334 u110 110),(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨(R u128 Z3244 128),Z7272,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3563,Z7456,(R u4 Z152 4)⟩,⟨(R u53 Z1038 53),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1871,(R (R (R Z5597 u32 32) u96 96) u102 102),Z1871,Z1871⟩,⟨(R u117 Z2738 117),Z6758,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3776,(R Z7723 u110 110),(R u4 Z346 4)⟩,⟨Z1165,(R Z4930 u79 79),Z1165,Z1165⟩,⟨(R Z2080 u102 102),Z5730,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2904,Z6909,Z2904,Z2904⟩⟩,⟨⟨Z605,(R Z4056 u79 79),Z605,Z605⟩,⟨Z1398,(R (R Z5118 u32 32) u96 96),Z1398,Z1398⟩,⟨Z2320,Z6172,Z2320,Z2320⟩,⟨(R u121 Z3039 121),Z7182,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4472 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1573,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1573,Z1573⟩,⟨Z2599,Z6418,Z2599,Z2599⟩,⟨(R u128 (R Z3312 u96 96) 128),Z7300,(R u128 (R Z3312 u96 96) 128),(R u128 (R Z3312 u96 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R Z174 u66 66) 68),Z3595,(R Z7484 u110 110),(R u68 (R Z174 u66 66) 68)⟩,⟨Z1084,(R (R (R Z4836 u32 32) u78 78) u96 96),Z1084,Z1084⟩,⟨Z1945,(R (R Z5626 u32 32) u96 96),Z1945,Z1945⟩,⟨(R u53 Z2758 53),Z6782,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z387,Z3827,Z7785,Z387⟩,⟨(R Z1207 u32 32),(R Z4975 u79 79),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u106 (R u74 Z2166 74) 106),Z5841,(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨(R u121 Z2931 121),Z6933,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z661,Z4188,Z661,Z661⟩,⟨Z1470,(R Z5220 u91 91),Z1470,Z1470⟩,⟨(R u111 Z2428 111),Z6226,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨(R u128 Z3091 128),Z7205,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨Z901,Z4669,Z901,Z901⟩,⟨(R u65 Z1703 65),(R Z5479 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2658,Z6509,Z2658,Z2658⟩,⟨Z3353,Z7364,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3452,Z7414,(R u1 Z16 1)⟩,⟨(R Z968 u91 91),(R (R Z4750 u78 78) u79 79),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1803,(R (R Z5517 u32 32) u96 96),Z1803,Z1803⟩,⟨Z2691,(R Z6614 u110 110),Z2691,Z2691⟩⟩,⟨⟨Z254,Z3679,Z7599,Z254⟩,⟨Z1117,(R Z4876 u78 78),Z1117,Z1117⟩,⟨(R u111 Z2014 111),(R (R Z5646 u32 32) u96 96),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u53 Z2820 53),Z6823,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z515,Z3876,Z515,Z515⟩,⟨(R u121 Z1279 121),(R (R Z5000 u79 79) u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u111 Z2232 111),Z6002,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u57 Z2953 57),(R Z6978 u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z722,Z4380,Z722,Z722⟩,⟨Z1506,(R Z5326 u91 91),Z1506,Z1506⟩,⟨(R (R Z2475 u47 47) u64 64),Z6305,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨(R Z3182 u64 64),Z7250,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3501,Z7438,Z88⟩,⟨(R u68 Z1006 68),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1837 4),Z5573,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2721 53),Z6721,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z323,Z3735,(R Z7674 u110 110),Z323⟩,⟨Z1137,(R Z4894 u78 78),Z1137,Z1137⟩,⟨Z2052,(R Z5688 u102 102),Z2052,Z2052⟩,⟨Z2878,Z6869,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4003 u78 78) u102 102),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u74 Z1331 74),(R Z5044 u79 79),(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨(R u106 Z2271 106),Z6058,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u57 Z3003 57),Z7022,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R Z4449 u32 32) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5371,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6354,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R u111 Z3256 111),(R Z7279 u110 110),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3575,Z7463,(R u4 Z157 4)⟩,⟨(R u117 Z1056 117),(R Z4822 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1885 53),(R (R Z5605 u32 32) u96 96),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2744 117),Z6766,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3784,Z7739,(R u4 Z353 4)⟩,⟨Z1174,(R (R (R (R Z4953 u32 32) u79 79) u91 91) u96 96),Z1174,Z1174⟩,⟨(R u57 Z2095 57),Z5743,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2916 57),(R Z6913 u110 110),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z615,(R (R (R Z4069 u32 32) u79 79) u96 96),Z615,Z615⟩,⟨Z1418,(R (R Z5123 u32 32) u96 96),Z1418,Z1418⟩,⟨(R u111 Z2336 111),Z6182,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨(R Z3073 u64 64),Z7188,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z864,(R Z4492 u102 102),Z864,Z864⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z5439 u32 32) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2610,(R Z6434 u110 110),Z2610,Z2610⟩,⟨(R u128 (R Z3316 u96 96) 128),Z7305,(R u128 (R Z3316 u96 96) 128),(R u128 (R Z3316 u96 96) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3613,Z7522,(R u1 Z186 1)⟩,⟨Z1093,(R (R Z4842 u78 78) u102 102),Z1093,Z1093⟩,⟨Z1949,(R (R Z5630 u32 32) u96 96),Z1949,Z1949⟩,⟨(R u53 Z2762 53),Z6786,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z3833,Z7818,(R u74 (R u65 Z421 65) 74)⟩,⟨Z1212,(R (R (R (R Z4979 u32 32) u79 79) u96 96) u102 102),Z1212,Z1212⟩,⟨(R u106 (R u74 Z2182 74) 106),Z5854,(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R u121 Z2935 121),Z6937,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z668,Z4252,Z668,Z668⟩,⟨Z1474,(R (R Z5236 u32 32) u96 96),Z1474,Z1474⟩,⟨(R u111 Z2433 111),Z6242,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨(R u128 Z3097 128),Z7220,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R Z913 u66 66),Z4704,(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1718,(R Z5490 u91 91),Z1718,Z1718⟩,⟨Z2665,Z6526,Z2665,Z2665⟩,⟨Z3372,(R Z7373 u110 110),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3465,Z7421,(R u65 Z25 65)⟩,⟨(R u4 Z976 4),(R (R Z4756 u78 78) u102 102),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1815,(R Z5521 u102 102),Z1815,Z1815⟩,⟨Z2697,(R Z6638 u110 110),Z2697,Z2697⟩⟩,⟨⟨(R (R (R Z279 u66 66) u78 78) u102 102),Z3684,(R Z7623 u110 110),(R (R (R Z279 u66 66) u78 78) u102 102)⟩,⟨Z1122,(R Z4881 u78 78),Z1122,Z1122⟩,⟨(R u111 Z2023 111),(R (R Z5650 u32 32) u96 96),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u117 Z2834 117),Z6834,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z541 u79 79),Z3880,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1290,(R Z5009 u79 79),Z1290,Z1290⟩,⟨Z2242,(R Z6014 u110 110),Z2242,Z2242⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6990,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R Z731 u47 47),(R (R Z4425 u32 32) u96 96),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1510,(R (R (R Z5340 u32 32) u96 96) u102 102),Z1510,Z1510⟩,⟨(R (R Z2479 u47 47) u64 64),Z6314,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨(R Z3209 u110 110),Z7255,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3527,Z7444,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z4805 u78 78) u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1853 68),(R (R (R Z5589 u32 32) u96 96) u102 102),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2727 53),Z6748,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R Z332 u79 79),Z3741,Z7699,(R Z332 u79 79)⟩,⟨Z1155,(R Z4899 u78 78),Z1155,Z1155⟩,⟨Z2062,(R Z5693 u102 102),Z2062,Z2062⟩,⟨(R u128 Z2890 128),Z6901,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u74 (R u68 Z586 68) 74),(R Z4027 u78 78),(R u74 (R u68 Z586 68) 74),(R u74 (R u68 Z586 68) 74)⟩,⟨Z1349,(R Z5055 u79 79),Z1349,Z1349⟩,⟨(R u106 Z2282 106),Z6074,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u57 Z3013 57),Z7174,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z4456 u32 32) u96 96),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1565,Z5417,Z1565,Z1565⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6374,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R u128 Z3295 128),(R Z7288 u110 110),(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3582,Z7469,(R u68 Z162 68)⟩,⟨(R u117 Z1064 117),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1914 117),(R (R Z5618 u32 32) u96 96),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2750 117),Z6770,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3795,Z7754,(R u68 Z367 68)⟩,⟨Z1178,(R (R Z4960 u79 79) u91 91),Z1178,Z1178⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5796,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2920 57),Z6921,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4080 u79 79),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5131 u102 102),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2352,Z6196,Z2352,Z2352⟩,⟨(R Z3077 u64 64),Z7192,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z882,(R Z4508 u102 102),Z882,Z882⟩,⟨(R u1 Z1663 1),(R (R Z5446 u91 91) u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2634,Z6458,Z2634,Z2634⟩,⟨Z3325,(R Z7328 u110 110),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3637,(R Z7553 u110 110),(R u65 Z208 65)⟩,⟨Z1101,(R (R Z4846 u78 78) u102 102),Z1101,Z1101⟩,⟨(R Z1998 u47 47),(R (R Z5634 u32 32) u96 96),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2783 117),Z6791,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3841,(R Z7833 u110 110),(R u65 Z428 65)⟩,⟨(R Z1229 u96 96),(R (R (R Z4984 u32 32) u79 79) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2198,Z5962,Z2198,Z2198⟩,⟨(R u121 Z2939 121),Z6941,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z676,Z4309,Z676,Z676⟩,⟨Z1479,(R (R Z5241 u32 32) u96 96),Z1479,Z1479⟩,⟨(R u111 Z2441 111),Z6256,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7228,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z917,(R (R (R Z4736 u78 78) u79 79) u91 91),Z917,Z917⟩,⟨(R Z1738 u42 42),(R Z5500 u91 91),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2669,Z6546,Z2669,Z2669⟩,⟨Z3378,(R Z7384 u110 110),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3471,Z7427,(R u65 Z30 65)⟩,⟨(R u4 Z984 4),(R Z4768 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1822 4),Z5535,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2706,Z6666,Z2706,Z2706⟩⟩,⟨⟨Z291,Z3696,Z7641,Z291⟩,⟨Z1126,(R Z4885 u78 78),Z1126,Z1126⟩,⟨Z2032,(R Z5657 u102 102),Z2032,Z2032⟩,⟨(R u117 Z2844 117),Z6841,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z546,Z3884,Z546,Z546⟩,⟨(R Z1313 u10 10),(R Z5029 u79 79),(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨Z2252,Z6036,Z2252,Z2252⟩,⟨(R u121 Z2979 121),(R Z6997 u110 110),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z762,(R (R Z4437 u32 32) u96 96),Z762,Z762⟩,⟨Z1520,(R (R Z5345 u32 32) u96 96),Z1520,Z1520⟩,⟨(R u128 (R u111 Z2488 111) 128),Z6324,(R u128 (R u111 Z2488 111) 128),(R u128 (R u111 Z2488 111) 128)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7261 u110 110),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3546,Z7451,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z4809 u78 78) u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1860 68),(R (R (R Z5593 u32 32) u96 96) u102 102),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2732 53),Z6754,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3761,(R Z7714 u110 110),(R u4 Z339 4)⟩,⟨Z1161,(R (R (R Z4908 u32 32) u79 79) u96 96),Z1161,Z1161⟩,⟨Z2076,(R Z5699 u102 102),Z2076,Z2076⟩,⟨(R u128 Z2899 128),Z6905,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4040 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1367,(R (R (R Z5089 u32 32) u91 91) u96 96),Z1367,Z1367⟩,⟨Z2313,(R Z6086 u110 110),Z2313,Z2313⟩,⟨(R u121 Z3027 121),Z7178,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4464 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1569,(R Z5428 u91 91),Z1569,Z1569⟩,⟨Z2582,Z6394,Z2582,Z2582⟩,⟨(R u128 Z3302 128),Z7296,(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3589,(R Z7475 u110 110),(R u68 Z170 68)⟩,⟨Z1070,(R (R (R Z4832 u32 32) u78 78) u96 96),Z1070,Z1070⟩,⟨Z1937,(R (R Z5622 u32 32) u96 96),Z1937,Z1937⟩,⟨(R u53 Z2754 53),Z6777,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3806,Z7770,(R u68 Z377 68)⟩,⟨Z1182,(R (R Z4967 u79 79) u102 102),Z1182,Z1182⟩,⟨(R u121 Z2123 121),Z5823,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2927 57),Z6925,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z654,(R Z4120 u79 79),Z654,Z654⟩,⟨(R Z1446 u96 96),Z5189,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2362,Z6210,Z2362,Z2362⟩,⟨Z3086,Z7196,Z3086,Z3086⟩⟩,⟨⟨Z890,Z4596,Z890,Z890⟩,⟨(R u65 Z1689 65),(R (R Z5453 u91 91) u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2646,Z6486,Z2646,Z2646⟩,⟨Z3339,Z7347,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3644,Z7576,(R u65 Z218 65)⟩,⟨Z1105,(R Z4853 u78 78),Z1105,Z1105⟩,⟨(R u111 Z2005 111),(R (R Z5638 u32 32) u96 96),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R Z2805 u102 102),Z6801,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u106 (R u74 Z476 74) 106),Z3860,(R u106 (R u74 Z476 74) 106),(R u106 (R u74 Z476 74) 106)⟩,⟨(R Z1234 u96 96),(R (R (R Z4988 u32 32) u79 79) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u111 Z2216 111),Z5972,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u121 Z2943 121),Z6950,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z707,(R (R Z4324 u91 91) u102 102),Z707,Z707⟩,⟨Z1490,(R Z5247 u102 102),Z1490,Z1490⟩,⟨(R u111 (R Z2451 u79 79) 111),Z6270,(R u111 (R Z2451 u79 79) 111),(R u111 (R Z2451 u79 79) 111)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7238,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z941,(R (R Z4740 u78 78) u79 79),Z941,Z941⟩,⟨Z1765,(R Z5508 u91 91),Z1765,Z1765⟩,⟨Z2673,Z6570,Z2673,Z2673⟩,⟨Z3385,Z7398,Z3385,Z3385⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35420 ok35420)
